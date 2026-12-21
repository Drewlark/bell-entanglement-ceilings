"""Windowed crossings, many-to-one readings, sparse rules, and the coarse-graining flow of the coupling.

Laws. Each side of the mirror is a chain of q-state sites with a 0/1 nearest-neighbour constraint T. The lab reads
the first b sites (boundary block). The crossing B is a symmetric 0/1 matrix on the allowed configurations of the
last w sites on each side (mirror window). g free sites lie between block and window; g = -1 means the block is the
first b sites of the window (a pure many-to-one projection reading, as in the 82/29 law). Counting measure.
Coarse coupling on allowed boundary blocks, in exact integers:
  g = -1:  K = F^T B F,                              F(v, u) = 1 if window v starts with block u;
  g >= 0:  K = (R T^(g+1)) B~ (R T^(g+1))^T,  B~ = E^T B E  (E: first site of a window; R: last site of a block).
So a windowed crossing seen through a gap acts as a single-site crossing with non-negative integer weights B~.

Task 1 (--task1): the ensemble over (q, b, w, g) x (T dense | sparse) x (B dense | sparse | involution), each
coupling classified exactly (not PSD / CP / not CP / unclassified) with the certificates of rule_ensemble.py.
Task 2 (--task2): the flow in g for laws whose microscopic crossing is not PSD: exact PSD status and class, the
normalised most negative eigenvalue (80-digit eigenvalues), and the best flat S (see-saw, lower bound).
--ci: controls, a reduced Task 1 that must reproduce the stored classes, and a reduced flow.
Requires numpy, scipy, cvxpy (Clarabel), mpmath.
"""
import json
import math
import os
import sys
import time
from fractions import Fraction as Fr
from multiprocessing import Pool

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ.setdefault(_v, "1")  # before numpy/cvxpy load: forked or threaded solvers can deadlock in workers

import mpmath
import numpy as np
from multiprocessing import get_context

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rule_ensemble import (best_flat_chsh, control_8229, cp_certificate, noncp_certificate, primitive,  # noqa: E402
                           psd_exact, verify_witness)

HERE = os.path.dirname(os.path.abspath(__file__))
SEED0 = 20261221


# ---------------------------------------------------------------- laws
def allowed_blocks(T, L):
    q = len(T)
    blocks = [(a,) for a in range(q)]
    for _ in range(L - 1):
        blocks = [bl + (c,) for bl in blocks for c in range(q) if T[bl[-1]][c]]
    return blocks


def sample_T(q, ens, rng):
    if ens == "dense":
        return rng.integers(0, 2, size=(q, q)).astype(np.int64)
    while True:
        T = (rng.random((q, q)) < 0.25).astype(np.int64)
        if T.sum(0).min() > 0 and T.sum(1).min() > 0:
            return T


def sample_B(N, ens, rng):
    if N == 0:
        return np.zeros((0, 0), dtype=np.int64)
    if ens == "dense":
        U = np.triu(rng.integers(0, 2, size=(N, N)))
        return (U + U.T - np.diag(np.diag(U))).astype(np.int64)
    if ens == "sparse":
        U = np.triu((rng.random((N, N)) < min(1.0, 2.0 / N)).astype(np.int64))
        return (U + U.T - np.diag(np.diag(U))).astype(np.int64)
    B = np.zeros((N, N), dtype=np.int64)
    perm = list(rng.permutation(N))
    i = 0
    while i < N:
        if i == N - 1 or rng.random() < 0.1:
            B[perm[i], perm[i]] = 1
            i += 1
        else:
            B[perm[i], perm[i + 1]] = B[perm[i + 1], perm[i]] = 1
            i += 2
    return B


def matpow_int(T, e):
    q = len(T)
    P = [[int(i == j) for j in range(q)] for i in range(q)]
    M = [[int(x) for x in row] for row in T]
    while e:
        if e & 1:
            P = [[sum(P[i][k] * M[k][j] for k in range(q)) for j in range(q)] for i in range(q)]
        M = [[sum(M[i][k] * M[k][j] for k in range(q)) for j in range(q)] for i in range(q)]
        e >>= 1
    return P


def coupling(T, B, blocks, windows, g):
    """Exact integer coupling K on boundary blocks, and the reading C (as columns, for the CP dictionary)."""
    if not blocks or not windows:
        return [], []
    nb, b = len(blocks), len(blocks[0])
    if g == -1:
        F = np.array([[int(v[:b] == u) for u in blocks] for v in windows], dtype=np.int64)
        K = (F.T @ B @ F).tolist()
        cols = [tuple(int(x) for x in F[v]) for v in range(len(windows))]
        return [[int(x) for x in row] for row in K], cols
    q = len(T)
    E = np.zeros((len(windows), q), dtype=np.int64)
    for v, win in enumerate(windows):
        E[v, win[0]] = 1
    Bt = (E.T @ B @ E).tolist()
    P = matpow_int(T, g + 1)
    M = [[P[u[-1]][a] for a in range(q)] for u in blocks]  # n_b x q
    MB = [[sum(M[i][a] * Bt[a][c] for a in range(q)) for c in range(q)] for i in range(nb)]
    K = [[sum(MB[i][c] * M[j][c] for c in range(q)) for j in range(nb)] for i in range(nb)]
    cols = [tuple(M[i][a] for i in range(nb)) for a in range(q)]
    return K, cols


def classify(K, cols, rng, want_S=True):
    """Return dict(cls, n, S?, witness?) with exact certificates (see rule_ensemble.py)."""
    ok, _ = psd_exact(K)
    if not ok:
        return {"cls": "notpsd"}
    n = len(K)
    live = [i for i in range(n) if K[i][i] > 0]
    Kv = [[K[i][j] for j in live] for i in live]
    if not Kv:
        return {"cls": "cp", "n": 0}
    extra = sorted({tuple(c[i] for i in live) for c in cols if any(c[i] for i in live)})[:60]
    if extra:
        extra.append(tuple(sum(c[t] for c in extra) for t in range(len(live))))
    rec = {"n": len(live), "rank": psd_exact(Kv)[1]}
    tag = cp_certificate(Kv, rng, [np.array(e) for e in extra])
    if tag:
        rec["cls"] = "cp"
        return rec
    W = noncp_certificate(Kv)
    rec["cls"] = "noncp" if W else "unclass"
    rec["K"] = Kv
    if W:
        rec["witness"] = W
    if want_S:
        rec["S"] = best_flat_chsh(Kv, rng)
    return rec


def flat_S_any(K, rng, restarts=8, sweeps=20):
    live = [i for i in range(len(K)) if any(K[i])]
    if len(live) < 2:
        return 2.0
    return best_flat_chsh([[K[i][j] for j in live] for i in live], rng, restarts=restarts, sweeps=sweeps)


# ---------------------------------------------------------------- Task 1
QBW = [(2, 3, w) for w in (3, 4, 5, 6)] + [(3, 2, w) for w in (2, 3, 4)] + [(5, 1, w) for w in (1, 2, 3, 4)] + \
      [(8, 1, w) for w in (1, 2, 3)]
GAPS = (-1, 0, 2)
TENS = ("dense", "sparse")
BENS = ("dense", "sparse", "involution")


def cells_task1():
    out = []
    for (q, b, w) in QBW:
        for g in GAPS:
            if g == -1 and b > w:
                continue
            for te in TENS:
                for be in BENS:
                    out.append((q, b, w, g, te, be))
    return out


def cell_key(c):
    return "q={},b={},w={},g={},T={},B={}".format(*c)


def seed_of(cell, i):
    q, b, w, g, te, be = cell
    code = ((((q * 10 + b) * 10 + w) * 10 + (g + 1)) * 10 + TENS.index(te)) * 10 + BENS.index(be)
    return SEED0 * 7 + code * 100_003 + i


def task1_job(args):
    cell, i, ctx_n = args
    q, b, w, g, te, be = cell
    rng = np.random.default_rng(seed_of(cell, i))
    T = sample_T(q, te, rng)
    blocks = allowed_blocks(T, b)
    windows = allowed_blocks(T, w)
    B = sample_B(len(windows), be, rng)
    K, cols = coupling(T, B, blocks, windows, g)
    rec = classify(K, cols, rng)
    rec["Nw"] = len(windows)
    if rec["cls"] == "notpsd" and i < ctx_n:
        rec["S_ctx"] = flat_S_any(K, rng)
    if rec["cls"] in ("noncp", "unclass"):
        rec["T"] = T.tolist()
    return rec


def run_task1(n_laws, ctx_n, cells=None, procs=4):
    cells = cells or cells_task1()
    jobs = [(c, i, ctx_n) for c in cells for i in range(n_laws)]
    with get_context("spawn").Pool(procs) as pool:
        recs = pool.map(task1_job, jobs, chunksize=10)
    out = {}
    for (c, i, _), r in zip(jobs, recs):
        out.setdefault(cell_key(c), []).append(r)
    return out


def summarise1(res):
    summ = {}
    for key, recs in res.items():
        cnt = {c: sum(r["cls"] == c for r in recs) for c in ("notpsd", "cp", "noncp", "unclass")}
        Sx = [r["S"] for r in recs if r["cls"] == "noncp"]
        ctx = [r["S_ctx"] for r in recs if "S_ctx" in r]
        summ[key] = {**cnt, "laws": len(recs), "noncp_S_max": max(Sx) if Sx else None,
                     "noncp_S_gt2": sum(s > 2 + 1e-6 for s in Sx),
                     "notpsd_ctx_n": len(ctx), "notpsd_ctx_frac_gt2": (sum(s > 2 + 1e-6 for s in ctx) / len(ctx)) if ctx else None,
                     "notpsd_ctx_max": max(ctx) if ctx else None,
                     "classes": "".join({"notpsd": "N", "cp": "C", "noncp": "X", "unclass": "U"}[r["cls"]] for r in recs)}
    return summ


# ---------------------------------------------------------------- Task 2
FAMILIES = [(q, b, w, te, be) for (q, b, w) in ((5, 1, 1), (5, 1, 2), (8, 1, 2), (2, 3, 4), (3, 2, 3))
            for te in TENS for be in ("involution", "dense")]
FLOW_G = (-1, 0, 1, 2, 3, 4, 6, 8, 12)


def eig80(K):
    mpmath.mp.dps = 80
    ev = mpmath.eigsy(mpmath.matrix([[mpmath.mpf(x) for x in row] for row in K]), eigvals_only=True)
    ev = sorted([ev[i] for i in range(len(K))], key=lambda x: -x)
    lmax, lmin = ev[0], ev[-1]
    rest = sorted(ev[1:], key=lambda x: -abs(x))
    l2 = rest[0] if rest else mpmath.mpf(0)
    rmin = float(lmin / lmax) if lmax != 0 else 0.0
    r2 = float(lmin / abs(l2)) if l2 != 0 else 0.0
    return rmin, r2


def flow_job(args):
    fam, i = args
    q, b, w, te, be = fam
    code = ((((q * 10 + b) * 10 + w) * 10 + TENS.index(te)) * 10 + ("involution", "dense").index(be))
    rng = np.random.default_rng(SEED0 * 11 + code * 100_003 + i)
    while True:
        T = sample_T(q, te, rng)
        windows = allowed_blocks(T, w)
        blocks = allowed_blocks(T, b)
        if not windows or not blocks:
            continue
        B = sample_B(len(windows), be, rng)
        if np.linalg.eigvalsh(B.astype(float)).min() < -1e-9:
            break
    mu = sorted(np.abs(np.linalg.eigvals(T.astype(float))), reverse=True)
    traj = []
    for g in FLOW_G:
        if g == -1 and b > w:
            continue
        K, cols = coupling(T, B, blocks, windows, g)
        live = [u for u in range(len(K)) if any(K[u])]
        Kl = [[K[u][v] for v in live] for u in live]
        if not Kl:
            traj.append({"g": g, "cls": "zero"})
            continue
        rec = classify(K, cols, rng, want_S=False)
        rmin, r2 = eig80(Kl)
        S = flat_S_any(K, rng, restarts=6, sweeps=15)
        step = {"g": g, "cls": rec["cls"], "rmin": rmin, "r2": r2, "S": S}
        if rec["cls"] in ("noncp", "unclass"):
            step["K"] = rec["K"]
            if "witness" in rec:
                step["witness"] = rec["witness"]
        traj.append(step)
    return {"primitive": primitive(T), "mu1": float(mu[0]), "mu2": float(mu[1]) if len(mu) > 1 else 0.0,
            "T": T.tolist(), "traj": traj}


def run_task2(n_laws, fams=None, procs=4):
    fams = fams or FAMILIES
    jobs = [(f, i) for f in fams for i in range(n_laws)]
    with get_context("spawn").Pool(procs) as pool:
        recs = pool.map(flow_job, jobs, chunksize=2)
    out = {}
    for (f, i), r in zip(jobs, recs):
        out.setdefault("q={},b={},w={},T={},B={}".format(*f), []).append(r)
    return out


def summarise2(res):
    summ = {}
    for key, laws in res.items():
        gs = [s["g"] for s in laws[0]["traj"]]
        per_g = {}
        for g in gs:
            st = [next(s for s in L["traj"] if s["g"] == g) for L in laws]
            per_g[str(g)] = {c: sum(s["cls"] == c for s in st) for c in ("notpsd", "cp", "noncp", "unclass", "zero")}
            Ss = [s.get("S", 2.0) for s in st]
            per_g[str(g)]["S_max"] = max(Ss)
            per_g[str(g)]["S_median"] = float(np.median(Ss))
            per_g[str(g)]["frac_S_gt2"] = sum(x > 2 + 1e-6 for x in Ss) / len(Ss)
        # F1: slope of log|rmin| over g in [4, 12] for primitive laws that stay not PSD
        slopes, r2s, n_f1 = [], [], 0
        for L in laws:
            st = {s["g"]: s for s in L["traj"]}
            if not L["primitive"] or any(st[g]["cls"] != "notpsd" for g in (4, 6, 8, 12)) or L["mu2"] <= 0:
                continue
            n_f1 += 1
            xs = [4, 6, 8, 12]
            ys = [math.log(abs(st[g]["rmin"])) for g in xs]
            slope = np.polyfit(xs, ys, 1)[0]
            pred = 2 * math.log(L["mu2"] / L["mu1"])
            slopes.append(abs(slope - pred) <= 0.25 * abs(pred))
            r2s.append(abs(st[12]["r2"]) > 0.01)
        stab = sum(next(s for s in L["traj"] if s["g"] == 4)["cls"] == next(s for s in L["traj"] if s["g"] == 12)["cls"]
                   for L in laws) / len(laws)
        flagged = [(i, s["g"], s.get("S")) for i, L in enumerate(laws) for s in L["traj"]
                   if s["cls"] == "noncp" and s["g"] >= 2 and s.get("S", 2) > 2.1]
        summ[key] = {"per_g": per_g, "F1_laws": n_f1,
                     "F1_slope_ok_frac": (sum(slopes) / n_f1) if n_f1 else None,
                     "F1_r2_bounded_frac": (sum(r2s) / n_f1) if n_f1 else None,
                     "F2_status_stable_frac": stab,
                     "S_g12_max": per_g["12"]["S_max"], "flagged": flagged}
    return summ


# ---------------------------------------------------------------- controls
def family_table(p, qd):
    c = Fr(p, qd)
    E = [[Fr(1), Fr(0), c, -c], [Fr(0), Fr(1), c, c], [c, c, Fr(1), Fr(0)], [-c, c, Fr(0), Fr(1)]]
    sig = [[1, -1], [-1, 1]]
    return [[int(qd * (1 + E[i // 2][j // 2] * sig[i % 2][j % 2])) for j in range(8)] for i in range(8)]


def run_controls(rng):
    ok = True
    N = control_8229()
    W = noncp_certificate(N)
    S = best_flat_chsh(N, rng, restarts=24)
    good = W is not None and verify_witness(W, N) and S >= 82 / 29 - 1e-6
    print(f"[{'PASS' if good else 'FAIL'}] positive control 82/29: witness {W is not None}, S = {S:.6f}")
    ok &= good
    for p, qd in ((2, 3), (12, 17), (70, 99)):
        N = family_table(p, qd)
        W = noncp_certificate(N)
        S = best_flat_chsh(N, rng, restarts=24)
        good = psd_exact(N)[0] and W is not None and verify_witness(W, N) and S >= 4 * p / qd - 1e-6
        print(f"[{'PASS' if good else 'FAIL'}] positive control family p/q = {p}/{qd}: witness {W is not None}, "
              f"S = {S:.6f} (4p/q = {4 * p / qd:.6f}, 2sqrt2 - S = {2 * math.sqrt(2) - S:.2e})")
        ok &= good
    return ok


def neg_control_ok(summ):
    bad = [k for k, s in summ.items() if (",w=1," in k and ",g=-1," not in k or
                                          any(f"b={b},w={b},g=-1," in k for b in (1, 2, 3))) and s["noncp"] > 0]
    print(f"[{'PASS' if not bad else 'FAIL'}] negative controls (w = b with g = -1; w = 1): no not-CP ({bad})")
    return not bad


if __name__ == "__main__":
    rng = np.random.default_rng(5)
    t0 = time.time()
    path = os.path.join(HERE, "window_flow.json")
    if "--resolve" in sys.argv:
        from cp_extra import positive_split_cp, ray_lift_cp
        data = json.load(open(path))
        res1 = {}
        for k, recs in data["task1_unclass"].items():
            for r in recs:
                tag = positive_split_cp(r["K"]) or ray_lift_cp(r["K"])
                res1.setdefault(k, []).append(tag)
        flow_unc, flow_tags = {}, []
        cdir = os.path.join(HERE, "window_flow_cells")
        for fam in FAMILIES:
            key = "q={},b={},w={},T={},B={}".format(*fam)
            fp = os.path.join(cdir, key.replace(",", "_").replace("=", "") + ".json")
            for laws in json.load(open(fp)).values():
                for L in laws:
                    for st in L["traj"]:
                        if st["cls"] == "unclass":
                            t = positive_split_cp(st["K"]) or ray_lift_cp(st["K"])
                            flow_tags.append(t)
                            if not t:
                                flow_unc.setdefault(key, []).append(st["K"])
        data["resolution"] = {"task1": res1, "task1_resolved": sum(bool(t) for v in res1.values() for t in v),
                              "task1_unclassified": sum(1 for v in res1.values() for t in v),
                              "flow_resolved": sum(bool(t) for t in flow_tags), "flow_unclassified": len(flow_tags),
                              "flow_left": flow_unc}
        json.dump(data, open(path, "w"))
        r = data["resolution"]
        print(f"Task 1: {r['task1_resolved']}/{r['task1_unclassified']} unclassified couplings certified CP; "
              f"flow: {r['flow_resolved']}/{r['flow_unclassified']}")
        sys.exit(0)
    if "--ci" in sys.argv:
        ok = run_controls(rng)
        data = json.load(open(path))
        sub = [c for c in cells_task1() if c[0] in (2, 5)][::7]
        res = run_task1(12, 0, cells=sub)
        s1 = summarise1(res)
        same = all(s1[k]["classes"] == data["task1"][k]["classes"][:12] for k in s1)
        print(f"[{'PASS' if same else 'FAIL'}] reduced Task 1 reproduces the stored classes ({len(s1)} cells x 12 laws)")
        ok &= same
        nw = bad = 0
        for k, recs in data.get("task1_noncp", {}).items():
            for r in recs:
                nw += 1
                bad += not verify_witness(r["witness"], r["K"])
        print(f"[{'PASS' if bad == 0 else 'FAIL'}] stored Task 1 witnesses re-verified exactly: {nw - bad}/{nw}")
        ok &= bad == 0
        from cp_extra import positive_split_cp, ray_lift_cp
        res1 = data.get("resolution", {}).get("task1", {})
        again = [bool(positive_split_cp(r["K"]) or ray_lift_cp(r["K"])) == bool(t)
                 for k, recs in data["task1_unclass"].items() for r, t in zip(recs, res1.get(k, []))]
        good = all(again) and len(again) == data["resolution"]["task1_unclassified"]
        print(f"[{'PASS' if good else 'FAIL'}] resolution pass reproduced exactly on {len(again)} couplings "
              f"({data['resolution']['task1_resolved']} certified CP)")
        ok &= good
        print(f"time {time.time() - t0:.0f} s")
        sys.exit(0 if ok else 1)
    data = json.load(open(path)) if os.path.exists(path) else {}
    if "--task1" in sys.argv:
        if not run_controls(rng):
            sys.exit(1)
        cdir = os.path.join(HERE, "window_flow_cells")
        os.makedirs(cdir, exist_ok=True)
        res = {}
        for cell in cells_task1():
            key = cell_key(cell)
            fp = os.path.join(cdir, "t1_" + key.replace(",", "_").replace("=", "") + ".json")
            if not os.path.exists(fp):
                part = run_task1(int(os.environ.get("NLAWS", "300")), 30, cells=[cell])
                json.dump(part, open(fp + ".tmp", "w"))
                os.replace(fp + ".tmp", fp)
                print(f"task1 cell {key} done", flush=True)
            res.update(json.load(open(fp)))
        s1 = summarise1(res)
        neg_control_ok(s1)
        data["task1"] = s1
        data["task1_noncp"] = {k: [{"K": r["K"], "witness": r["witness"], "S": r["S"], "T": r["T"]}
                                   for r in recs if r["cls"] == "noncp"] for k, recs in res.items()}
        data["task1_unclass"] = {k: [{"K": r["K"], "S": r["S"], "T": r["T"]} for r in recs if r["cls"] == "unclass"]
                                 for k, recs in res.items()}
        json.dump(data, open(path, "w"))
    if "--task2" in sys.argv:
        cdir = os.path.join(HERE, "window_flow_cells")
        os.makedirs(cdir, exist_ok=True)
        res = {}
        for fam in FAMILIES:
            key = "q={},b={},w={},T={},B={}".format(*fam)
            fp = os.path.join(cdir, key.replace(",", "_").replace("=", "") + ".json")
            if not os.path.exists(fp):
                part = run_task2(int(os.environ.get("NFLOW", "100")), fams=[fam])
                json.dump(part, open(fp + ".tmp", "w"))
                os.replace(fp + ".tmp", fp)
                print(f"flow family {key} done", flush=True)
            res.update(json.load(open(fp)))
        s2 = summarise2(res)
        data["task2"] = s2
        data["task2_examples"] = {k: laws[:3] for k, laws in res.items()}
        json.dump(data, open(path, "w"))
    print(f"time {time.time() - t0:.0f} s")
