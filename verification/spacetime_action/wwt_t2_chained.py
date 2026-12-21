#!/usr/bin/env python3
"""Chained Bell and the cosine at held-out angles, without a smoothness term (notes/NOTE_reflection_positivity.md).

Stages are independent; run any of them, in parallel if wanted. Each writes wwt_t2_results/<stage>.json.
  exhaust     A.  covariant class on Z_240: every pure harmonic that fits the chain; LP range of E at held-out angles
  milp n Z..  B1. exact unbiased MILP + integer PSD cuts for the n-chain (no covariance, rank or Toeplitz assumption)
  covint n    B2. exhaustive negacyclic integer tables (assumes covariance): cost of precision against n
  free        C.  training, no covariance: held-out PAIRS of trained settings (chain value only, no target angles)
  cov n arm   C.  training, rotation covariance assumed: held-out NEW angles; arms off smooth lowrank generic lowrank+generic
  mdl         D.  exact certificates and description lengths, from the other stages' outputs
  ci              short recomputation of A, B1, B2 and D against the stored results; writes nothing (under a minute)
All starts are random. No stage except scoring sees cos at a held-out angle.
"""
import json
import math
import os
import sys
import time
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "wwt_t2_results")
N = 240                      # circle steps of 1.5 degrees; divisible by 4n for n = 2..6
ODD = np.arange(1, N // 2, 2)  # odd harmonics 1..119 (outcome flip = half turn)
GEN = [s for s in range(1, N // 2) if math.gcd(s, N) == 1]  # generic steps: coprime to 240


WRITE = True


def save(name, obj):
    if not WRITE:
        return
    os.makedirs(OUT, exist_ok=True)
    json.dump(obj, open(os.path.join(OUT, name + ".json"), "w"), indent=1)


def aliases(n):
    return [int(k) for k in ODD if k % (4 * n) in (1, 4 * n - 1)]


# ------------------------------------------------------------------ A. exhaustive, covariant class
def stage_exhaust():
    import sympy as sp
    from scipy.optimize import linprog
    out = {}
    cosk = lambda k, s: math.cos(2 * math.pi * ((k * s) % N) / N)
    for n in range(2, 7):
        st = 60 // n
        train = [st, 120 - st]
        # exact integer test for pure harmonics: cos(k s) = cos(s) on Z_240 iff k s = +-s mod 240
        fits = [int(k) for k in ODD if all((k * s - s) % N == 0 or (k * s + s) % N == 0 for s in train)]
        assert fits == aliases(n)
        held = [s for s in range(1, 121) if s % st]
        rng_ = {s: (min(cosk(k, s) for k in fits), max(cosk(k, s) for k in fits)) for s in held}
        worst = max(max(abs(lo - cosk(1, s)), abs(hi - cosk(1, s))) for s, (lo, hi) in rng_.items())

        def lp_worst(extra):
            """largest |E - cos| at any step over mixtures of fitting harmonics that also match the extra angles"""
            A = np.array([[1.0] * len(fits)] + [[cosk(k, s) for k in fits] for s in extra])
            b = np.array([1.0] + [cosk(1, s) for s in extra])
            w = 0.0
            for s in range(1, 121):
                c = np.array([cosk(k, s) for k in fits])
                for sg in (1, -1):
                    r = linprog(sg * c, A_eq=A, b_eq=b, bounds=(0, None), method="highs")
                    assert r.status == 0
                    w = max(w, abs(sg * r.fun - cosk(1, s)))
            return w
        one = {s: lp_worst([s]) for s in GEN} if n == 2 else {s: lp_worst([s]) for s in (1, 7, 11, 13, 17, 31, 59)}
        two = None
        if n == 2:
            rng = np.random.default_rng(0)
            prs = [sorted(rng.choice(GEN, 2, replace=False).tolist()) for _ in range(40)]
            tri = [sorted(rng.choice(GEN, 3, replace=False).tolist()) for _ in range(40)]
            two = {"pairs_pinned_of_40": sum(lp_worst(p) < 1e-6 for p in prs),
                   "triples_pinned_of_40": sum(lp_worst(p) < 1e-6 for p in tri)}
        pure_after = {s: [k for k in fits if (k * s - s) % N == 0 or (k * s + s) % N == 0] for s in GEN}
        out[n] = {"n_fits": len(fits), "fits": fits, "worst_mixture_error": worst,
                  "range_pi8": rng_.get(15), "one_generic_worst_error": one, "more_generic": two,
                  "pure_unique_with_any_one_generic": all(v == [1] for v in pure_after.values())}
        # exact counterexample pair: cos and its first alias agree on the whole chain grid, opposite at pi/(4n)
        k = 4 * n - 1
        assert all(sp.simplify(sp.cos(k * sp.pi * j / (2 * n)) - sp.cos(sp.pi * j / (2 * n))) == 0 for j in range(2 * n + 1))
        assert sp.simplify(sp.cos(k * sp.pi / (4 * n)) + sp.cos(sp.pi / (4 * n))) == 0
        print(f"n={n}: {len(fits)} pure harmonics fit; worst mixture error {worst:.4f}; E(pi/8) range {rng_.get(15)}; "
              f"one generic angle, worst error by step {({s: round(v, 3) for s, v in list(one.items())[:8]})}; {two}; "
              f"pure harmonic unique after any one generic angle: {out[n]['pure_unique_with_any_one_generic']}")
    # O3: on Z_16 the cos 7D coupling is the cos D coupling with boundary states relabelled u -> 7u (exact)
    M = 16
    red = lambda m: min(m % M, -m % M)
    ok = all(red(7 * (u - v)) == red((7 * u % M) - (7 * v % M)) for u in range(M) for v in range(M))
    out["relabelling_exact"] = ok
    print("cos 7D coupling = relabelled cos D coupling on Z_16:", ok)
    save("exhaust", out)


# ------------------------------------------------------------------ B1. exact MILP for the chain
def solve_chain(n, Z, tlimit):
    from scipy.optimize import Bounds, LinearConstraint, milp
    sys.path.insert(0, HERE)
    from wwt_t1_chsh import exact_ldlt_psd, int_violating_vec
    m = 2 * n
    pairs = [(i, j) for i in range(m) for j in range(i, m)]
    ix = {p: t for t, p in enumerate(pairs)}
    obj = np.zeros(len(pairs))
    for j in range(m - 1):
        obj[ix[(j, j + 1)]] = -4.0
    obj[ix[(0, m - 1)]] = 4.0
    lb, ub = np.zeros(len(pairs)), np.full(len(pairs), Z // 2)
    for x in range(m):
        lb[ix[(x, x)]] = (Z + 3) // 4
    A, b = [], []

    def cut(q):
        r = np.zeros(len(pairs))
        for x in range(m):
            if q[x]:
                r[ix[(x, x)]] = 4.0 * q[x] ** 2
                for y in range(x + 1, m):
                    r[ix[(x, y)]] = 8.0 * q[x] * q[y]
        A.append(r)
        b.append(float(Z * sum(q) ** 2))
    import itertools
    for q in itertools.product((-1, 0, 1), repeat=m):
        if any(q) and next(v for v in q if v) > 0 and sum(v != 0 for v in q) <= 4:
            cut(q)
    t0 = time.time()
    while time.time() - t0 < tlimit:
        r = milp(obj, integrality=np.ones(len(pairs)), bounds=Bounds(lb, ub),
                 constraints=LinearConstraint(np.array(A), np.array(b), np.inf),
                 options={"time_limit": max(1.0, tlimit - (time.time() - t0))})
        if r.x is None or r.status != 0:
            return None
        a = [int(round(v)) for v in r.x]
        C = [[0] * m for _ in range(m)]
        for (x, y), v in zip(pairs, a):
            C[x][y] = C[y][x] = 4 * v - Z
        q = int_violating_vec(C)
        if q is None:
            ok, rank = exact_ldlt_psd(C)
            assert ok
            I = Fr(sum(C[j][j + 1] for j in range(m - 1)) - C[0][m - 1], Z)
            assert float(I) <= 2 * n * math.cos(math.pi / (2 * n)) + 1e-12
            toep = all(C[i][j] == C[0][j - i] for i in range(m) for j in range(i, m)) and \
                all(C[0][m - d] == -C[0][d] for d in range(1, m))
            return {"Z": Z, "I": str(I), "If": float(I), "rank_E": rank, "toeplitz": toep, "C": C, "cuts": len(A)}
        cut(q)
    return None


def stage_milp(n, Zs, tlimit=50):
    res = []
    for Z in Zs:
        r = solve_chain(n, Z, tlimit)
        print(f"n={n} Z={Z}: " + (f"I*={r['I']} ({r['If']:.6f}) gap={2*n*math.cos(math.pi/2/n)-r['If']:.2e} "
                                  f"rank(E)={r['rank_E']} toeplitz={r['toeplitz']}" if r else "not solved in time"), flush=True)
        res.append(r or {"Z": Z, "unsolved": True})
    save(f"milp_n{n}_Z{Zs[0]}-{Zs[-1]}", res)


# ------------------------------------------------------------------ B2. exhaustive negacyclic integer tables
def stage_covint(n, cmax=200000):
    """Records of e_1/c over ALL integer tables (c, e_1..e_{n-1}), e_{2n-d} = -e_d, that are PSD.
    With G = c cos(pi/2n) - e_1 >= 0 and lambda_k >= 0: |e_i - c cos(i pi/2n)| <= coef_i G. A record at c needs
    G < c (cos(pi/2n) - best), which bounds every e_i, so the scan below is exhaustive for every c."""
    import itertools
    import mpmath
    mpmath.mp.dps = 60
    i = np.arange(1, n)
    ks = np.arange(1, 2 * n, 2)
    M = 2 * np.cos(np.pi * np.outer(i, ks) / (2 * n))
    tgt = np.cos(np.pi * i / (2 * n))
    G0 = tgt[0]
    coef = np.array([max(abs(math.cos(k * a * math.pi / (2 * n)) - tgt[a - 1]) / (G0 - math.cos(k * math.pi / (2 * n)))
                         for k in ks[1:]) for a in i])
    best, recs, tested = 0.0, [], 0
    for c in range(1, cmax + 1):
        gmax = c * (G0 - best)
        e1hi, e1lo = math.floor(c * G0 + 1e-9), math.floor(c * best + 1e-9) + 1
        hit = None
        for e1 in range(e1hi, e1lo - 1, -1):          # largest e_1 first
            g = c * G0 - e1
            rngs = [range(math.ceil(c * tgt[a] - coef[a] * g - 1e-9), math.floor(c * tgt[a] + coef[a] * g + 1e-9) + 1) for a in range(1, n - 1)]
            if any(len(r) == 0 for r in rngs):
                continue
            E = np.array(list(itertools.product(*rngs)), dtype=np.int64).reshape(-1, n - 2) if n > 2 else np.zeros((1, 0), dtype=np.int64)
            tested += len(E)
            lam = c + e1 * M[0] + E @ M[1:]
            f = np.nonzero(lam.min(axis=1) >= -1e-9 * c)[0]
            for t in f:
                ev = [e1] + [int(x) for x in E[t]]
                lams = [mpmath.mpf(c) + 2 * sum(ev[a] * mpmath.cos(mpmath.pi * (a + 1) * int(k) / (2 * n)) for a in range(n - 1)) for k in ks]
                if min(lams) >= -mpmath.mpf(10) ** -40:   # 60-digit sign check; |value| < 1e-40 is an exact algebraic zero
                    hit = ev
                    break
            if hit:
                break
        if hit:
            best = hit[0] / c
            recs.append({"c": c, "e": hit, "eps": float(2 * n * (mpmath.cos(mpmath.pi / (2 * n)) - mpmath.mpf(hit[0]) / c))})
    r = [x for x in recs if x["c"] >= 30]
    slope = np.polyfit(np.log([x["c"] for x in r]), np.log([x["eps"] for x in r]), 1)[0]
    import sympy as sp
    d = int(sp.totient(4 * n)) // 2
    rec2 = None                                        # 2-term recurrence x_{t+2s} = al x_{t+s} + be x_t through the last records
    s_ = [x["c"] for x in recs]
    for sp_ in range(1, 7):
        w = s_[-(4 * sp_):]
        if len(w) < 4 * sp_:
            break
        A = np.array([[w[t + sp_], w[t]] for t in range(2 * sp_)], float)
        y = np.array([w[t + 2 * sp_] for t in range(2 * sp_)], float)
        q = np.round(np.linalg.lstsq(A, y, rcond=None)[0]).astype(int)
        if all(q[0] * w[t + sp_] + q[1] * w[t] == w[t + 2 * sp_] for t in range(2 * sp_)):
            rec2 = {"spacing": sp_, "alpha": int(q[0]), "beta": int(q[1])}
            break
    print(f"n={n}: {len(recs)} records, exhaustive to c={cmax} ({tested} tables tested); exponent {-slope:.3f} (predicted {d/(d-1):.3f}, d={d}); "
          f"2-term recurrence {rec2}; last {[(x['c'], x['e'][0]) for x in recs[-4:]]}", flush=True)
    save(f"covint_n{n}", {"exponent": -slope, "predicted": d / (d - 1), "d": d, "recurrence": rec2, "cmax": cmax, "records": recs})


# ------------------------------------------------------------------ C. training
def stage_free(ns=(2, 3, 4, 5, 6), seeds=16):
    import torch
    torch.set_default_dtype(torch.float64)
    torch.set_num_threads(1)
    out = {}
    for n in ns:
        m = 2 * n
        torch.manual_seed(100 + n)
        u = (0.5 * torch.randn(seeds, m, m + 1)).requires_grad_(True)  # u_x = (marginal, m other coordinates): rank not limited
        sg = torch.ones(m)
        sg[-1] = -1.0

        def parts(u):
            E = u @ u.transpose(1, 2)
            I = sum(sg[j] * E[:, j, (j + 1) % m] for j in range(m))
            mu = u[:, :, 0]
            W = [1 + a * mu[:, :, None] + b * mu[:, None, :] + a * b * E for a in (1, -1) for b in (1, -1)]
            return E, I, torch.stack(W, 1)
        opt = torch.optim.Adam([u], lr=0.03)
        for t in range(3000):
            lam = 5.0 * 10 ** (3.0 * t / 3000)
            for g in opt.param_groups:
                g["lr"] = 0.03 * (1 - t / 3000) + 1e-4
            opt.zero_grad()
            E, I, W = parts(u)
            (-I + lam * torch.relu(-W).pow(2).sum((1, 2, 3))).sum().backward()
            opt.step()
        for lam in (1e4, 1e6, 1e8):
            lb = torch.optim.LBFGS([u], lr=1.0, max_iter=400, history_size=30, line_search_fn="strong_wolfe", tolerance_grad=1e-12, tolerance_change=1e-15)

            def closure():
                lb.zero_grad()
                E, I, W = parts(u)
                L = (-I + lam * torch.relu(-W).pow(2).sum((1, 2, 3))).sum()
                L.backward()
                return L
            lb.step(closure)
        with torch.no_grad():
            lo, hi = torch.zeros(seeds), torch.ones(seeds)
            for _ in range(60):  # largest exact shrink factor that makes every weight non-negative
                mid = (lo + hi) / 2
                f = parts(u * mid[:, None, None])[2].amin((1, 2, 3)) >= 0
                lo, hi = torch.where(f, mid, lo), torch.where(f, hi, mid)
            E, I, W = parts(u * lo[:, None, None])
            cosm = torch.cos(torch.pi * (torch.arange(m)[:, None] - torch.arange(m)[None, :]) / m)
            trained = torch.zeros(m, m, dtype=bool)
            for j in range(m):
                trained[j, (j + 1) % m] = trained[(j + 1) % m, j] = True
            gap = m * math.cos(math.pi / m) - I
            err = ((E - cosm).abs() * (~trained)).amax((1, 2))
            ev = torch.linalg.eigvalsh(E).flip(1)
        out[n] = {"gap": gap.tolist(), "heldout_pair_err": err.tolist(), "third_eig": ev[:, 2].tolist()}
        ok = gap < 1e-5
        print(f"FREE n={n}: seeds with chain gap < 1e-5 {int(ok.sum())}/{seeds}; chain gap median {gap.median():.1e}; held-out-pair max error: "
              f"median {err.median():.4f}, worst converged {(err[ok].max() if ok.any() else float('nan')):.4f}; third eigenvalue of E, worst converged {(ev[ok, 2].max() if ok.any() else float('nan')):.1e}", flush=True)
    save("free", out)


def stage_cov(n, arm, seeds=48, steps=4000):
    import torch
    torch.set_default_dtype(torch.float64)
    torch.set_num_threads(1)
    torch.manual_seed(1000 * n + len(arm))
    st = 60 // n
    train = [st, 120 - st] + ([7] if "generic" in arm else [])
    ang = 2 * math.pi / N
    tgt = torch.tensor([math.cos(ang * s) for s in train])
    a = torch.randn(seeds, N // 2 + 1).requires_grad_(True)          # log coupling spectrum (positive: K is PSD)
    h = (2.0 * torch.randn(seeds, N)).requires_grad_(True)           # log readout weights (softmax: can concentrate)
    m = torch.arange(N // 2 + 1)
    odd = (m % 2 == 1)
    C = torch.cos(ang * torch.outer(torch.arange(N), m).double())    # steps x harmonics

    def model():
        kap = torch.softmax(torch.where(odd, a, torch.full_like(a, -1e9)), 1) * torch.exp(-torch.nn.functional.softplus(a[:, :1] - 3))
        w = torch.softmax(h, 1)
        P = kap * torch.fft.rfft(w, dim=1).abs() ** 2                # E(D) = sum_k p_k cos kD; constant part normalised to 1
        k = 1 + kap @ C.T                                            # coupling: even harmonics are zero (proven flatness gauge);
        return P, P * odd, k                                         # sum kap <= 1 makes k >= 0 automatic

    def losses(t):
        P, p, k = model()
        E = p @ C[train].T
        loss = 200 * ((E - tgt) ** 2).sum(1)
        if arm.startswith("smooth"):                                  # comparison only; smooth@x sets the weight (default 1e-3)
            loss = loss + float((arm + "@1e-3").split("@")[1]) * (p * m ** 2).sum(1)
        if "lowrank" in arm:
            loss = loss + min(1.0, 2 * t) * (1 - p.pow(2).sum(1) / p.sum(1).clamp(min=1e-9) ** 2)
        return loss
    opt = torch.optim.Adam([a, h], lr=0.05)
    for t in range(steps):
        for g in opt.param_groups:
            g["lr"] = 0.05 * (1 - t / steps) + 1e-3
        opt.zero_grad()
        losses(t / steps).sum().backward()
        opt.step()
    lb = torch.optim.LBFGS([a, h], lr=1.0, max_iter=300, history_size=20, line_search_fn="strong_wolfe")

    def closure():
        lb.zero_grad()
        L = losses(1.0).sum()
        L.backward()
        return L
    lb.step(closure)
    with torch.no_grad():
        P, p, k = model()
        final = losses(1.0)
        E = p @ C.T
        full = torch.cos(ang * torch.arange(N))
        tr = (E[:, train] - tgt).abs().amax(1)
        ok = (tr < 0.01) & (k.amin(1) > -1e-9)
        held = [s for s in range(N // 2 + 1) if s not in train]
        err = (E[:, held] - full[held]).abs().amax(1)
        e8 = (E[:, 15] - full[15]).abs()
        gen = (E[:, GEN] - full[GEN]).abs().amax(1)
        top, km = p.max(1)
        share = top / p.sum(1)
    al = set(aliases(n))
    res = {"n": n, "arm": arm, "train_steps": train, "valid": int(ok.sum()), "seeds": seeds,
           "err_worst_grid": err[ok].tolist(), "err_pi8": e8[ok].tolist(), "err_generic": gen[ok].tolist(),
           "top_harmonic": km[ok].tolist(), "top_share": share[ok].tolist(),
           "alias_mass": [float(sum(pp[j] for j in al)) for pp in p[ok]], "train_err": tr.tolist()}
    bi = int(torch.where(ok, final, torch.full_like(final, 1e9)).argmin()) if ok.any() else None
    res["best_loss_seed"] = None if bi is None else {"k": int(km[bi]), "err_worst_grid": float(err[bi])}
    v = max(1, res["valid"])
    pure = [kk for kk, s_ in zip(res["top_harmonic"], res["top_share"]) if s_ > 0.95]
    res["pass_frac"] = sum(e < 0.05 for e in res["err_worst_grid"]) / v
    med = lambda x: float(np.median(x)) if x else float("nan")
    print(f"COV n={n} {arm:16s}: valid {res['valid']}/{seeds} (train err median {med(res['train_err']):.1e}); held-out max error median: worst grid {med(res['err_worst_grid']):.3f}, pi/8 "
          f"{med(res['err_pi8']):.3f}, generic {med(res['err_generic']):.3f}; pass {res['pass_frac']:.0%}; single harmonic {len(pure)}/{res['valid']}, "
          f"k=1 in {sum(kk == 1 for kk in pure)}; harmonics {sorted(set(pure))[:12]}; lowest-loss seed {res['best_loss_seed']}", flush=True)
    save(f"cov_n{n}_{arm}", res)


# ------------------------------------------------------------------ D. certificates and description length
def law_table(c, e, n, mult=1):
    """Exact integer law on 2n settings, Z = 4c: W[(x,a),(y,b)] = c + a b C[x][y], with C[x][y] = c E(mult (x - y) pi/2n)."""
    full = [c] + list(e) + [0] + [-v for v in reversed(e)]           # E at j pi/2n, j = 0..2n-1
    f = lambda j: full[j % (2 * n)] * (1 if (j // (2 * n)) % 2 == 0 else -1)
    C = [[f(mult * abs(x - y)) for y in range(2 * n)] for x in range(2 * n)]
    return C, [[c + (1 if i % 2 == j % 2 else -1) * C[i // 2][j // 2] for j in range(4 * n)] for i in range(4 * n)]


def certify(W, n, c):
    sys.path.insert(0, HERE)
    from wwt_t1_chsh import exact_ldlt_psd
    m = 2 * n
    assert all(v >= 0 for r in W for v in r) and all(W[i][j] == W[j][i] for i in range(4 * n) for j in range(4 * n))
    assert all(W[2*x][2*y] + W[2*x][2*y+1] + W[2*x+1][2*y] + W[2*x+1][2*y+1] == 4 * c for x in range(m) for y in range(m))
    ok, rank = exact_ldlt_psd(W)
    assert ok
    return rank


def stage_mdl():
    out = {}
    # headline pair: one integer coupling, two readings; same table on the CHSH chain, opposite at pi/8
    r4 = json.load(open(os.path.join(OUT, "covint_n4.json")))["records"]
    pairs = []
    for r in (r4[len(r4) // 2], r4[-1]):
        c, e = r["c"], r["e"]
        C1, W1 = law_table(c, e, 4)
        C7, W7 = law_table(c, e, 4, mult=7)
        ranks = certify(W1, 4, c), certify(W7, 4, c)
        chain = [0, 2, 4, 6]                                         # settings at multiples of pi/4
        assert all(C1[x][y] == C7[x][y] for x in chain for y in chain) and C1[0][1] == -C7[0][1] == e[0]
        S = Fr(C1[0][2] + C1[2][4] + C1[4][6] - C1[0][6], c)
        pairs.append({"c": c, "e": e, "Z": 4 * c, "ranks": ranks, "CHSH": str(S), "E_pi8": [str(Fr(e[0], c)), str(Fr(-e[0], c))]})
        print(f"certified pair: Z={4*c}, same CHSH table S={float(S):.6f}, E(pi/8) = {e[0]/c:+.6f} and {-e[0]/c:+.6f}, ranks {ranks}")
    out["pairs"] = pairs
    rows = []
    for target in (1e-2, 1e-3):
        for n in range(2, 8):
            recs = json.load(open(os.path.join(OUT, f"covint_n{n}.json")))["records"]
            r = next((x for x in recs if x["eps"] <= target), None)
            if r is None:
                continue
            c, e = r["c"], r["e"]
            C, W = law_table(c, e, n)
            rank = certify(W, n, c)
            raw = sum(math.ceil(math.log2(W[i][j] + 2)) for i in range(4 * n) for j in range(i, 4 * n))
            off = [e[i - 1] - round(c * math.cos(i * math.pi / (2 * n))) for i in range(1, n)]
            gen = 32 + math.ceil(math.log2(n + 1)) + math.ceil(math.log2(c + 1)) + sum(1 + 2 * abs(o) for o in off)
            rows.append({"eps_target": target, "n": n, "Z": 4 * c, "eps": r["eps"], "rank": rank, "raw_bits": raw, "generator_bits": gen,
                         "offsets": off, "next_alias": 4 * n - 1, "alias_extra_bits": math.log2(4 * n - 1)})
            print(f"eps<={target:g} n={n}: Z={4*c}, rank {rank}, raw {raw} bits, generator {gen} bits, offsets from rounding {off}; "
                  f"next alias k={4*n-1} costs {math.log2(4*n-1):.2f} bits more")
    out["mdl"] = rows
    save("mdl", out)


def stage_ci():
    global WRITE
    WRITE = False
    load = lambda name: json.load(open(os.path.join(OUT, name + ".json")))
    # A. pure harmonics that fit the chain, by integer arithmetic on the 240-step circle
    for n, count in zip(range(2, 7), (30, 20, 15, 12, 10)):
        st = 60 // n
        fits = [int(k) for k in ODD if all((k * s - s) % N == 0 or (k * s + s) % N == 0 for s in (st, 120 - st))]
        assert fits == aliases(n) and len(fits) == count == load("exhaust")[str(n)]["n_fits"]
        for s in GEN:
            assert [k for k in fits if (k * s - s) % N == 0 or (k * s + s) % N == 0] == [1]
    print("A.  harmonics that fit the n = 2..6 chains: 30, 20, 15, 12, 10; one generic angle leaves only k = 1")
    # B1. the first member of the n = 3 family, unaided
    r = solve_chain(3, 24, 100)
    assert r and r["I"] == "5" and r["toeplitz"]
    print("B1. n = 3, Z = 24: optimum I_3 = 5")
    # B2. the exhaustive scan reproduces the stored records
    recs = {}
    globals()["save"] = lambda name, obj: recs.update({name: obj})
    for n, cmax in ((2, 3000), (3, 3000), (4, 1000)):
        stage_covint(n, cmax)
        want = [(x["c"], x["e"]) for x in load(f"covint_n{n}")["records"] if x["c"] <= cmax]
        assert [(x["c"], x["e"]) for x in recs[f"covint_n{n}"]["records"]] == want
    # C. stored training results: the counts quoted in the note
    free = load("free")
    assert sum(g < 1e-8 for v in free.values() for g in v["gap"]) == 80
    assert max(e for v in free.values() for e in v["heldout_pair_err"]) < 6e-5
    for n in (2, 4):
        off = load(f"cov_n{n}_off")
        assert off["valid"] == 48 and sum(e < 0.05 for e in off["err_worst_grid"]) == 1
    print("C.  stored training results: 80/80 chains maximal, held-out pairs within 6e-5; new angles 1/48 for n = 2 and n = 4")
    # D. exact certificates
    stage_mdl()


if __name__ == "__main__":
    t0 = time.time()
    s = sys.argv[1]
    if s == "exhaust":
        stage_exhaust()
    elif s == "milp":
        stage_milp(int(sys.argv[2]), [int(z) for z in sys.argv[3:]])
    elif s == "covint":
        stage_covint(int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 200000)
    elif s == "mdl":
        stage_mdl()
    elif s == "ci":
        stage_ci()
    elif s == "free":
        stage_free()
    elif s == "cov":
        for arm in sys.argv[3:]:
            stage_cov(int(sys.argv[2]), arm)
    print(f"[{' '.join(sys.argv[1:])}] {time.time() - t0:.0f} s")
