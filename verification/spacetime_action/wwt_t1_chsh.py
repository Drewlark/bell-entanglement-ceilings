#!/usr/bin/env python3
"""
Exact CHSH laws searched for and trained without supplying the known optima (notes/NOTE_reflection_positivity.md).

Laws: mirror-symmetric, integer weights, positive semidefinite coupling, flat setting frequencies Z, four settings.
No stage is given a Pell triple, an angle or the coupling 1 + cos(Delta).

  4A  Integer programme with integer positive-semidefiniteness cuts: Z = 1..36 (all laws), even Z <= 120 (equal marginals).
      Every reported law is checked in exact arithmetic (rational LDL^T, non-negative, flat). Optimality rests on the
      branch and bound of HiGHS running to completion; it is not an exact certificate.
  4B  Gradient training: plain Adam against a parametrisation with the flatness gauge built in and a decaying term that
      separates the setting supports; then rounding of the trained table to integers.
  5   A template read off the Z = 20 optimum and a two-term recurrence fitted to selected optima (the rank-3 terms c = 1, 5, 29),
      extended to eps ~ 5e-13. The extended laws are verified valid, not optimal.

  python3 wwt_t1_chsh.py        everything (needs torch; a few minutes)
  python3 wwt_t1_chsh.py --ci   4A with the general case cut at Z = 12, and 5 (no torch; under a minute)
"""

from fractions import Fraction
import math
import sys
import time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
import sympy as sp

SQRT2 = math.sqrt(2.0)
TSIR = 2.0 * SQRT2
LEAN_FLOOR_CONST = 2.0 ** (-0.25)  # Z * sqrt(eps) >= 2^(-1/4) ~ 0.840896 (ExactLawCost.lean)


# ---------------------------------------------------------------------------
# Exact arithmetic helpers (exact rational LDL^T + exact integer PSD cuts)
# ---------------------------------------------------------------------------

def exact_ldlt_psd(K_int):
    """Exact rational LDL^T PSD check for symmetric integer matrix K_int."""
    n = len(K_int)
    A = [[Fraction(int(K_int[i][j])) for j in range(n)] for i in range(n)]
    rank = 0
    for k in range(n):
        piv = A[k][k]
        if piv < 0:
            return False, -1
        if piv == 0:
            for j in range(k + 1, n):
                if A[k][j] != 0:
                    return False, -1
            continue
        rank += 1
        for i in range(k + 1, n):
            lik = A[i][k] / piv
            if lik != 0:
                for j in range(i, n):
                    A[i][j] -= lik * A[k][j]
                    A[j][i] = A[i][j]
    return True, rank


def int_violating_vec(K_int):
    """Return integer vector q with q^T K q < 0 (exact), or None if K is PSD."""
    K_np = np.array(K_int, dtype=float)
    w, V = np.linalg.eigh(K_np)
    idx = int(np.argmin(w))
    if w[idx] >= -1e-12:
        ok, _ = exact_ldlt_psd(K_int)
        if ok:
            return None
    v = V[:, idx]
    n = len(K_int)
    for scale in (10, 50, 200, 1000, 10000, 100000):
        q = [int(round(float(v[i]) * scale)) for i in range(n)]
        if all(x == 0 for x in q):
            continue
        val = 0
        for i in range(n):
            qi = q[i]
            if qi:
                row = K_int[i]
                for j in range(n):
                    val += qi * q[j] * int(row[j])
        if val < 0:
            g = 0
            for x in q:
                g = math.gcd(g, abs(x))
            if g > 1:
                q = [x // g for x in q]
            return q
    # Exact fallback from rational LDL^T negative pivot
    A = [[Fraction(int(K_int[i][j])) for j in range(n)] for i in range(n)]
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for k in range(n):
        piv = A[k][k]
        if piv < 0 or (piv == 0 and any(A[k][j] != 0 for j in range(k + 1, n))):
            rhs = [Fraction(0)] * n
            if piv < 0:
                rhs[k] = Fraction(1)
            else:
                j0 = next(j for j in range(k + 1, n) if A[k][j] != 0)
                sgn = Fraction(-1) if A[k][j0] > 0 else Fraction(1)
                rhs[k] = Fraction(1)
                rhs[j0] = sgn * (abs(A[j0][j0]) + 1) / abs(A[k][j0])
            x = [Fraction(0)] * n
            for i in range(n - 1, -1, -1):
                s = rhs[i]
                for j in range(i + 1, n):
                    s -= L[j][i] * x[j]
                x[i] = s
            lcm_d = 1
            for xi in x:
                lcm_d = math.lcm(lcm_d, xi.denominator)
            q = [int(xi * lcm_d) for xi in x]
            val = sum(q[i] * q[j] * int(K_int[i][j]) for i in range(n) for j in range(n))
            assert val < 0
            return q
        if piv == 0:
            continue
        for i in range(k + 1, n):
            lik = A[i][k] / piv
            L[i][k] = lik
            if lik != 0:
                for j in range(i, n):
                    A[i][j] -= lik * A[k][j]
                    A[j][i] = A[i][j]
    return None


def verify_exact_8x8_law(K8, Z):
    """Certify an 8x8 integer law: symmetric, entrywise >= 0, flat Z, exact rational LDL^T PSD,
    and verify scoreboard integrity (S <= 2*sqrt(2), Z*sqrt(eps) >= Lean floor).
    """
    assert len(K8) == 8 and all(len(r) == 8 for r in K8)
    for i in range(8):
        for j in range(8):
            assert isinstance(K8[i][j], int)
            assert K8[i][j] == K8[j][i]
            assert K8[i][j] >= 0
    for x in range(4):
        for y in range(4):
            z_xy = (
                K8[2 * x][2 * y] + K8[2 * x][2 * y + 1]
                + K8[2 * x + 1][2 * y] + K8[2 * x + 1][2 * y + 1]
            )
            assert z_xy == Z, f"Non-flat Z[{x},{y}] = {z_xy} != {Z}"
    ok, rank = exact_ldlt_psd(K8)
    assert ok, "Matrix failed exact rational LDL^T PSD check!"

    def E(x, y):
        return (
            K8[2 * x][2 * y] - K8[2 * x][2 * y + 1]
            - K8[2 * x + 1][2 * y] + K8[2 * x + 1][2 * y + 1]
        )

    m = E(0, 2) + E(0, 3) + E(1, 2) - E(1, 3)
    # Scoreboard check 1 (Lean reflection_positive_chsh_le): m^2 < 8 Z^2
    assert m * m < 8 * Z * Z, f"SCOREBOARD VIOLATION: m={m}, Z={Z} exceeds 2*sqrt(2)!"
    # Scoreboard check 2 (Lean exact_mirror_law_history_cost_ge): m is even and 8 Z^2 - m^2 >= 4
    assert m % 2 == 0, f"Parity violation: m={m} is odd!"
    assert 8 * Z * Z - m * m >= 4, "SCOREBOARD VIOLATION: beats Lean parity-doubled floor!"
    raw_mdl_bits = sum(
        math.ceil(math.log2(K8[i][j] + 2)) for i in range(8) for j in range(i, 8)
    )
    zeros = sum(1 for i in range(8) for j in range(8) if K8[i][j] == 0)
    return {
        "Z": Z,
        "m": m,
        "S": Fraction(m, Z),
        "rank": rank,
        "zeros": zeros,
        "raw_mdl_bits": raw_mdl_bits,
    }


# ---------------------------------------------------------------------------
# Phase 4A: Exact Discrete MILP + Integer PSD Cutting Planes (Unaided)
# ---------------------------------------------------------------------------

def solve_general_milp(Z, max_cuts=500):
    pairs = [(i, j) for i in range(8) for j in range(i, 8)]
    pidx = {p: k for k, p in enumerate(pairs)}
    nvar = len(pairs)

    c_obj = np.zeros(nvar)
    for (x, y, sgn) in [(0, 2, 1), (0, 3, 1), (1, 2, 1), (1, 3, -1)]:
        for a in range(2):
            for b in range(2):
                i, j = 2 * x + a, 2 * y + b
                c_obj[pidx[(i, j)]] -= float(sgn * (1 if a == b else -1))

    A_eq, b_eq = [], []
    # Flat Z
    for x in range(4):
        for y in range(x, 4):
            row = np.zeros(nvar)
            for a in range(2):
                for b in range(2):
                    i, j = 2 * x + a, 2 * y + b
                    row[pidx[(min(i, j), max(i, j))]] += 1.0
            A_eq.append(row)
            b_eq.append(float(Z))
    # Proved whittle consequence: K PSD + flat Z => K(F_0 - F_x) = 0
    for i in range(8):
        for x in range(1, 4):
            row = np.zeros(nvar)
            for a in range(2):
                row[pidx[(min(i, a), max(i, a))]] += 1.0
                row[pidx[(min(i, 2 * x + a), max(i, 2 * x + a))]] -= 1.0
            A_eq.append(row)
            b_eq.append(0.0)

    A_ineq, b_ineq = [], []
    # WLOG global outcome flip: K_{0,0} >= K_{1,1}
    rs = np.zeros(nvar)
    rs[pidx[(0, 0)]] = 1.0
    rs[pidx[(1, 1)]] = -1.0
    A_ineq.append(rs)
    b_ineq.append(0.0)

    def add_cut_q(q):
        row = np.zeros(nvar)
        for i in range(8):
            if q[i] != 0:
                row[pidx[(i, i)]] += float(q[i] * q[i])
                for j in range(i + 1, 8):
                    if q[j] != 0:
                        row[pidx[(i, j)]] += float(2 * q[i] * q[j])
        A_ineq.append(row)
        b_ineq.append(0.0)

    for i in range(8):
        for j in range(i + 1, 8):
            q = [0] * 8
            q[i] = 1
            q[j] = -1
            add_cut_q(q)
    for s0 in (-1, 0, 1):
        for s1 in (-1, 0, 1):
            for s2 in (-1, 0, 1):
                for s3 in (-1, 0, 1):
                    s = (s0, s1, s2, s3)
                    if any(s) and next(v for v in s if v != 0) > 0:
                        add_cut_q([s0, -s0, s1, -s1, s2, -s2, s3, -s3])

    lb = np.zeros(nvar)
    ub = np.full(nvar, float(Z))
    integrality = np.ones(nvar, dtype=int)
    A_eq_np, b_eq_np = np.array(A_eq), np.array(b_eq)

    cuts = 0
    for _ in range(max_cuts):
        A_in_np, b_in_np = np.array(A_ineq), np.array(b_ineq)
        res = milp(
            c=c_obj,
            integrality=integrality,
            bounds=Bounds(lb, ub),
            constraints=LinearConstraint(
                np.vstack([A_eq_np, A_in_np]),
                np.concatenate([b_eq_np, b_in_np]),
                np.concatenate([b_eq_np, np.full(len(b_in_np), np.inf)]),
            ),
        )
        assert res.success
        x_sol = [int(round(v)) for v in res.x]
        K8 = [[0] * 8 for _ in range(8)]
        for k, (i, j) in enumerate(pairs):
            K8[i][j] = x_sol[k]
            K8[j][i] = x_sol[k]
        q = int_violating_vec(K8)
        if q is None:
            cert = verify_exact_8x8_law(K8, Z)
            cert["K"] = K8
            cert["cuts"] = cuts
            return cert
        add_cut_q(q)
        cuts += 1
    raise RuntimeError(f"General MILP exceeded {max_cuts} cuts at Z={Z}")


def solve_unbiased_milp(Z, max_cuts=250):
    assert Z % 2 == 0
    H = Z // 2
    pairs = [(x, y) for x in range(4) for y in range(x, 4)]
    pidx = {p: i for i, p in enumerate(pairs)}
    nvar = len(pairs)

    c_obj = np.zeros(nvar)
    c_obj[pidx[(0, 2)]] = -4.0
    c_obj[pidx[(0, 3)]] = -4.0
    c_obj[pidx[(1, 2)]] = -4.0
    c_obj[pidx[(1, 3)]] = +4.0

    lb = np.zeros(nvar)
    ub = np.full(nvar, float(H))
    for x in range(4):
        lb[pidx[(x, x)]] = float((Z + 3) // 4)

    A_rows, b_lb = [], []

    def add_cut_q(q):
        row = np.zeros(nvar)
        for x in range(4):
            row[pidx[(x, x)]] += 4.0 * q[x] * q[x]
            for y in range(x + 1, 4):
                row[pidx[(x, y)]] += 8.0 * q[x] * q[y]
        A_rows.append(row)
        b_lb.append(float(Z * (sum(q) ** 2)))

    for q0 in (-1, 0, 1):
        for q1 in (-1, 0, 1):
            for q2 in (-1, 0, 1):
                for q3 in (-1, 0, 1):
                    q = (q0, q1, q2, q3)
                    if any(q) and next(v for v in q if v != 0) > 0:
                        add_cut_q(q)

    integrality = np.ones(nvar, dtype=int)
    cuts = 0
    for _ in range(max_cuts):
        res = milp(
            c=c_obj,
            integrality=integrality,
            bounds=Bounds(lb, ub),
            constraints=LinearConstraint(
                np.array(A_rows), np.array(b_lb), np.full(len(b_lb), np.inf)
            ),
        )
        assert res.success
        a_sol = [int(round(v)) for v in res.x]
        C = [[0] * 4 for _ in range(4)]
        for idx, (x, y) in enumerate(pairs):
            val = 4 * a_sol[idx] - Z
            C[x][y] = val
            C[y][x] = val
        q = int_violating_vec(C)
        if q is None:
            K8 = [[0] * 8 for _ in range(8)]
            for idx, (x, y) in enumerate(pairs):
                a_xy, b_xy = a_sol[idx], H - a_sol[idx]
                for sx in range(2):
                    for sy in range(2):
                        v = a_xy if sx == sy else b_xy
                        K8[2 * x + sx][2 * y + sy] = v
                        K8[2 * y + sy][2 * x + sx] = v
            cert = verify_exact_8x8_law(K8, Z)
            cert["C"] = C
            cert["K"] = K8
            cert["cuts"] = cuts
            return cert
        add_cut_q(q)
        cuts += 1
    raise RuntimeError(f"Unbiased MILP exceeded {max_cuts} cuts at Z={Z}")


# ---------------------------------------------------------------------------
# Phase 4B: Continuous Torch Training (Naive vs Whittled Homotopy) + Rounding
# ---------------------------------------------------------------------------

def train_torch_continuous(N, mode="whittled", unbiased=False, seeds=16, rank=3):
    """Compare Naive Adam vs Whittled Homotopy (proved flat-Z gauge V^T F_x = e_0 + decaying
    Bell-basin repulsion). Returns best feasible S, count, and best table W = M K M^T.
    """
    import torch
    torch.set_default_dtype(torch.float64)
    best_S = -1.0
    best_W = None
    best_meta = None
    feas_cnt = 0
    e0 = torch.zeros(rank)
    e0[0] = 1.0

    for seed in range(seeds):
        torch.manual_seed(31415 + 1000 * N + 29 * seed + (7 if unbiased else 0) + (0 if mode == "naive" else 5))
        if mode == "naive":
            V = torch.randn(N, rank, requires_grad=True)
            logM = (0.3 * torch.randn(8, N)).detach().requires_grad_(True)
            params = [V, logM]
            opt = torch.optim.Adam(params, lr=0.05)
            for _ in range(800):
                opt.zero_grad()
                K = V @ V.T
                M = torch.exp(logM)
                Mp, Mn = M[0::2], M[1::2]
                F, G = Mp + Mn, Mp - Mn
                Zmat = F @ K @ F.T
                Zm = Zmat.mean().clamp(min=1e-10)
                Emat = (G @ K @ G.T) / Zm
                S = Emat[0, 2] + Emat[0, 3] + Emat[1, 2] - Emat[1, 3]
                loss = -S + 50.0 * (Zmat / Zm - 1.0).pow(2).sum() + 50.0 * torch.relu(-K / Zm).pow(2).sum()
                if unbiased:
                    loss = loss + 50.0 * ((G @ K @ F.T) / Zm).pow(2).sum()
                loss.backward()
                opt.step()
            with torch.no_grad():
                K = (V @ V.T).numpy()
                M = torch.exp(logM).numpy()
                Mp, Mn = M[0::2], M[1::2]
                F, G = Mp + Mn, Mp - Mn
        else:
            v0 = torch.ones(N, 1) + 0.1 * torch.randn(N, 1)
            vt = torch.randn(N, rank - 1)
            vt = vt / (vt.norm(dim=1, keepdim=True) + 1e-8)
            V = torch.cat([v0, vt], dim=1).detach().requires_grad_(True)
            f_raw = (0.5 * torch.randn(4, N)).detach().requires_grad_(True)
            gamma = (0.8 * torch.randn(4, N)).detach().requires_grad_(True)
            params = [V, f_raw, gamma]
            opt = torch.optim.Adam(params, lr=0.05)
            for step in range(800):
                opt.zero_grad()
                t = step / 799.0
                K = V @ V.T
                F = f_raw.pow(2)
                G = F * torch.tanh(gamma)
                VF, VG = F @ V, G @ V
                Zm = (VF @ VF.T).mean().clamp(min=1e-10)
                Emat = (VG @ VG.T) / Zm
                S = Emat[0, 2] + Emat[0, 3] + Emat[1, 2] - Emat[1, 3]
                lam = 10.0 + 300.0 * (t ** 2)
                k_sc = K.diag().mean().clamp(min=1e-8)
                Fn = F / (F.sum(dim=1, keepdim=True) + 1e-8)
                ov = Fn @ Fn.T
                loss_rep = (1.0 * (1.0 - t) ** 2) * (ov.sum() - ov.diag().sum())
                loss_m = (lam if unbiased else 2.0 * (1.0 - t) ** 2) * VG[:, 0].pow(2).sum()
                loss = (
                    -S
                    + lam * (VF - e0.unsqueeze(0)).pow(2).sum()
                    + lam * torch.relu(-K / k_sc).pow(2).sum()
                    + loss_rep
                    + loss_m
                )
                loss.backward()
                opt.step()

            for lam_lb in (1e3, 2e4, 5e5):
                opt_lb = torch.optim.LBFGS(params, lr=0.5, max_iter=120, line_search_fn="strong_wolfe")
                def closure():
                    opt_lb.zero_grad()
                    K = V @ V.T
                    F = f_raw.pow(2)
                    G = F * torch.tanh(gamma)
                    VF, VG = F @ V, G @ V
                    Zm = (VF @ VF.T).mean().clamp(min=1e-10)
                    Emat = (VG @ VG.T) / Zm
                    S = Emat[0, 2] + Emat[0, 3] + Emat[1, 2] - Emat[1, 3]
                    k_sc = K.diag().mean().clamp(min=1e-8)
                    loss = (
                        -S
                        + lam_lb * (VF - e0.unsqueeze(0)).pow(2).sum()
                        + lam_lb * torch.relu(-K / k_sc).pow(2).sum()
                    )
                    if unbiased:
                        loss = loss + lam_lb * VG[:, 0].pow(2).sum()
                    loss.backward()
                    return loss
                opt_lb.step(closure)

            with torch.no_grad():
                K = (V @ V.T).numpy()
                F = f_raw.pow(2).numpy()
                G = F * np.tanh(gamma.numpy())
                Mp = 0.5 * (F + G)
                Mn = 0.5 * (F - G)
                M = np.zeros((8, N))
                M[0::2], M[1::2] = Mp, Mn

        Zmat = F @ K @ F.T
        sc = float(np.mean(Zmat))
        if sc <= 1e-10:
            continue
        K /= sc
        Zmat /= sc
        Emat = G @ K @ G.T
        Mmat = G @ K @ F.T
        err_Z = float(np.max(np.abs(Zmat - 1.0)))
        err_u = float(np.max(np.abs(Mmat))) if unbiased else 0.0
        min_K = float(np.min(K))
        S_val = float(Emat[0, 2] + Emat[0, 3] + Emat[1, 2] - Emat[1, 3])
        tol_Z = 5e-3 if mode == "naive" else 1e-4
        tol_K = -1e-3 if mode == "naive" else -1e-5
        if err_Z < tol_Z and err_u < tol_Z and min_K > tol_K:
            feas_cnt += 1
            if S_val > best_S:
                best_S = S_val
                best_W = M @ K @ M.T
                zK = int(np.sum(K < 1e-4))
                best_meta = (err_Z, min_K, zK)
    return best_S, feas_cnt, best_W, best_meta


def quantize_continuous_table(W_cont, Z):
    """Honest test of rounding a continuous trained 8x8 unbiased table W_cont (flat Z=1)
    to an exact integer flat-Z PSD table by shrinking slightly inward by (1 - delta) and
    rounding off-diagonal blocks, then verifying exact rational LDL^T PSD.
    """
    # Symmetrize into unbiased 4x4 C_cont = E_{xy} in [-1, 1]
    C_cont = np.zeros((4, 4))
    for x in range(4):
        for y in range(4):
            C_cont[x, y] = (
                W_cont[2 * x, 2 * y] - W_cont[2 * x, 2 * y + 1]
                - W_cont[2 * x + 1, 2 * y] + W_cont[2 * x + 1, 2 * y + 1]
            )
    C_cont = 0.5 * (C_cont + C_cont.T)
    H = Z // 2
    best = None
    # Sweep small shrinkage factors s in [0.90, 1.00] to stay inside PSD cone after integer rounding
    for k in range(201):
        s = 1.0 - 0.0005 * k
        a = np.zeros((4, 4), dtype=int)
        for x in range(4):
            a[x, x] = H  # maximize diagonal headroom C_{xx} = Z
            for y in range(x + 1, 4):
                axy = int(round((s * C_cont[x, y] + 1.0) * Z / 4.0))
                axy = max(0, min(H, axy))
                a[x, y] = axy
                a[y, x] = axy
        C_int = [[4 * int(a[x, y]) - Z for y in range(4)] for x in range(4)]
        ok, _ = exact_ldlt_psd(C_int)
        if ok:
            K8 = [[0] * 8 for _ in range(8)]
            for x in range(4):
                for y in range(4):
                    axy, bxy = int(a[x, y]), H - int(a[x, y])
                    for sx in range(2):
                        for sy in range(2):
                            K8[2 * x + sx][2 * y + sy] = axy if sx == sy else bxy
            cert = verify_exact_8x8_law(K8, Z)
            if best is None or cert["S"] > best["S"]:
                best = cert
            break  # first (least-shrunk) feasible rounding
    return best


# ---------------------------------------------------------------------------
# Phase 5: Automatic Template & Recurrence Discovery + Zero-Shot Extrapolation
# ---------------------------------------------------------------------------

def phase5_induce_and_extrapolate(unb_frontier):
    """Feed ONLY the MILP-discovered unbiased frontier matrices (Z <= 120) to:
      1. Extract the 3-parameter linear template C(c, a, b) = 4*(c*I + a*M1 + b*M2) from C*(20);
      2. Discover the exact PSD law a^2 + b^2 <= c^2 symbolically via SymPy;
      3. Fit the minimal 2-term linear integer recurrence x_{k+1} = alpha*x_k + beta*x_{k-1}
         to the MILP-discovered rank-3 sequence (c = [1, 5, 29], s = a+b = [1, 7, 41]);
      4. Extrapolate ZERO-SHOT to unseen k = 3..8 (down to eps < 1e-12), certifying EVERY
         8x8 integer matrix (unbiased Z=4c, biased Z=2c on odd k, and rank-5 branch)
         in exact rational LDL^T arithmetic, and compare raw-table vs generator MDL!
    """
    print("\n=== Phase 5: Automatic Template & Recurrence Discovery -> Zero-Shot Extrapolation ===")
    by_Z = {r["Z"]: r for r in unb_frontier}
    C20 = by_Z[20]["C"]
    # Step 1: Extract template matrices M1, M2 directly from C*(20) / 4
    C20_q = [[C20[i][j] // 4 for j in range(4)] for i in range(4)]
    c_val = C20_q[0][0]
    a_val = abs(C20_q[0][2])
    b_val = abs(C20_q[0][3])
    assert {a_val, b_val} == {3, 4} and c_val == 5
    # Build M1 (positions where |C20_q| == a_val) and M2 (positions where |C20_q| == b_val)
    M1 = [[(1 if C20_q[i][j] == a_val else (-1 if C20_q[i][j] == -a_val else 0)) for j in range(4)] for i in range(4)]
    M2 = [[(1 if C20_q[i][j] == b_val else (-1 if C20_q[i][j] == -b_val else 0)) for j in range(4)] for i in range(4)]
    # Verify C*(12), C*(20), C*(68), C*(116) ALL lie in span{I, M1, M2}!
    for Z_chk in (12, 20, 68, 116):
        Cq = [[by_Z[Z_chk]["C"][i][j] // 4 for j in range(4)] for i in range(4)]
        cc, aa, bb = Cq[0][0], Cq[0][2], Cq[0][3]
        for i in range(4):
            for j in range(4):
                pred = (cc if i == j else 0) + aa * M1[i][j] + bb * M2[i][j]
                assert Cq[i][j] == pred, f"Template mismatch at Z={Z_chk} ({i},{j})"
    print("  [1] Extracted 3-parameter template C(c,a,b) = 4*(c*I + a*M1 + b*M2) directly from MILP C*(20).")
    print("      It also fits the optima at Z = 12, 68, 116.")
    off = []
    for Z_chk in (8, 64):  # frontier optima the template does not describe
        Cz = by_Z[Z_chk]["C"]
        if any(4 * ((Cz[0][0] // 4 if i == j else 0) + Cz[0][2] // 4 * M1[i][j] + Cz[0][3] // 4 * M2[i][j]) != Cz[i][j]
               for i in range(4) for j in range(4)):
            off.append(Z_chk)
    assert off == [8, 64]
    print("      It does NOT fit the frontier optima at Z = 8 and 64, which the recurrence below leaves out.")

    # Step 2: Symbolic eigenvalue law via SymPy
    c_s, a_s, b_s, lam_s = sp.symbols("c a b lam", real=True)
    M_sym = 4 * (c_s * sp.eye(4) + a_s * sp.Matrix(M1) + b_s * sp.Matrix(M2))
    charpoly = sp.factor((M_sym - lam_s * sp.eye(4)).det())
    eigs = list(M_sym.eigenvals().keys())
    print(f"  [2] SymPy discovered exact eigenvalues of C(c,a,b): {eigs}")
    print(f"      Charpoly = {charpoly}  ==>  PSD iff a^2 + b^2 <= c^2, S = 2*(a + b)/c.")

    # Step 3: Minimal 2-term linear integer recurrence fit from MILP optima (Z <= 120 ONLY)
    # The terms are selected here, not by the search: the optima that fit the template, rank 3, plus the trivial Z = 4 law.
    # Two unknowns, two equations; the independent checks are d = +-1 and the rank-5 branch.
    # Rank-3 sequence: Z=4 (trivial local c=1,a=1,b=0), Z=20 (c=5,a=3,b=4), Z=116 (c=29,a=21,b=20)
    c_obs = [1, by_Z[20]["C"][0][0] // 4, by_Z[116]["C"][0][0] // 4]
    s_obs = [1, (by_Z[20]["C"][0][2] + by_Z[20]["C"][0][3]) // 4, (by_Z[116]["C"][0][2] + by_Z[116]["C"][0][3]) // 4]
    d_obs = [1, (by_Z[20]["C"][0][2] - by_Z[20]["C"][0][3]) // 4, (by_Z[116]["C"][0][2] - by_Z[116]["C"][0][3]) // 4]
    # Note: c_2 = alpha * c_1 + beta * c_0 and s_2 = alpha * s_1 + beta * s_0 -> exact 2x2 linear solve!
    sol = sp.linsolve(
        [c_obs[1] * sp.Symbol("al") + c_obs[0] * sp.Symbol("be") - c_obs[2],
         s_obs[1] * sp.Symbol("al") + s_obs[0] * sp.Symbol("be") - s_obs[2]],
        (sp.Symbol("al"), sp.Symbol("be")),
    )
    alpha, beta = [int(v) for v in list(sol)[0]]
    assert alpha == 6 and beta == -1
    # Check alternating difference d_k = (-1)^k
    assert d_obs == [1, -1, 1]
    # Also check rank-5 MILP branch: (c, a) = (1, 0), (3, 2), (17, 12) obeys the SAME recurrence!
    c5_obs = [1, by_Z[12]["C"][0][0] // 4, by_Z[68]["C"][0][0] // 4]
    a5_obs = [0, by_Z[12]["C"][0][2] // 4, by_Z[68]["C"][0][2] // 4]
    assert alpha * c5_obs[1] + beta * c5_obs[0] == c5_obs[2]
    assert alpha * a5_obs[1] + beta * a5_obs[0] == a5_obs[2]
    print(f"  [3] Minimal recurrence fitted ONLY on MILP Z <= 120: x_{{k+1}} = {alpha}*x_k + ({beta})*x_{{k-1}}")
    print(f"      Matches BOTH rank-3 branch c={c_obs}, s={s_obs} AND rank-5 branch c={c5_obs}, a={a5_obs}!")

    # Step 4: Zero-shot extrapolation to unseen k = 3..8 (down to eps < 1e-12!)
    print("\n  [4] Extrapolation to held-out precision (Exact Rational LDL^T Certified):")
    print("      k |  Branch  |         Z |        eps | Z*sqrt(eps) | Rank | Raw MDL (bits) | Gen MDL (bits)")
    print("      --+----------+-----------+------------+-------------+------+----------------+---------------")
    c_seq, s_seq = list(c_obs), list(s_obs)
    c5_seq, a5_seq = list(c5_obs), list(a5_obs)
    gen_rule_bits = 32  # fixed bits for (alpha=6, beta=-1, M1, M2, init)

    for k in range(3, 9):
        ck = alpha * c_seq[-1] + beta * c_seq[-2]
        sk = alpha * s_seq[-1] + beta * s_seq[-2]
        c_seq.append(ck)
        s_seq.append(sk)
        dk = 1 if k % 2 == 0 else -1
        ak = (sk + dk) // 2
        bk = (sk - dk) // 2
        Z = 4 * ck
        # Build full 8x8 integer matrix from template
        C = [[4 * ((ck if i == j else 0) + ak * M1[i][j] + bk * M2[i][j]) for j in range(4)] for i in range(4)]
        K8 = [[0] * 8 for _ in range(8)]
        for x in range(4):
            for y in range(4):
                axy = (C[x][y] + Z) // 4
                bxy = Z // 2 - axy
                for sx in range(2):
                    for sy in range(2):
                        K8[2 * x + sx][2 * y + sy] = axy if sx == sy else bxy
        cert = verify_exact_8x8_law(K8, Z)
        assert cert["rank"] == 3 and cert["zeros"] == 8
        eps = TSIR - float(cert["S"])
        z_rt = Z * math.sqrt(eps)
        gen_bits = gen_rule_bits + math.ceil(math.log2(k + 1))
        print(
            f"      {k} | Rank-3   | {Z:9d} | {eps:10.3e} |      {z_rt:6.4f} |    {cert['rank']} | "
            f"      {cert['raw_mdl_bits']:4d}     |       {gen_bits:3d}"
        )

        # Also check the rank-5 branch on k = 3..6!
        if k <= 6:
            c5k = alpha * c5_seq[-1] + beta * c5_seq[-2]
            a5k = alpha * a5_seq[-1] + beta * a5_seq[-2]
            c5_seq.append(c5k)
            a5_seq.append(a5k)
            Z5 = 4 * c5k
            C5 = [[4 * ((c5k if i == j else 0) + a5k * M1[i][j] + a5k * M2[i][j]) for j in range(4)] for i in range(4)]
            K8_5 = [[0] * 8 for _ in range(8)]
            for x in range(4):
                for y in range(4):
                    axy = (C5[x][y] + Z5) // 4
                    bxy = Z5 // 2 - axy
                    for sx in range(2):
                        for sy in range(2):
                            K8_5[2 * x + sx][2 * y + sy] = axy if sx == sy else bxy
            cert5 = verify_exact_8x8_law(K8_5, Z5)
            assert cert5["rank"] == 5 and cert5["zeros"] == 8
            eps5 = TSIR - float(cert5["S"])
            print(
                f"      {k} | Rank-5   | {Z5:9d} | {eps5:10.3e} |      {Z5 * math.sqrt(eps5):6.4f} |    {cert5['rank']} | "
                f"      {cert5['raw_mdl_bits']:4d}     |       {gen_bits:3d}"
            )
    print("  [PASS] All extrapolated rank-3 and rank-5 matrices certified exact PSD & flat-Z!")


def main(ci=False):
    t0 = time.time()
    zmax = 12 if ci else 36
    print(f"=== PHASE 4A-1: Exact General (Biased Allowed) 8x8 MILP + Integer PSD Cuts (Z = 1..{zmax}) ===")
    gen_res = {}
    for Z in range(1, zmax + 1):
        r = solve_general_milp(Z)
        gen_res[Z] = r
        Sf = float(r["S"])
        eps = TSIR - Sf
        if Z <= 12 or Z % 4 == 0:
            print(
                f"  Z={Z:2d}: S*={str(r['S']):7s} ({Sf:.6f}), rank={r['rank']}, zeros={r['zeros']:2d}, "
                f"Z*sqrt(eps)={Z*math.sqrt(eps):.4f}, MDL={r['raw_mdl_bits']:3d}b, cuts={r['cuts']}"
            )
    assert all(gen_res[z]["S"] == 2 for z in range(1, 8))
    assert gen_res[8]["S"] == Fraction(5, 2)
    assert gen_res[9]["S"] == Fraction(22, 9)
    assert gen_res[10]["S"] == Fraction(14, 5)
    assert gen_res[11]["S"] == Fraction(30, 11)
    assert all(gen_res[z]["S"] <= Fraction(14, 5) for z in range(11, zmax + 1))
    print("  [PASS] T1.1 general MILP certified Z<=7 local, Z=8 (5/2), Z=9 (22/9), Z=10 (14/5 = biased Pell (3,4,5))!")

    print("\n=== PHASE 4A-2: Exact Unbiased 8x8 MILP + Integer PSD Cuts (even Z = 2..120) ===")
    best_S = Fraction(0)
    unb_frontier = []
    for Z in range(2, 122, 2):
        r = solve_unbiased_milp(Z)
        if r["S"] > best_S:
            best_S = r["S"]
            unb_frontier.append(r)
            Sf = float(r["S"])
            eps = TSIR - Sf
            print(
                f"  [FRONTIER] Z={Z:3d}: S*={str(r['S']):8s} ({Sf:.8f}), eps={eps:.3e}, "
                f"Z*sqrt(eps)={Z*math.sqrt(eps):.4f}, rank={r['rank']}, zeros={r['zeros']:2d}, "
                f"MDL={r['raw_mdl_bits']:3d}b, cuts={r['cuts']}"
            )
    f_map = {r["Z"]: r["S"] for r in unb_frontier}
    assert f_map[8] == Fraction(5, 2) and f_map[20] == Fraction(14, 5) and f_map[116] == Fraction(82, 29)
    assert f_map[12] == Fraction(8, 3) and f_map[68] == Fraction(48, 17)
    print("  [PASS] T1.1/T1.2 unbiased MILP rediscovered BOTH rank-3 Pell (14/5, 82/29) AND rank-5 even-convergent (8/3, 48/17)!")

    if not ci:
        print("\n=== PHASE 4B: Torch Continuous Training (Naive Adam vs Whittled Homotopy, N = 5..8) ===")
        best_unb_W8 = None
        for unb in (False, True):
            tag = "UNBIASED" if unb else "GENERAL"
            print(f"  -- {tag} --")
            for N in (5, 6, 7, 8):
                sn, cn, _, _ = train_torch_continuous(N, mode="naive", unbiased=unb, seeds=12, rank=3)
                sw, cw, Ww, mw = train_torch_continuous(N, mode="whittled", unbiased=unb, seeds=16, rank=3)
                print(
                    f"    N={N}: Naive={sn:.5f} ({cn:2d}/12) | "
                    f"Whittled={sw:.6f} (gap={TSIR - sw:.2e}, {cw:2d}/16, errZ={mw[0]:.1e}, zK={mw[2]:2d})"
                )
                if unb and N == 8:
                    best_unb_W8 = Ww

        print("\n=== PHASE 4B (T1.4): Honest Integer Quantization of Continuous-Trained N=8 Table ===")
        assert best_unb_W8 is not None
        for Z_q in (20, 68, 116, 400, 1000):
            qcert = quantize_continuous_table(best_unb_W8, Z_q)
            if qcert is not None:
                Sf = float(qcert["S"])
                eps = TSIR - Sf
                print(
                    f"  Z={Z_q:4d}: quantized S={str(qcert['S']):10s} ({Sf:.6f}), eps={eps:.3e}, "
                    f"Z*sqrt(eps)={Z_q*math.sqrt(eps):.2f}, rank={qcert['rank']}"
                )
            else:
                print(f"  Z={Z_q:4d}: no feasible rounding found")

    phase5_induce_and_extrapolate(unb_frontier)

    print(f"\nALL T1 WHITTLE-WIRE-TRAIN CHECKS COMPLETED in {time.time() - t0:.1f}s.")


if __name__ == "__main__":
    main(ci="--ci" in sys.argv[1:])
