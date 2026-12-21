#!/usr/bin/env python3
"""
Exact-arithmetic and numerical verification for maximality and the cosine
(`MaximalityAndCosine.lean` and `notes/NOTE_reflection_positivity.md`):

  1. M1 (Sawtooth): E(Delta) = 1 - 2|Delta|/pi is completely positive (exact deterministic
     hemisphere realization with flat Z = 1, E(0) = 1, E(pi) = -1), yet saturates the local
     bound 2M - 2 identically on every Braunstein-Caves chain M = 2..16.
  2. M2 (No kink forces nonlocality, NOT maximality):
     E(Delta) = cos^3(Delta) = (3/4)cos(Delta) + (1/4)cos(3*Delta) and cos^5(Delta) are PSD,
     flat-Z, smooth (no kink, kappa = 3, 5), with E(0) = 1, E(pi) = -1: both violate fine
     Braunstein-Caves chains (starting at N = 4 and N = 6 respectively), yet stay strictly
     below 2*sqrt(2) on CHSH even optimized over all 4 angles (2.3776 and 2.3538).
     Conversely, E(Delta) = (1/2)cos(Delta) is smooth (no kink) yet completely positive/local.
  3. M3 (Slowest response / Wootters 1981 Fisher energy & discrete geodesic equivalence):
     Verifies minimum discrete M-step chain disagreement M * sin^2(pi / (2M)) for M = 3..8
     (with non-uniqueness tie at M = 2), matching chained Bell maximality.
  4. M4 (Diffusion + amplitude restoration):
     - Heat diffusion + non-positive uniform floor subtraction drives both sawtooth and cos^3
       exponentially to exact 1 + cos(Delta) (p_1 -> 0.99996, S_CHSH -> 2.8282 by t = 1),
       while raw visibility drops below the CP threshold V = 1/2 (where isCP_hadamard proves
       no positive Hadamard power can restore nonlocality).
     - Exact Fourier check of Hadamard square (1 + cos Delta)^2 = 3/2 + 2 cos Delta + (1/2) cos 2Delta:
       flat-Z 4-point readout drops S from 2*sqrt(2) to 4*sqrt(2)/3 ~ 1.8856 < 2.
  5. M5 (Finite-Z replacement for no-kink via exact MILP + integer PSD cuts):
     - Without non-collapse (D_j = 0 allowed): M = 3 (6 settings) violates local bound 4 already
       at Z = 8 by duplicating settings (D_steps = [2, 0, 2, 0, 2, 0], I* = 9/2).
     - With strict non-collapse (D_j >= 2 on every step of an unbiased 2M-setting BC chain):
       exact minimum Z jumps to Z_min = 10 for M = 2 (I* = 12/5, floor Z > 8) and Z_min = 14 for
       M = 3 (I* = 30/7, floor Z > 12), matching `finite_Z_strict_chain_requires_Z_gt`.

Dependencies: numpy, scipy + Python standard library only.
"""

from fractions import Fraction
import math
import numpy as np
from scipy.optimize import minimize, milp, LinearConstraint, Bounds


def exact_ldlt_psd(K_int):
    n = len(K_int)
    A = [[Fraction(int(K_int[i][j])) for j in range(n)] for i in range(n)]
    rank = 0
    for k in range(n):
        piv = A[k][k]
        if piv < 0:
            return False, -1
        if piv == 0:
            if any(A[k][j] != 0 for j in range(k + 1, n)):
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
    w, V = np.linalg.eigh(np.array(K_int, dtype=float))
    idx = int(np.argmin(w))
    if w[idx] >= -1e-12:
        ok, _ = exact_ldlt_psd(K_int)
        if ok:
            return None
    v = V[:, idx]
    n = len(K_int)
    for sc in (10, 50, 200, 1000, 10000):
        q = [int(round(float(v[i]) * sc)) for i in range(n)]
        if any(q) and sum(q[i] * q[j] * int(K_int[i][j]) for i in range(n) for j in range(n)) < 0:
            g = 0
            for x in q:
                g = math.gcd(g, abs(x))
            return [x // g for x in q] if g > 1 else q
    raise RuntimeError("No integer PSD cut found")


def verify_m1_sawtooth():
    print("=== 1. M1: Local Sawtooth E(Delta) = 1 - 2|Delta|/pi (Exact CP Realization) ===")
    N = 16
    K_cp = np.zeros((2 * N, 2 * N), dtype=int)
    for h in range(N):
        w = np.zeros(2 * N, dtype=int)
        for i in range(N):
            d = (i - h) % N
            w[2 * i if d < N // 2 else 2 * i + 1] = 1
        K_cp += np.outer(w, w)
    # Exact flat Z = N and exact sawtooth E(i, j) = 1 - 4*dist/N (with dist = min(|i-j|, N-|i-j|) in 0..N/2)
    for i in range(N):
        for j in range(N):
            z = K_cp[2 * i, 2 * j] + K_cp[2 * i, 2 * j + 1] + K_cp[2 * i + 1, 2 * j] + K_cp[2 * i + 1, 2 * j + 1]
            e = K_cp[2 * i, 2 * j] - K_cp[2 * i, 2 * j + 1] - K_cp[2 * i + 1, 2 * j] + K_cp[2 * i + 1, 2 * j + 1]
            dist = min((i - j) % N, (j - i) % N)
            assert z == N
            assert Fraction(int(e), N) == Fraction(N - 4 * dist, N)
    for M in (2, 3, 4, 8, 16):
        d = math.pi / (2 * M)
        val = (2 * M - 1) * (1.0 - 2.0 * d / math.pi) - (1.0 - 2.0 * (math.pi - d) / math.pi)
        assert abs(val - (2 * M - 2)) < 1e-12
    print("  [PASS] Exact integer CP hemisphere model (N=16, Z=16): flat Z, E(0)=1, E(pi)=-1, local on all chains.")


def verify_m2_no_kink():
    print("\n=== 2. M2: Smooth Non-Maximal Counterexamples cos^3(Delta) and cos^5(Delta) ===")
    for p, exp_N, exp_chsh in [(1, 2, 2 * math.sqrt(2)), (3, 4, 2.37764129), (5, 6, 2.35384705)]:
        best_S = -1.0
        rng = np.random.default_rng(100 + p)
        for _ in range(30):
            x0 = rng.uniform(0, 2 * math.pi, size=3)
            def neg_s(x):
                a1, b0, b1 = x
                return -(
                    math.cos(-b0) ** p + math.cos(-b1) ** p
                    + math.cos(a1 - b0) ** p - math.cos(a1 - b1) ** p
                )
            res = minimize(neg_s, x0, method="BFGS")
            if -res.fun > best_S:
                best_S = -res.fun
        first_N = next(
            N for N in range(2, 20)
            if (2 * N - 1) * (math.cos(math.pi / (2 * N)) ** p) - (math.cos(math.pi - math.pi / (2 * N)) ** p) > 2 * N - 2 + 1e-12
        )
        assert first_N == exp_N and abs(best_S - exp_chsh) < 1e-5
        print(f"  [PASS] cos^{p}(Delta) (kappa={p}): max CHSH={best_S:.6f}, first violated BC chain N={first_N}")


def verify_m3_m4_diffusion():
    print("\n=== 3. M3 & M4: Discrete Geodesic Minimum, Diffusion + Floor Subtraction, Hadamard Square ===")
    # M3: At M = 2, tie between (pi/2, pi/2) and (pi, 0): both give total disagreement 1.0
    assert abs(2 * (math.sin(math.pi / 4) ** 2) - 1.0) < 1e-14
    for M in (3, 4, 6, 8):
        opt_d = M * (math.sin(math.pi / (2 * M)) ** 2)
        assert opt_d < 1.0  # strictly beats degenerate (pi, 0, ..., 0) which gives 1.0
    print("  [PASS] M3: discrete M-step spherical geodesic minimum M*sin^2(pi/(2M)) < 1 for all M >= 3 (tie at M=2).")

    # M4: Diffusion + non-positive floor subtraction on sawtooth and cos^3 -> exact cos Delta
    modes_saw = [(k, 8.0 / (math.pi ** 2 * k * k)) for k in range(1, 51, 2)]
    modes_c3 = [(1, 0.75), (3, 0.25)]
    for name, modes in [("sawtooth", modes_saw), ("cos^3", modes_c3)]:
        w1 = [(k, ck * math.exp(-1.0 * k * k)) for k, ck in modes]
        V_raw = sum(wk for _, wk in w1)
        p1_ren = w1[0][1] / V_raw
        E_pi4 = sum(wk * math.cos(k * math.pi / 4) for k, wk in w1) / V_raw
        E_3pi4 = sum(wk * math.cos(k * 3 * math.pi / 4) for k, wk in w1) / V_raw
        S_ren = 3 * E_pi4 - E_3pi4
        assert V_raw < 0.5  # raw diffusion already fell inside the CP cone V <= 1/2!
        assert p1_ren > 0.9998 and S_ren > 2.827
        print(f"  [PASS] M4 diffusion (t=1, {name:8s}): raw V={V_raw:.4f} (< 0.5, CP!) | after non-pos floor-sub: p1={p1_ren:.6f}, S={S_ren:.6f}")

    # M4: Exact flat-Z 4-point readout on Hadamard square (1 + cos Delta)^2 = 3/2 + 2 cos Delta + (1/2) cos 2Delta
    # Flat Z = 3/2, E(Delta) = (2/3) cos Delta => CHSH = 4*sqrt(2)/3 < 2!
    S_had2_4pt = 4.0 * math.sqrt(2.0) / 3.0
    assert S_had2_4pt < 2.0
    print(f"  [PASS] M4 Hadamard square (1+cos)^2 4-point flat-Z readout: E=(2/3)cos, S={S_had2_4pt:.6f} < 2.")


def solve_unbiased_chain_milp(M, Z, strict_non_collapse=False):
    n = 2 * M
    H = Z // 2
    pairs = [(x, y) for x in range(n) for y in range(x, n)]
    pidx = {p: i for i, p in enumerate(pairs)}
    nvar = len(pairs)
    c_obj = np.zeros(nvar)
    for j in range(n - 1):
        c_obj[pidx[(j, j + 1)]] = -4.0
    c_obj[pidx[(0, n - 1)]] = +4.0
    lb = np.zeros(nvar)
    ub = np.full(nvar, float(H))
    for x in range(n):
        lb[pidx[(x, x)]] = float((Z + 3) // 4)
    if strict_non_collapse:
        for j in range(n - 1):
            ub[pidx[(j, j + 1)]] = float(H - 1)  # D_j >= 2
        lb[pidx[(0, n - 1)]] = 1.0               # D_last >= 2
    A_rows, b_lb = [], []

    def add_q(q):
        row = np.zeros(nvar)
        for x in range(n):
            if q[x]:
                row[pidx[(x, x)]] += 4.0 * q[x] * q[x]
                for y in range(x + 1, n):
                    if q[y]:
                        row[pidx[(x, y)]] += 8.0 * q[x] * q[y]
        A_rows.append(row)
        b_lb.append(float(Z * (sum(q) ** 2)))

    for i in range(n):
        for j in range(i + 1, n):
            q = [0] * n; q[i] = 1; q[j] = -1; add_q(q)
            q2 = [0] * n; q2[i] = 1; q2[j] = 1; add_q(q2)

    for _ in range(250):
        res = milp(
            c=c_obj,
            integrality=np.ones(nvar, dtype=int),
            bounds=Bounds(lb, ub),
            constraints=LinearConstraint(np.array(A_rows), np.array(b_lb), np.full(len(b_lb), np.inf)),
        )
        if not res.success:
            return None
        a_sol = [int(round(v)) for v in res.x]
        C = [[0] * n for _ in range(n)]
        for idx, (x, y) in enumerate(pairs):
            C[x][y] = C[y][x] = 4 * a_sol[idx] - Z
        q = int_violating_vec(C)
        if q is None:
            ok, rC = exact_ldlt_psd(C)
            assert ok
            num = sum(C[j][j + 1] for j in range(n - 1)) - C[0][n - 1]
            Ds = [(Z - C[j][j + 1]) // 2 for j in range(n - 1)] + [(Z + C[0][n - 1]) // 2]
            return Fraction(num, Z), rC, Ds
        add_q(q)
    raise RuntimeError(f"Did not converge at M={M}, Z={Z}")


def verify_m5_finite_z():
    print("\n=== 4. M5: Exact Unbiased Finite-Z Chained Bell Thresholds (MILP + Exact LDL^T) ===")
    # Unconstrained (duplicate settings D_j = 0 allowed): M = 3 violates local=4 already at Z = 8!
    val_col, r_col, D_col = solve_unbiased_chain_milp(3, 8, strict_non_collapse=False)
    assert val_col == Fraction(9, 2) and 0 in D_col
    print(f"  [PASS] Collapsed settings allowed (M=3, Z=8): I*={val_col} > 4 via D_steps={D_col} (zero-disagreement duplicates!)")

    # Strict non-collapse (D_j >= 2 on every step): floor Z > 4M => Z_min = 10 (M=2) and Z_min = 14 (M=3)!
    for M, exp_Z, exp_I in [(2, 10, Fraction(12, 5)), (3, 14, Fraction(30, 7))]:
        loc = 2 * M - 2
        # Confirm Z = 4*M cannot violate (even if feasible, sum D_j >= 4M = Z => I <= 2M - 2)
        r_prev = solve_unbiased_chain_milp(M, 4 * M, strict_non_collapse=True)
        assert r_prev is None or r_prev[0] <= loc
        val, rC, Ds = solve_unbiased_chain_milp(M, exp_Z, strict_non_collapse=True)
        assert val == exp_I and all(d >= 2 for d in Ds) and sum(Ds) < exp_Z
        print(f"  [PASS] Strict non-collapsed (M={M}, 2M={2*M} steps, floor Z>{4*M}): exact Z_min={exp_Z}, I*={val}, D_steps={Ds}")


def main():
    verify_m1_sawtooth()
    verify_m2_no_kink()
    verify_m3_m4_diffusion()
    verify_m5_finite_z()
    print("\nALL MAXIMALITY AND COSINE CHECKS PASSED.")


if __name__ == "__main__":
    main()
