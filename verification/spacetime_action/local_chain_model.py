#!/usr/bin/env python3
"""
Verification script for the locally-mediated device-particle-source chain
(companion to lean/BellCeilings/LocalChainModel.lean):

  device A --[cos^{2m}(alpha - x)]-- particle A --[1 - cos(alpha - beta)]-- particle B --[cos^{2m}(beta - y)]-- device B

  LC1. Exact Wallis formula c_m = E_{cos^{2m}}[|cos theta|], S_m = 2 sqrt(2) c_m^2,
       exact flat Z, exact no-signalling, mutual information I(X; alpha) per lab,
       and whole-history acceptance Z_m^2 across m = 0, 1, 2, 3, 10, 100.
  LC2. Single-principle random-motion generation:
       (a) Repulsive angle-doubled Haar U(2) weights sin^2(alpha - x) = (1 - cos 2(alpha - x))/2
           at BOTH labs + Haar U(2) source 1 - cos(alpha - beta): exact S_1 = 128 sqrt(2)/(9 pi^2) = 2.0379,
           verified both as forward-only 3-matrix Brownian motion (alpha -> X, beta -> Y, survival = 1)
           and as whole-history acceptance with external settings (acceptance = 25%).
       (b) Undoubled Haar U(2) lab weight 1 - cos(alpha - x) breaks flat Z (Delta Z = 40%)
           and signals (E[a | x, y] != 0).
       (c) m parallel U(2) contacts (or S^{2m+1} Brownian motion) sharpen to sin^{2m} (S -> 2 sqrt(2)),
           whereas m serial U(2) links convolve and flatten the 2nd harmonic as 2^{-m} (S < 2 for m_ser >= 2).
  LC3. 3D spherical chain (S^2) with Krishnapur source 1 - a.b and weight (a.x)^{2m}:
       flat Z, no-signalling, c_m^{(3D)} = (2m+1)/(2m+2), first violation at m = 3 (S_3 = 2.1655 > 2).

Dependencies: numpy, scipy only.
"""

import math
import numpy as np


def exact_c_m_and_Z_m(m):
    """Exact Wallis c_m = E_{cos^{2m}}[|cos theta|] and Z_m = E_unif[cos^{2m}(theta)]."""
    c = 2.0 / math.pi
    Z = 1.0
    for k in range(m):
        c *= (2 * k + 2) ** 2 / ((2 * k + 1) * (2 * k + 3))
        Z *= (2 * k + 1) / (2 * k + 2)
    return c, Z


def exact_I_X_alpha_bits(m, n_grid=16384):
    """Shared information I(X; alpha) in bits per lab under w_m(theta) = cos^{2m}(theta)."""
    if m == 0:
        return 0.0
    th = np.linspace(0.0, 2.0 * math.pi, n_grid, endpoint=False)
    w = np.cos(th) ** (2 * m)
    Z = np.mean(w)
    p = w / Z
    nz = p > 0
    return float(np.mean(p[nz] * np.log2(p[nz])))


def check_lc1_exact_table_and_properties():
    print("=== 1. LC1: Exact Table for cos^{2m}(alpha - x) Chain (m = 0, 1, 2, 3, 10, 100) ===")
    print(f"  {'m':>4s} | {'c_m':>8s} | {'S_m = 2rt2 c_m^2':>16s} | {'I(X;a) bits':>11s} | {'Z_m^2 (accept)':>14s}")
    expected_S = {
        0: 8.0 * math.sqrt(2.0) / (math.pi ** 2),
        1: 128.0 * math.sqrt(2.0) / (9.0 * math.pi ** 2),
    }
    for m in [0, 1, 2, 3, 10, 100]:
        c_m, Z_m = exact_c_m_and_Z_m(m)
        S_m = 2.0 * math.sqrt(2.0) * (c_m ** 2)
        I_bits = exact_I_X_alpha_bits(m)
        acc = Z_m ** 2
        if m in expected_S:
            assert abs(S_m - expected_S[m]) < 1e-14
        print(f"  {m:4d} | {c_m:8.5f} | {S_m:16.5f} | {I_bits:11.5f} | {100.0 * acc:13.3f}%")

    # Verify exact I(X; alpha) at m=1 equals 1/ln(2) - 1 = 0.44269504 bits
    I1 = exact_I_X_alpha_bits(1)
    assert abs(I1 - (1.0 / math.log(2.0) - 1.0)) < 1e-5
    assert expected_S[0] < 2.0 < expected_S[1]

    # Direct 2D quadrature check of flat Z, no-signalling, and E_m(x, y) = c_m^2 cos(x - y)
    N = 128
    ang = np.linspace(0.0, 2.0 * math.pi, N, endpoint=False)
    K = 1.0 - np.cos(ang[:, None] - ang[None, :])
    for m in [1, 3, 10]:
        c_m, Z_m = exact_c_m_and_Z_m(m)
        Z_list = []
        max_ns = 0.0
        max_E_err = 0.0
        for x, y in [(0.0, 0.0), (0.0, math.pi / 4), (0.3, 1.7), (math.pi / 2, -math.pi / 4)]:
            wa = np.cos(ang - x) ** (2 * m)
            wb = np.cos(ang - y) ** (2 * m)
            sa = np.sign(np.cos(ang - x))
            sb = -np.sign(np.cos(ang - y))
            W = (wa[:, None] * K * wb[None, :]) / (N * N)
            Z_xy = float(np.sum(W))
            Z_list.append(Z_xy)
            mA = float(np.sum(sa[:, None] * W) / Z_xy)
            mB = float(np.sum(sb[None, :] * W) / Z_xy)
            E_xy = float(np.sum((sa[:, None] * sb[None, :]) * W) / Z_xy)
            max_ns = max(max_ns, abs(mA), abs(mB))
            max_E_err = max(max_E_err, abs(E_xy - (c_m ** 2) * math.cos(x - y)))
        assert max(Z_list) - min(Z_list) < 1e-13
        assert abs(Z_list[0] - Z_m ** 2) < 1e-12
        assert max_ns < 1e-13 and max_E_err < 1e-3  # sgn discretization O(1/N)
    print(f"  [PASS] Exact flat Z, no-signalling (<1e-13), pure cosine E_m = c_m^2 cos(x-y), "
          f"S_0={expected_S[0]:.4f} < 2 < S_1={expected_S[1]:.4f} (I_1={I1:.6f} bits = 1/ln(2)-1).")


def sample_haar_u2_delta(n, rng):
    """Sample eigen-angle separation Delta in [0, 2pi) from Haar U(2) via exact S^3 quaternion."""
    q = rng.normal(size=(n, 4))
    q /= np.linalg.norm(q, axis=1, keepdims=True)
    # psi = arccos(q0) in [0, pi], Delta = 2 psi mod 2pi has density (1 - cos Delta)/(2 pi)
    psi = np.arccos(np.clip(q[:, 0], -1.0, 1.0))
    sign = np.where(rng.random(n) < 0.5, 1.0, -1.0)
    return (sign * 2.0 * psi) % (2.0 * math.pi)


def check_lc2_random_motion_origin(rng):
    print("\n=== 2. LC2: Can Random Motion Produce the Device-Particle Weight by Itself? ===")
    # 2a. Single-principle 3-U(2)-matrix chain at m=1:
    # Source U_S gives (alpha, beta) with density propto 1 - cos(alpha - beta);
    # Lab A interface U_A gives (2 alpha, 2 x) with density propto 1 - cos 2(alpha - x) = 2 sin^2(alpha - x);
    # Lab B interface U_B gives (2 beta, 2 y) with density propto 1 - cos 2(beta - y) = 2 sin^2(beta - y);
    # Outcomes: a = sgn(sin(alpha - x)), b = -sgn(sin(beta - y)).
    n = 300_000
    # Mode 1: Forward-only 3-matrix chain (alpha -> X, beta -> Y, survival = 1.000!)
    alpha = rng.uniform(0.0, 2.0 * math.pi, size=n)
    delta_S = sample_haar_u2_delta(n, rng)
    beta = (alpha - delta_S) % (2.0 * math.pi)
    # Forward-only U_A generates 2(alpha - x) from Haar U(2):
    dA = sample_haar_u2_delta(n, rng)  # 2(alpha - x) in [0, 2pi)
    dB = sample_haar_u2_delta(n, rng)  # 2(beta - y) in [0, 2pi)
    # Choose random branch (+0 or +pi) for x and y (unoriented axis):
    x_fwd = (alpha - 0.5 * dA + math.pi * rng.integers(0, 2, size=n)) % (2.0 * math.pi)
    y_fwd = (beta - 0.5 * dB + math.pi * rng.integers(0, 2, size=n)) % (2.0 * math.pi)
    a_fwd = np.sign(np.sin(alpha - x_fwd))
    b_fwd = -np.sign(np.sin(beta - y_fwd))
    # Continuous Fourier estimator of visibility V = 2 * E[a b cos(x - y)]:
    V_fwd = 2.0 * float(np.mean(a_fwd * b_fwd * np.cos(x_fwd - y_fwd)))
    S_fwd = 2.0 * math.sqrt(2.0) * V_fwd
    S1_exact = 128.0 * math.sqrt(2.0) / (9.0 * math.pi ** 2)
    assert abs(S_fwd - S1_exact) < 0.025
    print(f"  [PASS] 3-U(2) forward-only chain (alpha -> X, beta -> Y, survival=1.000): "
          f"S = {S_fwd:.4f} (exact {S1_exact:.4f}).")

    # Mode 2: External fixed CHSH settings + whole-history acceptance w_1 = sin^2(alpha - x) * sin^2(beta - y)
    a_axes = [0.0, math.pi / 2.0]
    b_axes = [math.pi / 4.0, -math.pi / 4.0]
    E_acc = np.zeros((2, 2))
    acc_rates = []
    for i, xa in enumerate(a_axes):
        for j, yb in enumerate(b_axes):
            w_acc = (np.sin(alpha - xa) ** 2) * (np.sin(beta - yb) ** 2)
            keep = rng.random(n) < w_acc
            acc_rates.append(float(np.mean(keep)))
            sa = np.sign(np.sin(alpha[keep] - xa))
            sb = -np.sign(np.sin(beta[keep] - yb))
            E_acc[i, j] = float(np.mean(sa * sb))
    S_acc = E_acc[0, 0] + E_acc[0, 1] + E_acc[1, 0] - E_acc[1, 1]
    mean_acc = float(np.mean(acc_rates))
    assert abs(S_acc - S1_exact) < 0.03 and abs(mean_acc - 0.25) < 0.005
    print(f"  [PASS] 3-U(2) external-setting whole-history acceptance: "
          f"S = {S_acc:.4f} (exact {S1_exact:.4f}), acceptance = {100*mean_acc:.2f}% (exact 25.00%).")

    # 2b. Undoubled Haar U(2) lab weight 1 - cos(alpha - x): breaks flat Z (Delta Z = 40%) and signals!
    N = 256
    ang = np.linspace(0.0, 2.0 * math.pi, N, endpoint=False)
    K = 1.0 - np.cos(ang[:, None] - ang[None, :])
    Z_und = []
    mA_und = []
    for x, y in [(0.0, 0.0), (0.0, math.pi / 2), (0.0, math.pi)]:
        wa = 1.0 - np.cos(ang - x)
        wb = 1.0 - np.cos(ang - y)
        sa = np.sign(np.cos(ang - x))
        W = (wa[:, None] * K * wb[None, :]) / (N * N)
        Z_xy = float(np.sum(W))
        mA_xy = float(np.sum(sa[:, None] * W) / Z_xy)
        Z_und.append(Z_xy)
        mA_und.append(mA_xy)
        assert abs(Z_xy - (1.0 - 0.25 * math.cos(x - y))) < 1e-12
    dZ_und = 1.0 - min(Z_und) / max(Z_und)
    sig_shift = abs(mA_und[0] - mA_und[2])
    assert abs(dZ_und - 0.40) < 1e-12 and sig_shift > 0.15
    print(f"  [PASS] Undoubled Haar U(2) lab weight 1 - cos(alpha - x) FAILS: "
          f"Z(0,0)={Z_und[0]:.3f} vs Z(0,pi)={Z_und[2]:.3f} (Delta Z={100*dZ_und:.1f}%), "
          f"signalling |E[a|0,0] - E[a|0,pi]| = {sig_shift:.4f} != 0.")

    # 2c. Parallel vs. serial U(2) contacts:
    # Parallel m contacts -> sin^{2m} (S climbs: 2.038, 2.319, 2.453);
    # Serial k links (1 + cos 2 theta convolved k times -> 1 + 2^{-(k-1)} cos 2 theta) -> flattens S!
    print("  Parallel vs. serial U(2) contacts at each lab:")
    th = np.linspace(0.0, 2.0 * math.pi, 4096, endpoint=False)
    for k in [1, 2, 3, 4]:
        c_par, _ = exact_c_m_and_Z_m(k)
        S_par = 2.0 * math.sqrt(2.0) * (c_par ** 2)
        # Serial convolution of k copies of (1 + cos(2 theta)) gives 1 + (1/2)^{k-1} cos(2 theta)
        w_ser = 1.0 + (0.5 ** (k - 1)) * np.cos(2.0 * th)
        c_ser = float(np.sum(np.abs(np.cos(th)) * w_ser) / np.sum(w_ser))
        S_ser = 2.0 * math.sqrt(2.0) * (c_ser ** 2)
        if k >= 2:
            assert S_ser < 2.0 < S_par
        print(f"    k={k}: parallel S = {S_par:.4f} (sharpens -> 2*rt2) | "
              f"serial S = {S_ser:.4f} (flattens -> 1.146)")
    print("  [PASS] Parallel contacts (or S^{2m+1} motion) sharpen S -> 2*sqrt(2); "
          "serial chains flatten S below 2 for k >= 2.")


def check_lc3_3d_spherical_chain(rng):
    print("\n=== 3. LC3: 3D Spherical Chain (S^2, Krishnapur Source 1 - a.b, Weight (a.x)^{2m}) ===")
    # Analytic table + 3D Monte Carlo check via rejection sampling on S^2 x S^2
    for m in [0, 1, 2, 3, 10, 100]:
        c3 = (2 * m + 1) / (2 * m + 2)
        S3 = 2.0 * math.sqrt(2.0) * (c3 ** 2)
        Z3 = 1.0 / (2 * m + 1)
        # Exact I(X; a) on S^2: E_{u^{2m}} [log2((2m+1) u^{2m})] = log2(2m+1) - 2m/((2m+1) ln 2)
        I3 = 0.0 if m == 0 else math.log2(2 * m + 1) - (2.0 * m) / ((2 * m + 1) * math.log(2.0))
        if m == 1:
            assert S3 < 2.0
        elif m == 2:
            assert S3 < 2.0
        elif m == 3:
            assert S3 > 2.0
        print(f"    m={m:3d}: c_m^(3D)={c3:.5f}, S_m^(3D)={S3:.4f}, "
              f"I(X;a)={I3:.4f} bits, accept Z_3^2={100*Z3*Z3:6.2f}%")

    # Direct 3D MC check at m=1 (below 2) and m=3 (above 2) using Krishnapur source 1 - a.b
    n = 300_000
    a_vec = rng.normal(size=(n, 3))
    a_vec /= np.linalg.norm(a_vec, axis=1, keepdims=True)
    b_vec = rng.normal(size=(n, 3))
    b_vec /= np.linalg.norm(b_vec, axis=1, keepdims=True)
    # Accept (a, b) with probability (1 - a.b)/2 -> exact Krishnapur 3D singlet distribution!
    keep_s = rng.random(n) < 0.5 * (1.0 - np.sum(a_vec * b_vec, axis=1))
    a_s = a_vec[keep_s]
    b_s = b_vec[keep_s]
    x_axes = [np.array([1.0, 0.0, 0.0]), np.array([0.0, 1.0, 0.0])]
    y_axes = [np.array([1.0, 1.0, 0.0]) / math.sqrt(2.0), np.array([1.0, -1.0, 0.0]) / math.sqrt(2.0)]
    for m in [1, 3]:
        E3 = np.zeros((2, 2))
        for i, xv in enumerate(x_axes):
            ua = a_s @ xv
            wa = ua ** (2 * m)
            sa = np.sign(ua)
            for j, yv in enumerate(y_axes):
                ub = b_s @ yv
                wb = ub ** (2 * m)
                sb = -np.sign(ub)
                w = wa * wb
                E3[i, j] = float(np.sum(w * sa * sb) / np.sum(w))
        S3_mc = E3[0, 0] + E3[0, 1] + E3[1, 0] - E3[1, 1]
        S3_th = 2.0 * math.sqrt(2.0) * (((2 * m + 1) / (2 * m + 2)) ** 2)
        assert abs(S3_mc - S3_th) < 0.03
        print(f"  [PASS] 3D MC at m={m}: S_mc={S3_mc:.4f} (exact {S3_th:.4f}).")


def main():
    rng = np.random.default_rng(20261221)
    check_lc1_exact_table_and_properties()
    check_lc2_random_motion_origin(rng)
    check_lc3_3d_spherical_chain(rng)
    print("\nALL LOCAL CHAIN MODEL CHECKS PASSED.")


if __name__ == "__main__":
    main()
