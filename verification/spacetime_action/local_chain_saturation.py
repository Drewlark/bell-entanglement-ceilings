#!/usr/bin/env python3
"""
Verification script for macroscopic saturation, Quantum Reference Frame (QRF) comparison,
and the three-party genuinely three-way GHZ chain (companion to LocalChainSaturation.lean):

  CS1. Exact finite-m sandwich 1 - 1/(2m+1) < c_m^2 < 1 - 1/(2m+2) and large-m expansion
       S_m = 2 sqrt(2) * (1 - 1/(2m) + 3/(8m^2) - 5/(16m^3) + ...).
  CS2. Quantum Reference Frame (QRF) comparison (Bartlett-Rudolph-Spekkens 2007;
       Costa-Harrigan-Rudolph-Brukner 2009; Bagan-Baig-Munoz-Tapia 2001):
       - 2D U(1) product (SQL) M-qubit QRF vs. optimal entangled (Heisenberg) U(1) QRF
         vs. cos^{2m} chain at both small size (M = 2 vs. m = 1) and large size (O(1/m) vs. O(1/M^2)).
       - 3D SU(2) spin-j coherent projective QRF (Costa et al. 2009, crossing 2 at j = 3, j > 5/2)
         and coherent POVM vs. our 3D spherical chain ((2m+1)/(2m+2))^2 (crossing 2 at m = 3).
  CS3. Three-party GHZ chain with source 1 + cos(alpha + beta + gamma) and cos^{2m} device links:
       - Exact flat Z, zero 1- and 2-party marginals (full no-signalling), E = c_m^3 cos(x+y+z),
         M_3(m) = 4 c_m^3 -> 4 (beats 2 at m=1: 2.446), S_3(m) = 4 sqrt(2) c_m^3 -> 4 sqrt(2)
         (beats 4 at m=2: 4.199), shortfall 1 - c_m^3 ~ 3/(4m).
       - Forward-only S^3 x T^2 Brownian motion on collective sum Phi = alpha + beta + gamma
         and free relative angles (delta_1, delta_2): zero exclusion, survival = 1, converges
         exponentially at exact rate e^{-4 eps^2 t} to (1 + cos(alpha + beta + gamma))/(2 pi)^3
         and reproduces M_3(1) = 2.45, S_3(2) = 4.20 under whole-history acceptance Z_m^3.

Dependencies: numpy, scipy only.
"""

import math
import numpy as np
from scipy.special import gammaln


def exact_c_m_and_Z_m(m):
    """Exact Wallis c_m and Z_m via exact recurrence (zero log-gamma cancellation)."""
    c = 2.0 / math.pi
    Z = 1.0
    for k in range(m):
        # c_{k+1}/c_k = 1 / (1 - 1 / (4 (k+1)^2))
        d = 2 * k + 2
        c *= (d * d) / ((d - 1) * (d + 1))
        Z *= (d - 1) / d
    return c, Z


def check_cs1_large_m_asymptotics():
    print("=== 1. CS1: Exact Finite-m Sandwich & Large-m Saturation S_m = 2*rt2*(1 - 1/(2m) + 3/(8m^2) + ...) ===")
    print(f"  {'m':>6s} | {'c_m^2':>11s} | {'S_m':>9s} | {'m*(1-c_m^2)':>11s} | {'m^2*(c_m^2-(1-1/2m))':>20s}")
    for m in [1, 2, 3, 10, 30, 100, 1000, 10000]:
        c_m, _ = exact_c_m_and_Z_m(m)
        c2 = c_m ** 2
        S_m = 2.0 * math.sqrt(2.0) * c2
        lo = 1.0 - 1.0 / (2 * m + 1)
        hi = 1.0 - 1.0 / (2 * m + 2)
        assert lo < c2 < hi, f"Sandwich failed at m={m}: {lo}, {c2}, {hi}"
        lead = m * (1.0 - c2)
        sub = (m ** 2) * (c2 - (1.0 - 0.5 / m))
        print(f"  {m:6d} | {c2:11.8f} | {S_m:9.6f} | {lead:11.7f} | {sub:20.7f}")
    assert abs(lead - 0.5) < 1e-4
    assert abs(sub - 0.375) < 1e-3
    print("  [PASS] Exact sandwich 1 - 1/(2m+1) < c_m^2 < 1 - 1/(2m+2) verified; "
          "m*(1 - c_m^2) -> 0.5000, m^2*(c_m^2 - (1 - 1/(2m))) -> 3/8 = 0.3750.")


def qrf_u1_prod_vis(M):
    """Exact per-lab visibility eta = 2^{-M} sum_{k=0}^{M-1} sqrt(C(M,k) C(M,k+1)) for M-qubit product U(1) QRF."""
    ks = np.arange(M)
    log_p0 = gammaln(M + 1) - gammaln(ks + 1) - gammaln(M - ks + 1) - M * math.log(2.0)
    log_p1 = gammaln(M + 1) - gammaln(ks + 2) - gammaln(M - ks) - M * math.log(2.0)
    return float(np.sum(np.exp(0.5 * (log_p0 + log_p1))))


def check_cs2_qrf_comparison():
    print("\n=== 2. CS2: Comparison with Finite Quantum Reference Frames (2D U(1) & 3D SU(2)) ===")
    print("  --- 2a. 2D planar comparison (equal Fourier degree M = 2m) ---")
    print(f"  {'m (M=2m)':>10s} | {'cos^{2m} S':>10s} | {'U(1) prod S':>11s} | {'U(1) opt S':>10s} | "
          f"{'shortfall chain':>15s} | {'shortfall prod':>14s} | {'shortfall opt':>13s}")
    for m in [1, 2, 3, 5, 10, 50, 200]:
        M = 2 * m
        c_m, _ = exact_c_m_and_Z_m(m)
        S_chain = 2.0 * math.sqrt(2.0) * (c_m ** 2)
        eta_prod = qrf_u1_prod_vis(M)
        S_prod = 2.0 * math.sqrt(2.0) * (eta_prod ** 2)
        eta_opt = math.cos(math.pi / (M + 2))
        S_opt = 2.0 * math.sqrt(2.0) * (eta_opt ** 2)
        sf_ch = 1.0 - c_m ** 2
        sf_pr = 1.0 - eta_prod ** 2
        sf_op = 1.0 - eta_opt ** 2
        print(f"  {f'{m} ({M})':>10s} | {S_chain:10.4f} | {S_prod:11.4f} | {S_opt:10.4f} | "
              f"{sf_ch:15.6f} | {sf_pr:14.6f} | {sf_op:13.6f}")
        if m == 1:
            assert S_chain > 2.0 and S_prod < 2.0 and S_opt < 2.0
        if m == 200:
            # Chain and product U(1) QRF both scale as 1/(2m) = 0.0025; optimal QRF scales as pi^2/(2m+2)^2 ~ 6.1e-5!
            assert abs(m * sf_ch - 0.5) < 0.01
            assert abs(m * sf_pr - 0.5) < 0.02
            assert sf_op < 0.03 * sf_ch
    # Check exact M=3, M=4 U(1) QRF thresholds
    S_pr3 = 2.0 * math.sqrt(2.0) * (qrf_u1_prod_vis(3) ** 2)
    S_pr4 = 2.0 * math.sqrt(2.0) * (qrf_u1_prod_vis(4) ** 2)
    S_op3 = 2.0 * math.sqrt(2.0) * (math.cos(math.pi / 5) ** 2)
    S_op4 = 2.0 * math.sqrt(2.0) * (math.cos(math.pi / 6) ** 2)
    assert S_pr3 < 2.0 < S_pr4 and S_op3 < 2.0 < S_op4
    print(f"  [PASS] Small-size reversal: at M=2 (m=1), U(1) QRFs give S=1.414 < 2 (and M=3 gives "
          f"prod {S_pr3:.3f} / opt {S_op3:.3f} < 2; first violate at M=4: {S_pr4:.3f} / {S_op4:.3f}), "
          f"whereas cos^2 chain already hits S_1=2.038 > 2.")
    print("  [PASS] Large-size scaling: cos^{2m} chain and product U(1) QRF both have shortfall 1/(2m), "
          "while entangled optimal U(1) QRF is quadratically sharper: pi^2/(M+2)^2.")

    print("  --- 2b. 3D directional comparison (spin-j coherent QRF vs. 3D spherical chain) ---")
    print(f"  {'j (N=2j)':>10s} | {'3D proj (biased)':>16s} | {'3D proj (unbias)':>16s} | "
          f"{'3D cov POVM':>11s} | {'3D chain (m=j)':>14s}")
    for j2 in [1, 2, 4, 5, 6, 12, 20, 200]:
        j = j2 / 2.0
        S_proj_b = 2.0 * math.sqrt(2.0) * ((2 * j / (2 * j + 1)) ** 2) - 2.0 / ((2 * j + 1) ** 2)
        S_proj_u = 2.0 * math.sqrt(2.0) * ((2 * j / (2 * j + 1)) ** 2)
        S_cov = 2.0 * math.sqrt(2.0) * ((j / (j + 1)) ** 2)
        S_ch3 = 2.0 * math.sqrt(2.0) * (((2 * j + 1) / (2 * j + 2)) ** 2)
        if j2 == 5:  # j = 5/2
            assert S_proj_b < 2.0 and S_proj_u < 2.0
        if j2 == 6:  # j = 3
            assert S_proj_b > 2.0 and S_proj_u > 2.0 and S_ch3 > 2.0
        print(f"  {f'{j:g} ({j2})':>10s} | {S_proj_b:16.4f} | {S_proj_u:16.4f} | "
              f"{S_cov:11.4f} | {S_ch3:14.4f}")
    print("  [PASS] 3D Costa et al. (2009) threshold j > 5/2 (j >= 3, N >= 6 qubits) matches our "
          "3D spherical chain's threshold m = 3 and exact leading 1/j (1/m) shortfall!")


def check_cs3_three_party_ghz_chain(rng):
    print("\n=== 3. CS3: Three-Party GHZ Chain (1 + cos(alpha + beta + gamma)) & Collective Random Motion ===")
    print(f"  {'m':>4s} | {'c_m^3':>8s} | {'M_3 = 4 c_m^3':>13s} | {'S_3 = 4rt2 c_m^3':>16s} | "
          f"{'m*(1-c_m^3)':>11s} | {'accept Z_m^3':>12s}")
    for m in [0, 1, 2, 3, 10, 100, 1000]:
        c_m, Z_m = exact_c_m_and_Z_m(m)
        c3 = c_m ** 3
        M3 = 4.0 * c3
        S3 = 4.0 * math.sqrt(2.0) * c3
        acc3 = Z_m ** 3
        if m == 1:
            assert M3 > 2.0 and S3 < 4.0
        if m == 2:
            assert S3 > 4.0
        print(f"  {m:4d} | {c3:8.5f} | {M3:13.5f} | {S3:16.5f} | {m*(1.0-c3):11.5f} | {100.0*acc3:11.4f}%")
    assert abs(1000 * (1.0 - exact_c_m_and_Z_m(1000)[0] ** 3) - 0.75) < 1e-3

    # Direct 3D quadrature check of flat Z, zero 1- and 2-body marginals, and E = c_m^3 cos(x+y+z)
    N = 48
    ang = np.linspace(0.0, 2.0 * math.pi, N, endpoint=False)
    K3 = 1.0 + np.cos(ang[:, None, None] + ang[None, :, None] + ang[None, None, :])
    m_test = 2
    c_m, Z_m = exact_c_m_and_Z_m(m_test)
    Z_vals = []
    max_m1 = 0.0
    max_m2 = 0.0
    max_E_err = 0.0
    for x, y, z in [(0.0, 0.0, 0.0), (0.0, math.pi / 2, math.pi / 2),
                    (0.0, 0.0, math.pi / 4), (0.3, 1.1, 2.0)]:
        wa = np.cos(ang - x) ** (2 * m_test)
        wb = np.cos(ang - y) ** (2 * m_test)
        wc = np.cos(ang - z) ** (2 * m_test)
        sa = np.sign(np.cos(ang - x))
        sb = np.sign(np.cos(ang - y))
        sc = np.sign(np.cos(ang - z))
        W = (wa[:, None, None] * wb[None, :, None] * wc[None, None, :] * K3) / (N ** 3)
        Z_xyz = float(np.sum(W))
        Z_vals.append(Z_xyz)
        m1 = abs(float(np.sum(sa[:, None, None] * W) / Z_xyz))
        m2 = abs(float(np.sum((sa[:, None, None] * sb[None, :, None]) * W) / Z_xyz))
        E3 = float(np.sum((sa[:, None, None] * sb[None, :, None] * sc[None, None, :]) * W) / Z_xyz)
        max_m1 = max(max_m1, m1)
        max_m2 = max(max_m2, m2)
        max_E_err = max(max_E_err, abs(E3 - (c_m ** 3) * math.cos(x + y + z)))
    assert max(Z_vals) - min(Z_vals) < 1e-13
    assert abs(Z_vals[0] - Z_m ** 3) < 1e-12
    assert max_m1 < 1e-13 and max_m2 < 1e-13 and max_E_err < 2e-3
    print(f"  [PASS] 3D quadrature (m={m_test}): exact flat Z (spread <1e-13), "
          f"max |1-body|={max_m1:.1e}, max |2-body|={max_m2:.1e}, max |E_err|={max_E_err:.4f}.")

    # Forward-only S^3 x T^2 Brownian motion generating (1 + cos(alpha + beta + gamma))/(2 pi)^3
    # Start ALL trajectories at Phi = alpha + beta + gamma = pi (zero density point!) and evolve
    # forward-only on SU(2) ~ S^3 for Phi + pi (zero exclusion, survival = 1.000!) + free T^2 diffusion.
    n = 60_000
    eps = 0.12
    steps = 100
    q = np.zeros((n, 4))
    q[:, 0] = 1.0  # psi = 0 -> omega = 2 psi = 0 -> Phi = omega + pi = pi (cos Phi = -1)
    for t in range(steps):
        g = rng.normal(size=(n, 3))
        gn = np.linalg.norm(g, axis=1, keepdims=True)
        ang_k = eps * gn[:, 0]
        ca = np.cos(ang_k)
        sa = np.sin(ang_k)
        u = g / np.maximum(gn, 1e-15)
        p0, p1, p2, p3 = ca, sa * u[:, 0], sa * u[:, 1], sa * u[:, 2]
        q0 = q[:, 0] * p0 - q[:, 1] * p1 - q[:, 2] * p2 - q[:, 3] * p3
        q1 = q[:, 0] * p1 + q[:, 1] * p0 + q[:, 2] * p3 - q[:, 3] * p2
        q2 = q[:, 0] * p2 - q[:, 1] * p3 + q[:, 2] * p0 + q[:, 3] * p1
        q3 = q[:, 0] * p3 + q[:, 1] * p2 - q[:, 2] * p1 + q[:, 3] * p0
        q = np.stack([q0, q1, q2, q3], axis=1)
        q /= np.linalg.norm(q, axis=1, keepdims=True)
    # Extract Phi = (sign * 2 arccos(q0) + pi) mod 2pi -> density (1 + cos Phi)/(2 pi)
    psi = np.arccos(np.clip(q[:, 0], -1.0, 1.0))
    sgn = np.where(rng.random(n) < 0.5, 1.0, -1.0)
    Phi = (sgn * 2.0 * psi + math.pi) % (2.0 * math.pi)
    c_phi = float(np.mean(np.cos(Phi)))
    c_phi_th = 0.5 - 1.5 * math.exp(-4.0 * eps * eps * steps)
    assert abs(c_phi - c_phi_th) < 0.015
    # Free relative angles delta_1, delta_2 uniform on [0, 2pi); invert (Phi, delta_1, delta_2) -> (alpha, beta, gamma)
    # Using alpha + beta + gamma = Phi, alpha - gamma = d1, beta - gamma = d2 => 3 gamma = Phi - d1 - d2 (mod 2pi)
    d1 = rng.uniform(0.0, 2.0 * math.pi, size=n)
    d2 = rng.uniform(0.0, 2.0 * math.pi, size=n)
    branch = rng.integers(0, 3, size=n)
    gamma = ((Phi - d1 - d2 + 2.0 * math.pi * branch) / 3.0) % (2.0 * math.pi)
    alpha = (gamma + d1) % (2.0 * math.pi)
    beta = (gamma + d2) % (2.0 * math.pi)
    # Verify Mermin at m=1 and Svetlichny at m=2 by whole-history weighting
    mermin_triples = [(0.0, 0.0, 0.0, 1.0), (0.0, math.pi / 2, math.pi / 2, -1.0),
                      (math.pi / 2, 0.0, math.pi / 2, -1.0), (math.pi / 2, math.pi / 2, 0.0, -1.0)]
    M3_mc = 0.0
    for x, y, z, coef in mermin_triples:
        w = (np.cos(alpha - x) ** 2) * (np.cos(beta - y) ** 2) * (np.cos(gamma - z) ** 2)
        prod_s = np.sign(np.cos(alpha - x)) * np.sign(np.cos(beta - y)) * np.sign(np.cos(gamma - z))
        M3_mc += coef * float(np.sum(w * prod_s) / np.sum(w))
    M3_th = 4.0 * (exact_c_m_and_Z_m(1)[0] ** 3)
    assert abs(M3_mc - M3_th) < 0.06
    svet_triples = [
        (0.0, 0.0, math.pi / 4, 1.0), (0.0, math.pi / 2, math.pi / 4, -1.0),
        (math.pi / 2, 0.0, math.pi / 4, -1.0), (math.pi / 2, math.pi / 2, math.pi / 4, -1.0),
        (0.0, 0.0, -math.pi / 4, 1.0), (0.0, math.pi / 2, -math.pi / 4, 1.0),
        (math.pi / 2, 0.0, -math.pi / 4, 1.0), (math.pi / 2, math.pi / 2, -math.pi / 4, -1.0),
    ]
    S3_mc = 0.0
    for x, y, z, coef in svet_triples:
        w = (np.cos(alpha - x) ** 4) * (np.cos(beta - y) ** 4) * (np.cos(gamma - z) ** 4)
        prod_s = np.sign(np.cos(alpha - x)) * np.sign(np.cos(beta - y)) * np.sign(np.cos(gamma - z))
        S3_mc += coef * float(np.sum(w * prod_s) / np.sum(w))
    S3_th = 4.0 * math.sqrt(2.0) * (exact_c_m_and_Z_m(2)[0] ** 3)
    assert abs(S3_mc - S3_th) < 0.10
    print(f"  [PASS] Forward-only S^3 x T^2 Brownian motion on collective Phi = alpha+beta+gamma "
          f"(zero exclusion, survival=1): E[cos Phi]={c_phi:.4f} (exact {c_phi_th:.4f}), "
          f"M_3(m=1)={M3_mc:.4f} (exact {M3_th:.4f} > 2), S_3(m=2)={S3_mc:.4f} (exact {S3_th:.4f} > 4).")


def main():
    rng = np.random.default_rng(20261221)
    check_cs1_large_m_asymptotics()
    check_cs2_qrf_comparison()
    check_cs3_three_party_ghz_chain(rng)
    print("\nALL SATURATION, QRF COMPARISON, AND 3-PARTY GHZ CHAIN CHECKS PASSED.")


if __name__ == "__main__":
    main()
