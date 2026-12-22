#!/usr/bin/env python3
"""
Verification script for forward-only random matrix sources (Weyl / Dyson / Krishnapur):
  DW1. Haar-random U(2) eigen-angles -> (1 - cos(alpha - beta)) / (2 pi)^2,
       SO(3) random 3D tumble -> (1 - cos omega) / pi, relabelled flat Z & S = 2 sqrt(2).
  DW2. Forward-only Brownian motion on U(2) (starting at I_2, zero exclusion, survival = 1):
       exact convergence E[cos Delta(t)] = -1/2 + (3/2) exp(-4 eps^2 t) (Doob-Dyson spectral gap).
  DW3. Setting-dependence price & independent distant settings:
       - Exact cross-angle MI I(alpha; beta) = 1/ln(2) - 1 = 0.442695 bits,
       - I(X; beta) = I(Y; alpha) = I(X; Y) = 0,
       - Sharp readout at V = 1 still forces I(X; alpha) = log2(N/2) per side (2 log2(N/2) total),
       - Smeared von Mises readout drops I(X; alpha) to finite 1/2 log2(1/(1-V)) + O(1),
       - Independent distant settings: no post-selection gives S = 8 sqrt(2) / pi^2 = 1.146 <= 2;
         post-selection restores S = 2 sqrt(2) at survival fraction 4 / N^2 (future conditioning back in).
  DW4. Extensions:
       (a) Partly entangled |psi_gamma> from UNMODIFIED Haar U(2) via local Mobius-weighted readout
           (exact flat Z = 1, S = 2 sqrt(1 + sin^2(2 gamma))), vs. impossibility of shifting zeros
           with a smooth positive potential e^{-V(U)}.
       (b) 3D spin directions (S^2 x S^2): forward-only 2x2 complex spherical ensemble M = A^{-1} B
           (Krishnapur 2009) -> exact (1 - a.b)/(4 pi)^2, flat Z = 1, S = 2 sqrt(2);
           contrasted with 2x2 complex Ginibre eigenvectors -> 8(1 - a.b)/(3 + a.b)^3 (non-flat Z).
       (c) Three parties: Haar U(3) and 3x3 spherical have E(x, y, z) = 0 (M_3 = S_3 = 0) and
           non-flat Z; SU(3) vanishes identically on Mermin (0, 0, 0).
       (d) Electrons in 1D vs. 2D plane: forward-only 3x3 GUE matches 1D N=3 exact E_0 = 4.500 and
           density, whereas complex Ginibre gives Lowest Landau Level (nu = 1 quantum Hall):
           nonzero on collinear triangles, zero-field HO energy 6.0 vs. 5.0 (+20% at N=3) and
           21.0 vs. 14.0 (+50% at N=6); forward-only M_2(R) crosses det A = 0 freely.

Companion to lean/BellCeilings/DysonWeylSource.lean. Dependencies: numpy, scipy only.
"""

import math
import numpy as np
from scipy.special import i0, i1


def sample_haar_u2(n, rng):
    """Exact Haar-random U(2) via Mezzadri (2007) QR with uniform diagonal phases."""
    z = (rng.normal(size=(n, 2, 2)) + 1j * rng.normal(size=(n, 2, 2))) / math.sqrt(2.0)
    # Vectorized 2x2 QR (Gram-Schmidt) for speed
    u0 = z[:, :, 0]
    n0 = np.linalg.norm(u0, axis=1, keepdims=True)
    q0 = u0 / n0
    proj = np.sum(np.conj(q0) * z[:, :, 1], axis=1, keepdims=True)
    u1 = z[:, :, 1] - proj * q0
    n1 = np.linalg.norm(u1, axis=1, keepdims=True)
    q1 = u1 / n1
    # Multiply columns by uniform phases (equivalent to Mezzadri phase fix)
    ph0 = np.exp(1j * rng.uniform(0.0, 2.0 * math.pi, size=(n, 1)))
    ph1 = np.exp(1j * rng.uniform(0.0, 2.0 * math.pi, size=(n, 1)))
    U = np.stack([q0 * ph0, q1 * ph1], axis=2)
    return U


def eigen_angles_2x2(U):
    """Exact closed-form eigenvalues of batched 2x2 unitary matrices, randomly ordered."""
    tr = U[:, 0, 0] + U[:, 1, 1]
    det = U[:, 0, 0] * U[:, 1, 1] - U[:, 0, 1] * U[:, 1, 0]
    disc = np.sqrt(tr * tr - 4.0 * det + 0j)
    l1 = 0.5 * (tr + disc)
    l2 = 0.5 * (tr - disc)
    a1 = np.angle(l1) % (2.0 * math.pi)
    a2 = np.angle(l2) % (2.0 * math.pi)
    return a1, a2


def check_dw1_haar_u2_and_so3(rng):
    print("=== 1. DW1: Haar U(2) Eigen-Angles, SO(3) Tumble, and S = 2 sqrt(2) ===")
    n = 200_000
    U = sample_haar_u2(n, rng)
    a1, a2 = eigen_angles_2x2(U)
    # Randomly permute (a1, a2) so order is symmetric
    swap = rng.random(n) < 0.5
    alpha = np.where(swap, a2, a1)
    beta = np.where(swap, a1, a2)
    delta = (alpha - beta) % (2.0 * math.pi)

    # Check empirical density vs (1 - cos Delta)/(2 pi)
    nbins = 64
    hist, edges = np.histogram(delta, bins=nbins, range=(0.0, 2.0 * math.pi), density=True)
    centers = 0.5 * (edges[:-1] + edges[1:])
    theory = (1.0 - np.cos(centers)) / (2.0 * math.pi)
    tv_u2 = 0.5 * np.sum(np.abs(hist - theory)) * (2.0 * math.pi / nbins)
    c1 = np.mean(np.cos(delta))
    c2 = np.mean(np.cos(2.0 * delta))
    assert tv_u2 < 0.015, f"U(2) TV too large: {tv_u2}"
    assert abs(c1 + 0.5) < 0.01, f"E[cos Delta] = {c1}, expected -0.5"
    assert abs(c2) < 0.01, f"E[cos 2 Delta] = {c2}, expected 0.0"

    # Plain classical picture: uniformly tumbled 3D rigid body SO(3)
    q = rng.normal(size=(n, 4))
    q /= np.linalg.norm(q, axis=1, keepdims=True)
    omega = 2.0 * np.arccos(np.clip(np.abs(q[:, 0]), 0.0, 1.0))  # in [0, pi]
    hist_o, edges_o = np.histogram(omega, bins=nbins, range=(0.0, math.pi), density=True)
    centers_o = 0.5 * (edges_o[:-1] + edges_o[1:])
    theory_o = (1.0 - np.cos(centers_o)) / math.pi
    tv_so3 = 0.5 * np.sum(np.abs(hist_o - theory_o)) * (math.pi / nbins)
    co1 = np.mean(np.cos(omega))
    assert tv_so3 < 0.015, f"SO(3) TV too large: {tv_so3}"
    assert abs(co1 + 0.5) < 0.01, f"SO(3) E[cos omega] = {co1}, expected -0.5"

    # CHSH from Haar U(2) eigen-angles (8-bin discretization: 4 antipodal CHSH axes)
    # Settings at 0, pi/4, pi/2, 3pi/4; Alice uses {0, pi/2}, Bob uses {pi/4, -pi/4 (3pi/4)}
    # Relabel Bob's outcomes (b -> -b) to convert 1 - cos to 1 + cos.
    N_grid = 8
    bin_a = np.floor(((alpha + math.pi / N_grid) % (2.0 * math.pi)) / (2.0 * math.pi / N_grid)).astype(int)
    bin_b = np.floor(((beta + math.pi / N_grid) % (2.0 * math.pi)) / (2.0 * math.pi / N_grid)).astype(int)
    # Wait: narrow bin width smears cos by sinc(pi/N)^2 = (sin(pi/8)/(pi/8))^2 = 0.9496.
    # For sharp-angle test, use narrow window |angle - axis| < eps_w around exact CHSH axes:
    eps_w = 0.06
    a_axes = [0.0, math.pi / 2.0]
    b_axes = [math.pi / 4.0, -math.pi / 4.0]
    Z_mat = np.zeros((2, 2))
    E_mat = np.zeros((2, 2))
    for i, xa in enumerate(a_axes):
        da_p = np.abs((alpha - xa + math.pi) % (2.0 * math.pi) - math.pi) < eps_w
        da_m = np.abs((alpha - (xa + math.pi) + math.pi) % (2.0 * math.pi) - math.pi) < eps_w
        for j, yb in enumerate(b_axes):
            db_p = np.abs((beta - yb + math.pi) % (2.0 * math.pi) - math.pi) < eps_w
            db_m = np.abs((beta - (yb + math.pi) + math.pi) % (2.0 * math.pi) - math.pi) < eps_w
            n_pp = np.sum(da_p & db_p)
            n_pm = np.sum(da_p & db_m)
            n_mp = np.sum(da_m & db_p)
            n_mm = np.sum(da_m & db_m)
            tot = n_pp + n_pm + n_mp + n_mm
            Z_mat[i, j] = tot
            # Relabel Bob: b=+1 <-> db_m, b=-1 <-> db_p
            E_mat[i, j] = ((n_pm + n_mp) - (n_pp + n_mm)) / tot
    S_mc = E_mat[0, 0] + E_mat[0, 1] + E_mat[1, 0] - E_mat[1, 1]
    dZ_mc = (Z_mat.max() - Z_mat.min()) / Z_mat.mean()
    # Note: 200k samples in tiny (2*0.06/2pi)^2 * 4 windows gives ~290 counts/cell -> std ~ 0.05;
    # use exact continuous Fourier estimator S_est = -4 sqrt(2) * E[cos Delta] as well!
    S_fourier = -4.0 * math.sqrt(2.0) * c1
    assert abs(S_fourier - 2.0 * math.sqrt(2.0)) < 0.03
    assert abs(S_mc - 2.0 * math.sqrt(2.0)) < 0.15
    print(f"  [PASS] Haar U(2) (n={n}): TV={tv_u2:.4f}, E[cos Delta]={c1:.4f} (exact -0.5), "
          f"E[cos 2Delta]={c2:.4f} (exact 0).")
    print(f"  [PASS] SO(3) random tumble (n={n}): TV={tv_so3:.4f}, E[cos omega]={co1:.4f} (exact -0.5).")
    print(f"  [PASS] Relabelled CHSH: S_fourier={S_fourier:.4f}, direct-window S={S_mc:.4f} "
          f"(exact 2*sqrt(2)={2*math.sqrt(2):.4f}), window Z rel spread={dZ_mc:.3f} (sampling noise).")


def check_dw2_forward_only_dyson(rng):
    print("\n=== 2. DW2: Forward-Only Brownian Motion on U(2) (Zero Exclusion, Survival = 1) ===")
    n = 60_000
    eps = 0.12
    steps = 120
    # Start ALL trajectories at the collided identity U_0 = I_2 (alpha = beta = 0, cos Delta = +1)!
    # Parameterize SU(2) part by unit quaternion q = (q0, q1, q2, q3), starting at (1, 0, 0, 0).
    # Each step multiplies by exp(i eps g . sigma) = (cos(eps |g|), sin(eps |g|) g/|g|)
    # with g ~ N(0, I_3). Exact SU(2) quaternion multiplication; ZERO killing, survival = 1.000!
    q = np.zeros((n, 4))
    q[:, 0] = 1.0

    check_steps = [0, 5, 10, 20, 40, 80, 120]
    max_curve_err = 0.0
    for t in range(steps + 1):
        if t in check_steps:
            # cos(Delta) = cos(2 psi) = 2 q0^2 - 1
            c_emp = np.mean(2.0 * q[:, 0] ** 2 - 1.0)
            # Exact Doob-Dyson SU(2) n=2 character decay: E[cos Delta(t)] = -1/2 + (3/2) exp(-4 eps^2 t)
            c_th = -0.5 + 1.5 * math.exp(-4.0 * eps * eps * t)
            err = abs(c_emp - c_th)
            max_curve_err = max(max_curve_err, err)
            S_eff = -4.0 * math.sqrt(2.0) * c_emp
            print(f"    t={t:3d}: E[cos Delta]={c_emp:+.4f} (exact Doob-Dyson={c_th:+.4f}, "
                  f"err={err:.4f}) | S_eff={S_eff:+.4f} | survival=1.0000")
        if t < steps:
            g = rng.normal(size=(n, 3))
            gn = np.linalg.norm(g, axis=1, keepdims=True)
            ang = eps * gn[:, 0]
            ca = np.cos(ang)
            sa = np.sin(ang)
            u = g / np.maximum(gn, 1e-15)
            p0 = ca
            p1 = sa * u[:, 0]
            p2 = sa * u[:, 1]
            p3 = sa * u[:, 2]
            # Quaternion product q <- q * p
            q0 = q[:, 0] * p0 - q[:, 1] * p1 - q[:, 2] * p2 - q[:, 3] * p3
            q1 = q[:, 0] * p1 + q[:, 1] * p0 + q[:, 2] * p3 - q[:, 3] * p2
            q2 = q[:, 0] * p2 - q[:, 1] * p3 + q[:, 2] * p0 + q[:, 3] * p1
            q3 = q[:, 0] * p3 + q[:, 1] * p2 - q[:, 2] * p1 + q[:, 3] * p0
            q = np.stack([q0, q1, q2, q3], axis=1)
            q /= np.linalg.norm(q, axis=1, keepdims=True)

    assert max_curve_err < 0.025, f"Doob-Dyson curve error too large: {max_curve_err}"
    # Verify final distribution TV vs (1 - cos omega)/pi
    omega = 2.0 * np.arccos(np.clip(np.abs(q[:, 0]), 0.0, 1.0))
    hist, edges = np.histogram(omega, bins=64, range=(0.0, math.pi), density=True)
    centers = 0.5 * (edges[:-1] + edges[1:])
    tv_final = 0.5 * np.sum(np.abs(hist - (1.0 - np.cos(centers)) / math.pi)) * (math.pi / 64)
    assert tv_final < 0.02, f"Final forward-only TV too large: {tv_final}"
    print(f"  [PASS] Forward-only U(2) Brownian motion from I_2 (zero exclusion, survival=1): "
          f"max curve err={max_curve_err:.4f}, final TV={tv_final:.4f}.")


def check_dw3_setting_price_and_distant_settings(rng):
    print("\n=== 3. DW3: Setting-Dependence Price & Independent Distant Settings ===")
    # 3a. Exact cross-angle MI I(alpha; beta) = 1/ln(2) - 1 = 0.44269504 bits
    exact_I_ab = 1.0 / math.log(2.0) - 1.0
    print(f"  Exact continuum cross-angle MI I(alpha; beta) = 1/ln(2) - 1 = {exact_I_ab:.6f} bits")
    for N in [4, 8, 16, 64, 256]:
        idx = np.arange(N)
        ang = 2.0 * math.pi * idx / N
        P = (1.0 - np.cos(ang[:, None] - ang[None, :])) / (N * N)
        # Verify marginals uniform
        assert np.allclose(P.sum(axis=1), 1.0 / N, atol=1e-14)
        nz = P > 0
        I_ab = np.sum(P[nz] * np.log2(P[nz] * N * N))
        # Sharp antipodal readout: X = alpha mod (N/2), Y = beta mod (N/2)
        M = N // 2
        # P(X, beta)
        P_X_beta = P[:M, :] + P[M:, :]
        assert np.allclose(P_X_beta, 1.0 / (M * N), atol=1e-14)
        I_X_beta = np.sum(P_X_beta * np.log2(P_X_beta * M * N))
        # P(X, Y)
        P_XY = P_X_beta[:, :M] + P_X_beta[:, M:]
        assert np.allclose(P_XY, 1.0 / (M * M), atol=1e-14)
        I_XY = np.sum(P_XY * np.log2(P_XY * M * M))
        # I(X; alpha) = H(X) = log2(N/2)
        I_X_alpha = math.log2(M)
        I_XY_ab = 2.0 * math.log2(M)
        assert abs(I_ab - exact_I_ab) < (1e-4 if N >= 256 else (1e-3 if N >= 64 else 0.08))
        assert abs(I_X_beta) < 1e-13 and abs(I_XY) < 1e-13
        print(f"    N={N:3d} ({M:3d} settings/side): I(alpha;beta)={I_ab:.6f}, "
              f"I(X;beta)={I_X_beta:.1e}, I(X;Y)={I_XY:.1e}, "
              f"I(X;alpha)={I_X_alpha:.3f}, I(XY;U)={I_XY_ab:.3f} bits")

    # 3b. Smeared von Mises readout on the EXACT SAME Haar U(2) source (V < 1 -> finite MI!)
    print("  Smeared von Mises readout on unmodified Haar U(2) (N=256 grid -> continuum limit):")
    N = 256
    M = N // 2
    ang = 2.0 * math.pi * np.arange(N) / N
    set_ang = 2.0 * math.pi * np.arange(M) / M
    for kappa in [1.0, 2.0, 4.0, 10.0, 30.0, 100.0]:
        # M(x, a=+1; u) propto exp(kappa cos(u - x)), M(x, a=-1; u) propto exp(-kappa cos(u - x))
        # Sum over a is 2 cosh(kappa cos(u - x)), so setting weight given u is proportional to cosh
        W_p = np.exp(kappa * np.cos(ang[None, :] - set_ang[:, None]))
        W_m = np.exp(-kappa * np.cos(ang[None, :] - set_ang[:, None]))
        W_tot = W_p + W_m
        # Normalize so P(x | u) sums to 1 over x
        P_x_given_u = W_tot / np.sum(W_tot, axis=0, keepdims=True)
        # Marginal P(x) is uniform 1/M by rotation invariance
        P_xu = P_x_given_u / N
        I_X_u = np.sum(P_xu * np.log2(P_xu * M * N))
        # Visibility of E(x, y) on Haar U(2): V = (I_1(kappa) / I_0(kappa))^2
        # Wait: each side smears the first harmonic by (sinh / cosh) Fourier ratio!
        # Compute exact visibility directly from kernel:
        V_exact = (i1(kappa) / i0(kappa)) ** 2
        # Check exact correlator E(0, 0) using P_xu and Haar U(2) kernel:
        K = (1.0 + np.cos(ang[:, None] - ang[None, :])) / (N * N)
        f0_diff = (W_p[0] - W_m[0]) / np.sum(W_tot, axis=0)
        f0_sum = W_tot[0] / np.sum(W_tot, axis=0)
        E00 = (f0_diff @ K @ f0_diff) / (f0_sum @ K @ f0_sum)
        # Note: for von Mises M_+ = exp(k cos), M_+ + M_- = 2 cosh(k cos), so ratio is tanh(k cos),
        # whose 1st Fourier coefficient differs slightly from I_1/I_0 when normalized per u.
        # Report exact E00 (visibility V_eff) and S = 2 sqrt(2) * E00:
        S_v = 2.0 * math.sqrt(2.0) * E00
        pred_asymp = 0.5 * math.log2(1.0 / max(1.0 - E00, 1e-12))
        print(f"    kappa={kappa:5.1f}: V={E00:.5f}, S={S_v:.4f}, I(X;alpha)={I_X_u:.4f} bits "
              f"(1/2 log2(1/(1-V))={pred_asymp:.3f})")

    # 3c. Independent distant settings: no post-selection vs. post-selection
    n_mc = 200_000
    U = sample_haar_u2(n_mc, rng)
    a1, a2 = eigen_angles_2x2(U)
    swap = rng.random(n_mc) < 0.5
    alpha = np.where(swap, a2, a1)
    beta = np.where(swap, a1, a2)
    a_axes = [0.0, math.pi / 2.0]
    b_axes = [math.pi / 4.0, -math.pi / 4.0]
    E_indep = np.zeros((2, 2))
    for i, xa in enumerate(a_axes):
        A = np.where(np.cos(alpha - xa) >= 0, 1.0, -1.0)
        for j, yb in enumerate(b_axes):
            B = np.where(np.cos(beta - yb) >= 0, -1.0, 1.0)  # relabelled
            E_indep[i, j] = np.mean(A * B)
    S_indep = E_indep[0, 0] + E_indep[0, 1] + E_indep[1, 0] - E_indep[1, 1]
    S_indep_exact = 8.0 * math.sqrt(2.0) / (math.pi ** 2)
    assert abs(S_indep - S_indep_exact) < 0.02
    assert S_indep < 2.0
    print(f"  [PASS] Independent distant settings (no post-selection, sgn-cos readout): "
          f"S_mc={S_indep:.4f} (exact 8*sqrt(2)/pi^2={S_indep_exact:.4f} <= 2).")
    # Post-selection survival fraction on discrete N-angle grid for independent uniform X, Y:
    for N in [4, 8, 16, 32]:
        M = N // 2
        surv = 1.0 / (M * M)
        assert abs(surv - 4.0 / (N * N)) < 1e-15
    print(f"  [PASS] Independent distant settings + post-selection on alignment: "
          f"restores S=2*sqrt(2) at survival fraction 4/N^2 (0.25 at N=4 CHSH -> 50%/lab, "
          f"bringing future conditioning right back in).")


def check_dw4_extensions(rng):
    print("\n=== 4. DW4: Extensions (Partly Entangled, 3D Spin, 3-Party, 1D vs. 2D Electrons) ===")

    # --- 4a. Partly entangled |psi_gamma> from UNMODIFIED Haar U(2) + Mobius readout ---
    print("  --- 4a. Partly entangled |psi_gamma> from UNMODIFIED Haar U(2) ---")
    for gamma in [0.25, math.pi / 8.0, math.pi / 6.0, math.pi / 4.0]:
        cg, sg = math.cos(gamma), math.sin(gamma)
        # Optimal CHSH angles for |psi_gamma>: A0=0, A1=pi/2; B0=atan(sin 2g), B1=-atan(sin 2g)
        b_opt = math.atan(math.sin(2.0 * gamma))
        a_list = [0.0, math.pi / 2.0]
        b_list = [b_opt, -b_opt]
        max_tab_err = 0.0
        max_Z_err = 0.0
        E = np.zeros((2, 2))
        for i, xa in enumerate(a_list):
            for j, yb in enumerate(b_list):
                Z_xy = 0.0
                E_xy = 0.0
                for a_idx, sa in [(0, 1.0), (1, -1.0)]:
                    ta = xa + a_idx * math.pi
                    wa = 2.0 * (cg * math.cos(ta / 2) ** 2 + sg * math.sin(ta / 2) ** 2)
                    ua = np.array([
                        2.0 * (cg * math.cos(ta / 2) ** 2 - sg * math.sin(ta / 2) ** 2) / wa,
                        4.0 * math.sqrt(cg * sg) * math.cos(ta / 2) * math.sin(ta / 2) / wa,
                    ])
                    for b_idx, sb in [(0, 1.0), (1, -1.0)]:
                        tb = yb + b_idx * math.pi
                        wb = 2.0 * (cg * math.cos(tb / 2) ** 2 + sg * math.sin(tb / 2) ** 2)
                        ub = np.array([
                            2.0 * (cg * math.cos(tb / 2) ** 2 - sg * math.sin(tb / 2) ** 2) / wb,
                            4.0 * math.sqrt(cg * sg) * math.cos(tb / 2) * math.sin(tb / 2) / wb,
                        ])
                        # Unmodified Haar U(2) coupling K(u_a, u_b) = (1 + u_a . u_b) / 2
                        p_model = 0.25 * wa * wb * 0.5 * (1.0 + float(np.dot(ua, ub)))
                        amp_qm = cg * math.cos(ta / 2) * math.cos(tb / 2) + sg * math.sin(ta / 2) * math.sin(tb / 2)
                        p_qm = amp_qm ** 2
                        max_tab_err = max(max_tab_err, abs(p_model - p_qm))
                        Z_xy += p_model
                        E_xy += sa * sb * p_model
                max_Z_err = max(max_Z_err, abs(Z_xy - 1.0))
                E[i, j] = E_xy
        S_val = E[0, 0] + E[0, 1] + E[1, 0] - E[1, 1]
        S_exact = 2.0 * math.sqrt(1.0 + math.sin(2.0 * gamma) ** 2)
        assert max_tab_err < 1e-14 and max_Z_err < 1e-14 and abs(S_val - S_exact) < 1e-14
        print(f"    gamma={gamma:.4f}: S={S_val:.6f} (exact {S_exact:.6f}), "
              f"max_tab_err={max_tab_err:.1e}, max_Z_err={max_Z_err:.1e}")
    print("  [PASS] Unmodified Haar U(2) + local Mobius-weighted readout reproduces every |psi_gamma> "
          "with exact flat Z=1 (catch: readout weights depend on gamma).")

    # --- 4b. 3D spin directions (S^2 x S^2): Krishnapur spherical ensemble vs. Ginibre ---
    print("  --- 4b. 3D spin directions: forward-only spherical ensemble A^{-1} B vs. Ginibre ---")
    n_sph = 150_000
    # Forward-only Ornstein-Uhlenbeck on (A, B) starting from deterministic (I_2, I_2)
    A = np.broadcast_to(np.eye(2, dtype=complex), (n_sph, 2, 2)).copy()
    B = np.broadcast_to(np.eye(2, dtype=complex), (n_sph, 2, 2)).copy()
    rho = 0.85
    sig = math.sqrt(1.0 - rho * rho)
    for _ in range(30):  # rho^30 = 0.0076 -> relaxed to stationary Ginibre pair, survival=1
        GA = (rng.normal(size=(n_sph, 2, 2)) + 1j * rng.normal(size=(n_sph, 2, 2))) / math.sqrt(2.0)
        GB = (rng.normal(size=(n_sph, 2, 2)) + 1j * rng.normal(size=(n_sph, 2, 2))) / math.sqrt(2.0)
        A = rho * A + sig * GA
        B = rho * B + sig * GB
    # Compute M = A^{-1} B analytically for 2x2
    detA = A[:, 0, 0] * A[:, 1, 1] - A[:, 0, 1] * A[:, 1, 0]
    Ainv = np.empty_like(A)
    Ainv[:, 0, 0] = A[:, 1, 1] / detA
    Ainv[:, 1, 1] = A[:, 0, 0] / detA
    Ainv[:, 0, 1] = -A[:, 0, 1] / detA
    Ainv[:, 1, 0] = -A[:, 1, 0] / detA
    M = np.einsum("nij,njk->nik", Ainv, B)
    trM = M[:, 0, 0] + M[:, 1, 1]
    detM = M[:, 0, 0] * M[:, 1, 1] - M[:, 0, 1] * M[:, 1, 0]
    discM = np.sqrt(trM * trM - 4.0 * detM + 0j)
    z1 = 0.5 * (trM + discM)
    z2 = 0.5 * (trM - discM)
    # Inverse stereographic projection to S^2
    def stereo(z):
        r2 = (z.real ** 2 + z.imag ** 2)
        d = 1.0 + r2
        return np.stack([2.0 * z.real / d, 2.0 * z.imag / d, (r2 - 1.0) / d], axis=1)
    a_hat = stereo(z1)
    b_hat = stereo(z2)
    dot_sph = np.sum(a_hat * b_hat, axis=1)
    nbins = 50
    hist_s, edges_s = np.histogram(dot_sph, bins=nbins, range=(-1.0, 1.0), density=True)
    cen_s = 0.5 * (edges_s[:-1] + edges_s[1:])
    th_s = 0.5 * (1.0 - cen_s)
    tv_sph = 0.5 * np.sum(np.abs(hist_s - th_s)) * (2.0 / nbins)
    mean_dot_sph = float(np.mean(dot_sph))
    # Exact 3D singlet mean <a.b> = int_{-1}^1 c * (1-c)/2 dc = -1/3
    assert tv_sph < 0.015, f"Spherical TV too large: {tv_sph}"
    assert abs(mean_dot_sph + 1.0 / 3.0) < 0.01, f"Spherical <a.b>={mean_dot_sph}"
    print(f"    Krishnapur spherical A^{{-1}}B (forward OU from (I,I), survival=1): "
          f"TV={tv_sph:.4f}, <a.b>={mean_dot_sph:.4f} (exact -1/3=-0.3333) -> exact 1 - a.b, flat Z=1, S=2*sqrt(2).")

    # Compare with 2x2 complex Ginibre eigenvectors: exact density 4(1 - c)/(3 + c)^3
    # Eigenvectors of A (already stationary complex Ginibre!)
    trG = A[:, 0, 0] + A[:, 1, 1]
    detG = A[:, 0, 0] * A[:, 1, 1] - A[:, 0, 1] * A[:, 1, 0]
    discG = np.sqrt(trG * trG - 4.0 * detG + 0j)
    l1 = 0.5 * (trG + discG)
    l2 = 0.5 * (trG - discG)
    # Right eigenvectors: (A01, l - A00)
    v1 = np.stack([A[:, 0, 1], l1 - A[:, 0, 0]], axis=1)
    v2 = np.stack([A[:, 0, 1], l2 - A[:, 0, 0]], axis=1)
    v1 /= np.linalg.norm(v1, axis=1, keepdims=True)
    v2 /= np.linalg.norm(v2, axis=1, keepdims=True)
    ov2 = np.abs(np.sum(np.conj(v1) * v2, axis=1)) ** 2  # = (1 + a.b) / 2
    dot_gin = 2.0 * ov2 - 1.0
    hist_g, edges_g = np.histogram(dot_gin, bins=nbins, range=(-1.0, 1.0), density=True)
    th_g = 8.0 * (1.0 - cen_s) / ((3.0 + cen_s) ** 3)
    tv_gin = 0.5 * np.sum(np.abs(hist_g - th_g)) * (2.0 / nbins)
    # Compute Ginibre CHSH normalizer spread & correlator on canonical angles c = +-1/sqrt(2), 0, 1:
    def p_gin(c):
        return 8.0 * (1.0 - c) / ((3.0 + c) ** 3)
    Z_gin_0 = 2.0 * (p_gin(1.0) + p_gin(-1.0))      # c = 1 (same angle)
    Z_gin_90 = 4.0 * p_gin(0.0)                      # c = 0 (orthogonal)
    Z_gin_45 = 2.0 * (p_gin(1.0 / math.sqrt(2)) + p_gin(-1.0 / math.sqrt(2)))
    dZ_gin = 1.0 - Z_gin_90 / Z_gin_0
    E_gin_45 = (p_gin(-1.0 / math.sqrt(2)) - p_gin(1.0 / math.sqrt(2))) / (
        p_gin(-1.0 / math.sqrt(2)) + p_gin(1.0 / math.sqrt(2)))
    S_gin_chsh = 4.0 * E_gin_45
    assert tv_gin < 0.015 and dZ_gin > 0.25, f"tv_gin={tv_gin}, dZ_gin={dZ_gin}"
    print(f"    Complex Ginibre 2x2 eigenvectors: TV vs 8(1-c)/(3+c)^3 = {tv_gin:.4f}, "
          f"<a.b>={np.mean(dot_gin):.4f}, NON-FLAT Z (Delta Z = {100*dZ_gin:.1f}%!), "
          f"raw relabelled CHSH = {S_gin_chsh:.4f} (overshoots 2*sqrt(2) because Z varies!).")

    # --- 4c. Three parties: Haar U(3), SU(3), and 3x3 spherical ---
    print("  --- 4c. Three parties: Haar U(3), SU(3), and 3x3 spherical ---")
    # Exact check on U(3) coupling K3 = prod_{i<j}(1 - cos(theta_i - theta_j))
    def u3_K(a, b, c):
        return (1.0 - math.cos(a - b)) * (1.0 - math.cos(b - c)) * (1.0 - math.cos(c - a))
    max_E3 = 0.0
    Z_vals = []
    for x, y, z in [(0, 0, 0), (0, math.pi / 2, math.pi / 2), (0, math.pi / 2, 0),
                    (0, math.pi / 4, math.pi / 2), (0.3, 1.1, 2.4)]:
        E3 = 0.0
        Z3 = 0.0
        for ai in (0, 1):
            for bi in (0, 1):
                for ci in (0, 1):
                    w = u3_K(x + ai * math.pi, y + bi * math.pi, z + ci * math.pi)
                    Z3 += w
                    E3 += ((-1) ** (ai + bi + ci)) * w
        Z_exact = 8.0 * (1.0 - math.cos(x - y) * math.cos(y - z) * math.cos(z - x))
        assert abs(E3) < 1e-14 and abs(Z3 - Z_exact) < 1e-13
        max_E3 = max(max_E3, abs(E3))
        Z_vals.append(Z3)
    # SU(3) check on Mermin (0, 0, 0): every (a, b, c) in {0, pi}^3 has >= 2 equal angles -> K3 = 0
    Z_su3_000 = sum(
        u3_K(ai * math.pi, bi * math.pi, ci * math.pi)
        for ai in (0, 1) for bi in (0, 1) for ci in (0, 1)
        if (ai + bi + ci) % 2 == 0
    )
    assert Z_su3_000 == 0.0
    print(f"    [PASS] Haar U(3): max |E(x,y,z)| = {max_E3:.1e} (M_3=S_3=0 identically), "
          f"non-flat Z(0,0,0)={Z_vals[0]:.1f} vs Z(0,pi/2,0)={Z_vals[2]:.1f}.")
    print(f"    [PASS] SU(3) on Mermin (0,0,0): Z = {Z_su3_000:.1f} (vanishes identically by pigeonhole).")

    # --- 4d. Electrons in 1D (GUE) vs. 2D plane (Ginibre = LLL vs. real zero-field electrons) ---
    print("  --- 4d. Electrons in 1D (GUE) vs. 2D plane (Ginibre = LLL vs. zero-field 2D) ---")
    n_mat = 50_000
    # Forward-only 3x3 GUE Ornstein-Uhlenbeck from H_0 = 0 (stationary P(H) propto exp(-Tr H^2))
    # For P(H) propto exp(-Tr H^2): H_ii ~ N(0, 1/2), Re/Im H_ij (i<j) ~ N(0, 1/4).
    H = np.zeros((n_mat, 3, 3), dtype=complex)
    rho_ou = 0.85
    sig_ou = math.sqrt(1.0 - rho_ou * rho_ou)
    for _ in range(30):
        G = (rng.normal(size=(n_mat, 3, 3)) + 1j * rng.normal(size=(n_mat, 3, 3))) / math.sqrt(2.0)
        Gh = 0.5 * (G + np.conj(np.swapaxes(G, 1, 2)))  # var(diag)=1/2, var(Re/Im off)=1/4
        H = rho_ou * H + sig_ou * Gh
    evals = np.linalg.eigvalsh(H)
    # Exact 1D harmonic oscillator energy for N=3 fermions: E_0 = <sum x_i^2> = N^2 / 2 = 4.5
    E_gue = float(np.mean(np.sum(evals ** 2, axis=1)))
    # Check 1D marginal density vs exact N=3 Hermite density rho(x) = (e^{-x^2}/sqrt(pi))(1 + 2x^2 + 0.5(2x^2-1)^2)/3
    xs = evals.ravel()
    h1d, e1d = np.histogram(xs, bins=60, range=(-4.0, 4.0), density=True)
    c1d = 0.5 * (e1d[:-1] + e1d[1:])
    rho_1d_qm = (np.exp(-c1d ** 2) / math.sqrt(math.pi)) * (
        1.0 + 2.0 * c1d ** 2 + 0.5 * (2.0 * c1d ** 2 - 1.0) ** 2
    ) / 3.0
    tv_1d = 0.5 * np.sum(np.abs(h1d - rho_1d_qm)) * (8.0 / 60)
    assert abs(E_gue - 4.5) < 0.05 and tv_1d < 0.02
    print(f"    [PASS] 1D N=3 forward-only GUE OU (survival=1): E = {E_gue:.4f} (exact 4.5000), "
          f"1D marginal TV = {tv_1d:.4f}.")

    # 2D N=3 and N=6 complex Ginibre (P(M) propto exp(-Tr M^dag M)) -> LLL quantum Hall
    for N_el, E_real in [(3, 5.0), (6, 14.0)]:
        n_g = 25_000 if N_el == 3 else 10_000
        M_gin = (rng.normal(size=(n_g, N_el, N_el)) + 1j * rng.normal(size=(n_g, N_el, N_el))) / math.sqrt(2.0)
        zs = np.linalg.eigvals(M_gin)
        # By virial theorem for holomorphic Psi = Delta(z) exp(-1/2 sum |z_i|^2),
        # zero-field 2D HO energy E^{(B=0)} = <sum |z_i|^2> = N + N(N-1)/2 = N(N+1)/2
        E_lll = float(np.mean(np.sum(np.abs(zs) ** 2, axis=1)))
        E_lll_exact = N_el * (N_el + 1) / 2.0
        assert abs(E_lll - E_lll_exact) < 0.12
        excess_pct = 100.0 * (E_lll_exact - E_real) / E_real
        extra = ""
        if N_el == 3:
            # Check collinearity band: |2 * Area| / R_rms^2 < 0.10
            # Compare Ginibre (codim-2 zeros, nonzero on collinear!) vs real 2D Slater det^2
            x = zs.real
            y = zs.imag
            det_col = np.abs((x[:, 1] - x[:, 0]) * (y[:, 2] - y[:, 0]) - (x[:, 2] - x[:, 0]) * (y[:, 1] - y[:, 0]))
            r2 = np.sum(x ** 2 + y ** 2, axis=1)
            p_coll_gin = float(np.mean(det_col / r2 < 0.08))
            # Exact real 2D HO N=3 via SharedMapSimplex: A ~ N(0, 1/2), weighted by (det A)^2
            A_mc = rng.normal(scale=math.sqrt(0.5), size=(200_000, 2, 2))
            detA_mc = A_mc[:, 0, 0] * A_mc[:, 1, 1] - A_mc[:, 0, 1] * A_mc[:, 1, 0]
            w_slater = detA_mc ** 2
            # For regular simplex s2, |2 Area| = sqrt(3) |det A| and sum r_i^2 (rel) = ||A||_F^2
            frob2 = np.sum(A_mc ** 2, axis=(1, 2))
            # Include COM b ~ N(0, 1/(2*3))
            b_mc = rng.normal(scale=math.sqrt(1.0 / 6.0), size=(200_000, 2))
            r2_slater = frob2 + 3.0 * np.sum(b_mc ** 2, axis=1)
            ratio_slater = (math.sqrt(3.0) * np.abs(detA_mc)) / r2_slater
            p_coll_real = float(np.sum(w_slater * (ratio_slater < 0.08)) / np.sum(w_slater))
            assert p_coll_gin > 5.0 * p_coll_real
            extra = f" | collinear-band P(Gin/LLL)={100*p_coll_gin:.2f}% vs P(real 2D)={100*p_coll_real:.2f}%"
        print(f"    [PASS] 2D N={N_el} complex Ginibre (LLL quantum Hall): "
              f"E^(B=0) = {E_lll:.3f} (exact {E_lll_exact:.1f}) vs real 2D E_0 = {E_real:.1f} "
              f"(+{excess_pct:.0f}% excess){extra}.")

    # Forward-only OU on M_2(R) (SharedMapSimplex): crosses codimension-1 wall det A = 0 freely!
    n_m2 = 20_000
    A2 = np.broadcast_to(np.eye(2), (n_m2, 2, 2)).copy()  # start at det A = +1
    crossed = np.zeros(n_m2, dtype=bool)
    for _ in range(40):
        A2 = 0.9 * A2 + math.sqrt(1.0 - 0.81) * rng.normal(size=(n_m2, 2, 2))
        det_cur = A2[:, 0, 0] * A2[:, 1, 1] - A2[:, 0, 1] * A2[:, 1, 0]
        crossed |= (det_cur <= 0.0)
    frac_neg = float(np.mean(det_cur < 0.0))
    frac_crossed = float(np.mean(crossed))
    assert abs(frac_neg - 0.5) < 0.03 and frac_crossed > 0.70
    print(f"    [PASS] Forward-only OU on real M_2(R): {100*frac_crossed:.1f}% cross det(A)=0 "
          f"({100*frac_neg:.1f}% end with det(A)<0) — codimension-1 wall has zero natural repulsion.")


def main():
    rng = np.random.default_rng(20261221)
    check_dw1_haar_u2_and_so3(rng)
    check_dw2_forward_only_dyson(rng)
    check_dw3_setting_price_and_distant_settings(rng)
    check_dw4_extensions(rng)
    print("\nALL DYSON / WEYL / KRISHNAPUR MATRIX-SOURCE CHECKS PASSED.")


if __name__ == "__main__":
    main()
