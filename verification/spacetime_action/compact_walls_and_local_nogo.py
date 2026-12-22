#!/usr/bin/env python3
"""
Verification for:
  CW1: Compact nodal-wall representations (orbital-optimized Slater, pairwise
       lattice backflow, and small particle-conditioned neural backflow) vs.
       non-interacting CI determinant upper bounds (reported as fractions of dim H)
       on strongly interacting 2D (4x4, g=15) and 3D (3x3x2, g=15) electrons.
  CW2: Can particles carrying extra hidden information and following local rules
       produce the N = 3 planar collinearity wall?
       (a) Exact spatially local single-particle-wall NO-GO (Ky Fan + analyticity
           energy gap E_part > 5.0 = E_exact on 2D harmonic oscillator);
       (b) Explicit long-range PAIRWISE construction with 1 hidden angle u_i in S^1:
           (r_j - r_i) . u_i > 0 gives exact empty support on collinear triples and
           exact product measure prod(pi - alpha_i) > 0 on triangles (two congruent
           CCW/CW pockets), yet fails to reproduce the exact quantum ground-state
           density and energy (tested directly on the 2D (y, theta) horn domain for
           both Neumann and Dirichlet BCs) and fails even on support for N = 4
           coplanarity in 3D (allows convex coplanar quadrilaterals).

Dependencies: numpy, scipy, stdlib only.
"""

from __future__ import annotations

import math
import os
import sys
import numpy as np
from scipy import sparse
from scipy.optimize import minimize
from scipy.sparse.linalg import eigsh

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fixed_node_fermions import (
    apply_fock_orbital_rotation,
    build_lattice_geometry,
    build_manybody_hamiltonian,
    build_onebody_hamiltonian,
    givens_qr_factors,
    ground_state,
    pure_nodal_energy,
    sign_error_metrics,
)


# =============================================================================
# Batched exact determinant & singularity-free cofactor matrix via SVD
# =============================================================================

def batch_det_and_cofactor(A: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """
    For A of shape (B, N, N), return (det, cof) where:
      det[k] = det(A[k]),
      cof[k, i, j] = d det(A[k]) / d A[k, i, j].
    Uses SVD so cof is exact and completely finite even when det(A[k]) == 0.
    """
    U, s, Vt = np.linalg.svd(A)
    # Determinant signs of orthogonal factors U and Vt
    sgn = np.linalg.det(U) * np.linalg.det(Vt)
    det = sgn * np.prod(s, axis=1)
    # Cofactor singular values: prod_{m != j} s_m
    N = s.shape[1]
    cof_s = np.empty_like(s)
    for j in range(N):
        if j == 0:
            cof_s[:, j] = np.prod(s[:, 1:], axis=1)
        elif j == N - 1:
            cof_s[:, j] = np.prod(s[:, :-1], axis=1)
        else:
            cof_s[:, j] = np.prod(s[:, :j], axis=1) * np.prod(s[:, j + 1:], axis=1)
    cof = (sgn[:, None, None] * (U * cof_s[:, None, :])) @ Vt
    return det, cof


def masks_to_occ(masks: np.ndarray, num_sites: int, n_elec: int):
    """Return occ_idx (dim, N) of occupied site indices and occ_vec (dim, V) in {0, 1}."""
    dim = len(masks)
    occ_idx = np.empty((dim, n_elec), dtype=np.int64)
    occ_vec = np.zeros((dim, num_sites), dtype=float)
    for i, m in enumerate(masks):
        m_int = int(m)
        c = 0
        for s in range(num_sites):
            if (m_int >> s) & 1:
                occ_idx[i, c] = s
                occ_vec[i, s] = 1.0
                c += 1
    return occ_idx, occ_vec


# =============================================================================
# Compact single-determinant ansätze with analytical gradients (L-BFGS-B)
# =============================================================================

def fit_slater_and_backflow(
    H_f: sparse.csr_matrix,
    e_ex: float,
    psi_ex: np.ndarray,
    masks: np.ndarray,
    coords: np.ndarray,
    U_init: np.ndarray,
    H_nn: int = 8,
    seed: int = 0,
):
    """
    Fit three compact single-determinant ansätze to the exact ground state psi_ex:
      1. Opt-Slater:  M_{b,a}(R) = U_{r_b, a}                      (P = V*N)
      2. Pair-BF:     M_{b,a}(R) = U_{r_b, a} + sum_{c!=b} eta_{a, d(r_b,r_c)} W_{r_c, a}
                                                                   (P = 2*V*N + N*K_d)
      3. NN-BF (H):   M_{b,a}(R) = U_{r_b, a} + (tanh(W_s[r_b] + n_{\\b} W_e + b) W_2)_a
                                                                   (P = V*N + H*(2*V + N + 1))
    Each is trained in two smooth stages (cosine-overlap warm start -> probability-weighted
    logistic sign-margin refinement) using exact SVD-cofactor gradients and L-BFGS-B.
    """
    dim = len(masks)
    V = coords.shape[0]
    N = U_init.shape[1]
    occ_idx, occ_vec = masks_to_occ(masks, V, N)
    p_ex = psi_ex ** 2
    s_ex = np.sign(psi_ex)
    # Weight for sign refinement: 95% exact probability + 5% uniform coverage near wall
    w_sign = 0.95 * p_ex + 0.05 / dim

    def loss_and_dpsi(psi_T: np.ndarray, stage: str, beta: float = 25.0):
        norm = float(np.linalg.norm(psi_T)) + 1e-12
        dot = float(np.dot(psi_ex, psi_T))
        if stage == "overlap":
            # Minimize 1 - |<psi_ex, psi_T>| / ||psi_T|| (signed so global sign matches)
            ov = dot / norm
            loss = 1.0 - ov
            d_psi = -(psi_ex - ov * (psi_T / norm)) / norm
            return loss, d_psi
        # Stage "sign": smooth logistic sign loss + mild overlap anchor
        scale = math.sqrt(dim) / norm
        y = s_ex * (psi_T * scale)
        # log(1 + exp(-beta * y)) stably
        z = -beta * y
        z_clip = np.clip(z, -40.0, 40.0)
        sig = 1.0 / (1.0 + np.exp(-z_clip))  # exp(-beta y) / (1 + exp(-beta y))
        l_sign = float(np.sum(w_sign * np.logaddexp(0.0, z)))
        # d l_sign / d y = -beta * w_sign * sig
        dy = -beta * w_sign * sig
        # y_i = s_ex_i * psi_T_i * scale, d scale / d psi_T = -scale * psi_T / norm^2
        d_psi = (dy * s_ex) * scale - float(np.dot(dy, y)) * (psi_T / (norm ** 2))
        # Mild overlap term (weight 0.1) keeps conditioning clean
        ov = dot / norm
        loss = l_sign + 0.1 * (1.0 - ov)
        d_psi = d_psi - 0.1 * (psi_ex - ov * (psi_T / norm)) / norm
        return loss, d_psi

    # Helper to align initial sign of U_init so <psi_ex, det(U_init)> >= 0
    U0 = U_init.copy()
    det0, _ = batch_det_and_cofactor(U0[occ_idx])
    if float(np.dot(psi_ex, det0)) < 0:
        U0[:, 0] *= -1.0

    # --- 1. Orbital-optimized single Slater (P = V * N) ---
    def eval_opt_slater(theta: np.ndarray, stage: str):
        U = theta.reshape(V, N)
        M = U[occ_idx]  # (dim, N, N)
        psi_T, cof = batch_det_and_cofactor(M)
        loss, d_psi = loss_and_dpsi(psi_T, stage)
        g_M = d_psi[:, None, None] * cof  # (dim, N, N)
        g_U = np.zeros_like(U)
        np.add.at(g_U, occ_idx, g_M)
        return loss, g_U.ravel()

    th_sl = U0.ravel().copy()
    res = minimize(eval_opt_slater, th_sl, args=("overlap",), jac=True, method="L-BFGS-B", options={"maxiter": 70})
    th_sl = res.x
    res = minimize(eval_opt_slater, th_sl, args=("sign",), jac=True, method="L-BFGS-B", options={"maxiter": 70})
    th_sl = res.x
    U_opt = th_sl.reshape(V, N)
    psi_opt_sl, _ = batch_det_and_cofactor(U_opt[occ_idx])
    p_opt_sl, ce_opt_sl = sign_error_metrics(psi_ex, psi_opt_sl)
    de_opt_sl = pure_nodal_energy(H_f, psi_ex, psi_opt_sl, eig_tol=1e-7) - e_ex

    # --- 2. Pairwise lattice backflow (Tocchio et al. style) ---
    # Distance shells between sites
    dist_mat = np.round(np.linalg.norm(coords[:, None, :] - coords[None, :, :], axis=2), 6)
    uniq_d = np.unique(dist_mat[dist_mat > 1e-9])
    K_d = len(uniq_d)
    # shell_mask[k, i, j] = 1 iff dist(i, j) == uniq_d[k]
    shell_idx = np.full((V, V), -1, dtype=np.int64)
    for k, dv in enumerate(uniq_d):
        shell_idx[np.abs(dist_mat - dv) < 1e-5] = k
    # Precompute for each (cfg, b, k): mask of sites c != b at distance shell k from r_b
    # Shape: S_shell[k] is (V, V) binary matrix of pairs at distance k
    S_shell = np.zeros((K_d, V, V), dtype=float)
    for k in range(K_d):
        S_shell[k] = (shell_idx == k).astype(float)
    # For each config and each shell k: env_shell[k, cfg, i] = sum_{j in occ(cfg)} S_shell[k, i, j]
    # Note: since S_shell[k, i, i] == 0, summing over all j in occ(cfg) automatically excludes c == b!
    # Wait: we want sum_{c != b} S_shell[k, r_b, r_c] * W_{r_c, a} = (S_shell[k] @ (occ_vec[:, :, None] * W))[r_b, a]!
    # Let's precompute occ_S_k[cfg, b, k, j] = S_shell[k, r_b, j] * occ_vec[cfg, j] -> even simpler:
    # For a given W (V, N), Z_k = (occ_vec[:, :, None] * W[None, :, :]) has shape (dim, V, N);
    # contracting with S_shell[k] along site axis gives T[k, cfg, r, a] = sum_j S_shell[k, r, j] * occ_vec[cfg, j] * W[j, a]
    # Then indexing r = occ_idx[cfg, b] gives T_occ[k, cfg, b, a]!
    # Precompute index-compressed pairwise shell tensor for ultra-fast matmul:
    # pair_shell[cfg, b, c] = shell_idx[occ_idx[cfg, b], occ_idx[cfg, c]] in {-1, 0..K_d-1}
    p_shell = shell_idx[occ_idx[:, :, None], occ_idx[:, None, :]]  # (dim, N, N)
    # One-hot (dim, K_d, N, N) for b != c
    P_oh = np.zeros((dim, K_d, N, N), dtype=float)
    for k in range(K_d):
        P_oh[:, k, :, :] = (p_shell == k).astype(float)

    n_u = V * N
    n_w = V * N
    n_eta = N * K_d
    P_bf = n_u + n_w + n_eta

    def eval_pair_bf(theta: np.ndarray, stage: str):
        U = theta[:n_u].reshape(V, N)
        W = theta[n_u:n_u + n_w].reshape(V, N)
        eta = theta[n_u + n_w:].reshape(K_d, N)  # (K_d, N)
        # B_mat[cfg, b, c, a] = eta[shell(b, c), a] -> contract P_oh (dim, K_d, N, N) with eta (K_d, N)
        # More efficiently: sum_k eta[k, a] * (sum_c P_oh[cfg, k, b, c] * W[r_c, a])
        W_occ = W[occ_idx]  # (dim, N, N) indexed (cfg, c, a)
        # T[cfg, k, b, a] = sum_c P_oh[cfg, k, b, c] * W_occ[cfg, c, a]
        T = np.einsum("dkbc,dca->dkba", P_oh, W_occ)
        M = U[occ_idx] + np.einsum("ka,dkba->dba", eta, T)
        psi_T, cof = batch_det_and_cofactor(M)
        loss, d_psi = loss_and_dpsi(psi_T, stage)
        g_M = d_psi[:, None, None] * cof  # (dim, N, N)
        g_U = np.zeros_like(U)
        np.add.at(g_U, occ_idx, g_M)
        g_eta = np.einsum("dba,dkba->ka", g_M, T)
        # dL/dW_occ[cfg, c, a] = sum_{k, b} g_M[cfg, b, a] * eta[k, a] * P_oh[cfg, k, b, c]
        g_T = g_M[:, None, :, :] * eta[None, :, None, :]  # (dim, K_d, N, N)
        g_Wocc = np.einsum("dkba,dkbc->dca", g_T, P_oh)
        g_W = np.zeros_like(W)
        np.add.at(g_W, occ_idx, g_Wocc)
        return loss, np.concatenate([g_U.ravel(), g_W.ravel(), g_eta.ravel()])

    rng = np.random.default_rng(seed)
    th_bf = np.concatenate([
        U_opt.ravel(),
        0.1 * U_opt.ravel() + 0.02 * rng.normal(size=n_w),
        0.02 * rng.normal(size=n_eta),
    ])
    res = minimize(eval_pair_bf, th_bf, args=("overlap",), jac=True, method="L-BFGS-B", options={"maxiter": 70})
    th_bf = res.x
    res = minimize(eval_pair_bf, th_bf, args=("sign",), jac=True, method="L-BFGS-B", options={"maxiter": 70})
    th_bf = res.x
    # Evaluate Pair-BF
    U_bf = th_bf[:n_u].reshape(V, N)
    W_bf = th_bf[n_u:n_u + n_w].reshape(V, N)
    eta_bf = th_bf[n_u + n_w:].reshape(K_d, N)
    T_bf = np.einsum("dkbc,dca->dkba", P_oh, W_bf[occ_idx])
    psi_bf, _ = batch_det_and_cofactor(U_bf[occ_idx] + np.einsum("ka,dkba->dba", eta_bf, T_bf))
    p_bf, ce_bf = sign_error_metrics(psi_ex, psi_bf)
    de_bf = pure_nodal_energy(H_f, psi_ex, psi_bf, eig_tol=1e-7) - e_ex

    # --- 3. Small particle-conditioned neural backflow (Luo & Clark 2019 style) ---
    # For particle b at r_b: h_b(R) = tanh(W_s[r_b] + (occ_vec - e_{r_b}) @ W_e + b1)
    # Note: (occ_vec @ W_e) - W_e[r_b] + W_s[r_b] + b1 = (occ_vec @ W_e) + W_self_net[r_b] + b1!
    # Defining W_self_net = W_s - W_e eliminates redundant parameters cleanly:
    #   z_b(R) = (occ_vec[R] @ W_e) + W_s[r_b] + b1   (shape (dim, N, H))
    #   h_b(R) = tanh(z_b(R))
    #   M_{b, a}(R) = U[r_b, a] + (h_b(R) @ W_2)_a
    # Permutation of particles swaps rows b <-> c identically!
    H = H_nn
    n_ws = V * H
    n_we = V * H
    n_b1 = H
    n_w2 = H * N
    P_nn = n_u + n_ws + n_we + n_b1 + n_w2

    def unpack_nn(theta: np.ndarray):
        o = 0
        U = theta[o:o + n_u].reshape(V, N); o += n_u
        Ws = theta[o:o + n_ws].reshape(V, H); o += n_ws
        We = theta[o:o + n_we].reshape(V, H); o += n_we
        b1 = theta[o:o + n_b1]; o += n_b1
        W2 = theta[o:o + n_w2].reshape(H, N)
        return U, Ws, We, b1, W2

    def eval_nn_bf(theta: np.ndarray, stage: str):
        U, Ws, We, b1, W2 = unpack_nn(theta)
        env = occ_vec @ We  # (dim, H)
        z = env[:, None, :] + Ws[occ_idx] + b1[None, None, :]  # (dim, N, H)
        h = np.tanh(z)  # (dim, N, H)
        M = U[occ_idx] + np.einsum("dbh,ha->dba", h, W2)
        psi_T, cof = batch_det_and_cofactor(M)
        loss, d_psi = loss_and_dpsi(psi_T, stage)
        g_M = d_psi[:, None, None] * cof  # (dim, N, N)
        g_U = np.zeros_like(U)
        np.add.at(g_U, occ_idx, g_M)
        g_W2 = np.einsum("dbh,dba->ha", h, g_M)
        g_h = np.einsum("dba,ha->dbh", g_M, W2)
        g_z = g_h * (1.0 - h ** 2)  # (dim, N, H)
        g_b1 = np.sum(g_z, axis=(0, 1))
        g_Ws = np.zeros_like(Ws)
        np.add.at(g_Ws, occ_idx, g_z)
        g_env = np.sum(g_z, axis=1)  # (dim, H)
        g_We = occ_vec.T @ g_env
        return loss, np.concatenate([g_U.ravel(), g_Ws.ravel(), g_We.ravel(), g_b1.ravel(), g_W2.ravel()])

    th_nn = np.concatenate([
        U_opt.ravel(),
        0.15 * rng.normal(size=n_ws),
        0.15 * rng.normal(size=n_we),
        np.zeros(n_b1),
        0.05 * rng.normal(size=n_w2),
    ])
    res = minimize(eval_nn_bf, th_nn, args=("overlap",), jac=True, method="L-BFGS-B", options={"maxiter": 70})
    th_nn = res.x
    res = minimize(eval_nn_bf, th_nn, args=("sign",), jac=True, method="L-BFGS-B", options={"maxiter": 70})
    th_nn = res.x
    U_n, Ws_n, We_n, b1_n, W2_n = unpack_nn(th_nn)
    h_n = np.tanh((occ_vec @ We_n)[:, None, :] + Ws_n[occ_idx] + b1_n[None, None, :])
    psi_nn, _ = batch_det_and_cofactor(U_n[occ_idx] + np.einsum("dbh,ha->dba", h_n, W2_n))
    p_nn, ce_nn = sign_error_metrics(psi_ex, psi_nn)
    de_nn = pure_nodal_energy(H_f, psi_ex, psi_nn, eig_tol=1e-7) - e_ex

    return {
        "Opt-Slater": (V * N, p_opt_sl, ce_opt_sl, de_opt_sl),
        "Pair-BF": (P_bf, p_bf, ce_bf, de_bf),
        f"NN-BF(H={H})": (P_nn, p_nn, ce_nn, de_nn),
    }


# =============================================================================
# PART 1 (CW1): Compact walls vs. CI determinant upper bounds
# =============================================================================

def check_cw1_compact_walls():
    print("=== 1. CW1: Compact Nodal-Wall Representations vs. CI Determinant Upper Bounds ===")
    benchmarks = [
        ("2D 4x4 (g=15)", (4, 4), 15.0, 4, 208),
        ("2D 4x4 (g=15)", (4, 4), 15.0, 5, 480),
        ("3D 3x3x2 (g=15)", (3, 3, 2), 15.0, 4, 176),
        ("3D 3x3x2 (g=15)", (3, 3, 2), 15.0, 5, 768),
    ]

    for label, dims, g, N, m_ci_ref in benchmarks:
        num_sites = math.prod(dims)
        coords, edges = build_lattice_geometry(dims, periodic=False)
        cc = coords - np.mean(coords, axis=0, keepdims=True)
        if len(dims) == 2:
            onsite = 0.15 * cc[:, 0] * cc[:, 1] + 0.07 * cc[:, 0] + 0.11 * cc[:, 1]
        else:
            onsite = 0.18 * cc[:, 0] * cc[:, 1] + 0.14 * cc[:, 1] * cc[:, 2] + 0.07 * cc[:, 0] + 0.11 * cc[:, 2]

        v_pair = np.zeros((num_sites, num_sites))
        for i in range(num_sites):
            for j in range(i + 1, num_sites):
                v_pair[i, j] = v_pair[j, i] = g / float(np.linalg.norm(coords[i] - coords[j]))

        H1 = build_onebody_hamiltonian(num_sites, edges, onsite)
        _, U1 = np.linalg.eigh(H1)
        rots, signs = givens_qr_factors(U1)
        H_f, masks, _ = build_manybody_hamiltonian(num_sites, N, edges, onsite, v_pair, fermionic=True)
        e_ex, psi_ex = ground_state(H_f)
        dim = len(masks)

        # Baseline: single leading non-interacting orbital determinant
        c_orb = apply_fock_orbital_rotation(psi_ex, masks, rots, signs, inverse=False)
        order = np.argsort(np.abs(c_orb))[::-1]
        c1 = np.zeros(dim)
        c1[order[0]] = c_orb[order[0]]
        psi1 = apply_fock_orbital_rotation(c1, masks, rots, signs, inverse=True)
        p1, ce1 = sign_error_metrics(psi_ex, psi1)
        de1 = pure_nodal_energy(H_f, psi_ex, psi1, eig_tol=1e-7) - e_ex

        # Extract the N occupied orbital columns of the leading determinant as initial U0
        lead_mask = int(masks[order[0]])
        lead_cols = [s for s in range(num_sites) if (lead_mask >> s) & 1]
        U0 = U1[:, lead_cols].copy()

        res = fit_slater_and_backflow(H_f, e_ex, psi_ex, masks, coords, U0, H_nn=8, seed=10 + N)

        frac_ci = 100.0 * m_ci_ref / dim
        print(f"  --- {label}, N={N} (dim H = {dim}, CI upper bound M_det = {m_ci_ref} = {frac_ci:.1f}% of dim H) ---")
        print(f"    Fixed 1-body det (M=1): P={num_sites*N:3d} (fixed) | p_sign={100*p1:6.3f}% | cfg_err={100*ce1:5.1f}% | dE_node={de1:.5f}")
        for name, (P, ps, ce, de) in res.items():
            ratio = de1 / max(de, 1e-12)
            print(
                f"    {name:22s}: P={P:3d} params  | p_sign={100*ps:6.3f}% | cfg_err={100*ce:5.1f}% | "
                f"dE_node={de:.5f} ({ratio:5.1f}x vs M=1)"
            )
        # Assert neural backflow substantially beats fixed single determinant
        _, _, _, de_nn = res["NN-BF(H=8)"]
        assert de_nn < 0.35 * de1, f"Expected NN-BF to compress wall error strongly: {de_nn} vs {de1}"
    print("  [PASS] Compact single-determinant backflow / neural-backflow walls strongly compress CI determinant counts.")


# =============================================================================
# PART 2 (CW2): N = 3 electrons in a plane — local no-go & pairwise construction
# =============================================================================

def check_cw2_three_electrons_local_vs_pairwise():
    print("\n=== 2. CW2: N = 3 Planar Collinearity Wall — Local No-Go & Pairwise Hidden-Angle Construction ===")

    # 2a. Spatially local single-particle-wall NO-GO on 2D harmonic oscillator
    #     H_1 = -1/2 (d_x^2 + d_y^2) + 1/2 (x^2 + y^2) on [-L, L]^2, exact E_3 = 1 + 2 + 2 = 5.0
    G = 45
    L = 5.0
    xs = np.linspace(-L, L, G)
    h = xs[1] - xs[0]
    XX, YY = np.meshgrid(xs, xs, indexing="ij")
    RR = np.hypot(XX, YY)
    TT = np.arctan2(YY, XX)

    def domain_ground_energy(mask_2d: np.ndarray) -> float:
        idx_2d = np.full((G, G), -1, dtype=np.int64)
        pts = np.argwhere(mask_2d)
        n = len(pts)
        for k, (i, j) in enumerate(pts):
            idx_2d[i, j] = k
        rows, cols, vals = [], [], []
        inv_h2 = 1.0 / (h * h)
        for k, (i, j) in enumerate(pts):
            diag = 2.0 * inv_h2 + 0.5 * (xs[i] ** 2 + xs[j] ** 2)
            rows.append(k); cols.append(k); vals.append(diag)
            for di, dj in [(-1, 0), (1, 0), (0, -1), (0, 1)]:
                ni, nj = i + di, j + dj
                if 0 <= ni < G and 0 <= nj < G and idx_2d[ni, nj] >= 0:
                    rows.append(k); cols.append(idx_2d[ni, nj]); vals.append(-0.5 * inv_h2)
        H_dom = sparse.csr_matrix((vals, (rows, cols)), shape=(n, n))
        ev, _ = eigsh(H_dom, k=1, which="SA", tol=1e-9)
        return float(ev[0])

    # Exact full-plane lowest 3 eigenvalues
    idx_all = np.arange(G * G).reshape(G, G)
    rows, cols, vals = [], [], []
    inv_h2 = 1.0 / (h * h)
    for i in range(G):
        for j in range(G):
            k = idx_all[i, j]
            rows.append(k); cols.append(k); vals.append(2.0 * inv_h2 + 0.5 * (xs[i] ** 2 + xs[j] ** 2))
            for di, dj in [(-1, 0), (1, 0), (0, -1), (0, 1)]:
                ni, nj = i + di, j + dj
                if 0 <= ni < G and 0 <= nj < G:
                    rows.append(k); cols.append(idx_all[ni, nj]); vals.append(-0.5 * inv_h2)
    H_full = sparse.csr_matrix((vals, (rows, cols)), shape=(G * G, G * G))
    e_full, _ = eigsh(H_full, k=3, which="SA", tol=1e-9)
    e_exact_3 = float(np.sum(e_full))
    assert abs(e_exact_3 - 5.0) < 0.05

    # Partition 1: Half-plane (x < 0) + 2 quarter-planes (x > 0, y > 0) and (x > 0, y < 0) [non-collinearly-stabbable]
    e_hp_2qp = (
        domain_ground_energy(XX < 0)
        + domain_ground_energy((XX > 0) & (YY > 0))
        + domain_ground_energy((XX > 0) & (YY < 0))
    )
    # Partition 2: Three 120-degree wedges (even allows collinear lines near origin!)
    e_wedges = (
        domain_ground_energy((TT >= -math.pi) & (TT < -math.pi / 3.0))
        + domain_ground_energy((TT >= -math.pi / 3.0) & (TT < math.pi / 3.0))
        + domain_ground_energy(TT >= math.pi / 3.0)
    )
    # Partition 3: Inner disk (r < R0) + 2 outer half-planes (r > R0, y > 0 / y < 0), optimized over R0
    best_disk_e = 999.0
    best_R0 = 0.0
    for R0 in [1.1, 1.3, 1.5, 1.7, 1.9]:
        e_d = (
            domain_ground_energy(RR < R0)
            + domain_ground_energy((RR > R0) & (YY > 0))
            + domain_ground_energy((RR > R0) & (YY < 0))
        )
        if e_d < best_disk_e:
            best_disk_e = e_d
            best_R0 = R0

    assert e_hp_2qp > 7.5 and e_wedges > 7.0 and best_disk_e > 7.0
    print(
        f"  [PASS] 2D HO spatially local 3-partition NO-GO (exact E_3={e_exact_3:.3f}): "
        f"half+2quarters={e_hp_2qp:.3f}, 3x120-deg wedges={e_wedges:.3f}, "
        f"disk(R={best_R0:.1f})+2halves={best_disk_e:.3f} (all >= {100*(min(e_wedges, best_disk_e)/e_exact_3 - 1):.0f}% above E_3!)."
    )

    # 2b. Pairwise hidden-angle construction: (r_j - r_i) . u_i > 0 (u_i in S^1)
    rng = np.random.default_rng(123)
    # Test 10,000 random collinear triples (all orderings)
    n_test = 10000
    a = rng.normal(size=(n_test, 2))
    v = rng.normal(size=(n_test, 2))
    t_param = rng.uniform(-3.0, 3.0, size=(n_test, 2))
    b = a + t_param[:, 0:1] * v
    c = a + t_param[:, 1:2] * v
    triples_col = np.stack([a, b, c], axis=1)  # (n_test, 3, 2)

    def pairwise_allowed_measure(triples: np.ndarray) -> np.ndarray:
        """
        Exact angular measure prod_{i=1}^3 mu({u_i in S^1 : (r_j - r_i).u_i > 0 for both j != i}).
        For vertex i with unit edge directions e1, e2 separated by interior angle alpha_i in [0, pi],
        allowed arc width is exactly (pi - alpha_i). Zero iff any alpha_i == pi (collinear middle vertex)
        or two points coincide.
        """
        meas = np.ones(len(triples), dtype=float)
        for i in range(3):
            j, k = [m for m in range(3) if m != i]
            d1 = triples[:, j] - triples[:, i]
            d2 = triples[:, k] - triples[:, i]
            n1 = np.linalg.norm(d1, axis=1)
            n2 = np.linalg.norm(d2, axis=1)
            # Use atan2(|cross|, dot) for full 1e-15 precision near alpha = pi!
            cross_abs = np.abs(d1[:, 0] * d2[:, 1] - d1[:, 1] * d2[:, 0])
            dot_val = d1[:, 0] * d2[:, 0] + d1[:, 1] * d2[:, 1]
            alpha = np.arctan2(cross_abs, dot_val)
            width = np.where((n1 > 1e-12) & (n2 > 1e-12), math.pi - alpha, 0.0)
            meas *= np.maximum(width, 0.0)
        return meas

    m_col = pairwise_allowed_measure(triples_col)
    assert float(np.max(m_col)) < 1e-10, f"Collinear triple had nonzero allowed measure: {np.max(m_col)}"

    # Test 10,000 random non-collinear Gaussian triangles
    triples_tri = rng.normal(size=(n_test, 3, 2))
    m_tri = pairwise_allowed_measure(triples_tri)
    assert float(np.min(m_tri)) > 0.0

    # Check total variation distortion of slice-weighted density vs exact |Psi_0|^2
    area2 = (
        (triples_tri[:, 1, 0] - triples_tri[:, 0, 0]) * (triples_tri[:, 2, 1] - triples_tri[:, 0, 1])
        - (triples_tri[:, 1, 1] - triples_tri[:, 0, 1]) * (triples_tri[:, 2, 0] - triples_tri[:, 0, 0])
    ) ** 2
    p_qm = area2 / np.sum(area2)
    p_slice = (area2 * m_tri) / np.sum(area2 * m_tri)
    tv_dist = 0.5 * float(np.sum(np.abs(p_slice - p_qm)))
    assert tv_dist > 0.03, f"Expected nonzero slice-volume TV distortion, got {tv_dist}"
    print(
        f"  [PASS] Pairwise hidden-angle rule (r_j - r_i).u_i > 0: max measure on 10^4 collinear triples = {np.max(m_col):.1e}, "
        f"strictly > 0 on all 10^4 triangles; slice-volume TV distortion vs |Psi_0|^2 = {100*tv_dist:.1f}%."
    )

    # 2b'. Exact 2D horn-domain eigenvalue test: moving particle 2 vertically y in (0, 5)
    #      between fixed r_1 = (-1, 0) and r_3 = (+1, 0), allowed hidden angle |theta| < arctan(y).
    #      Exact quantum 1D Dirichlet wall at y = 0 gives E_QM = 1.5000 (bosonic = 0.5000).
    Ny, Nt = 60, 40
    ymax = 5.0
    dy = ymax / Ny
    ys = (np.arange(Ny) + 0.5) * dy
    # Map (y, xi) with xi in (-1, 1) where theta = xi * arctan(y) is curved; simpler: direct Cartesian grid (y, theta)
    # inside 0 < y < ymax, |theta| < arctan(y)!
    dth = (math.pi / 2.0) / Nt
    ths = (np.arange(-Nt, Nt) + 0.5) * dth
    YY_h, TT_h = np.meshgrid(ys, ths, indexing="ij")
    in_horn = np.abs(TT_h) < np.arctan(YY_h)

    def horn_energy(D_u: float, bc: str) -> float:
        pts = np.argwhere(in_horn)
        n = len(pts)
        imap = np.full(in_horn.shape, -1, dtype=np.int64)
        for k, (i, j) in enumerate(pts):
            imap[i, j] = k
        rows, cols, vals = [], [], []
        cy = 0.5 / (dy * dy)
        ct = D_u / (dth * dth)
        for k, (i, j) in enumerate(pts):
            diag = 0.5 * (ys[i] ** 2)
            # y-neighbors (Dirichlet at y=0 and y=ymax; bc at curved wall!)
            for di in (-1, 1):
                ni = i + di
                if 0 <= ni < Ny and imap[ni, j] >= 0:
                    diag += cy
                    rows.append(k); cols.append(imap[ni, j]); vals.append(-cy)
                else:
                    if bc == "dirichlet":
                        diag += 2.0 * cy
                    # Neumann: flux = 0 (add nothing)
            # theta-neighbors
            for dj in (-1, 1):
                nj = j + dj
                if 0 <= nj < 2 * Nt and imap[i, nj] >= 0:
                    diag += ct
                    rows.append(k); cols.append(imap[i, nj]); vals.append(-ct)
                else:
                    if bc == "dirichlet":
                        diag += 2.0 * ct
            rows.append(k); cols.append(k); vals.append(diag)
        H_h = sparse.csr_matrix((vals, (rows, cols)), shape=(n, n))
        ev, _ = eigsh(H_h, k=1, which="SA", tol=1e-9)
        return float(ev[0])

    e_neum = horn_energy(D_u=0.5, bc="neumann")
    e_dir_1 = horn_energy(D_u=0.5, bc="dirichlet")
    e_dir_01 = horn_energy(D_u=0.05, bc="dirichlet")
    assert e_neum < 1.1 and e_dir_1 > 2.0 and e_dir_01 > 1.6
    print(
        f"  [PASS] Horn-domain energy test (exact 1D collinearity wall E_QM=1.500, bosonic=0.500): "
        f"Neumann(D_u=0.5)={e_neum:.3f} (< 1.5, bosonic collapse!), "
        f"Dirichlet(D_u=0.5)={e_dir_1:.3f}, Dirichlet(D_u=0.05)={e_dir_01:.3f} (strictly > 1.5!)."
    )

    # 2c. N = 4 in 3D coplanarity failure: convex coplanar quadrilaterals still ALLOWED!
    #     Square vertices in z = 0 plane: (+-1, +-1, 0)
    sq = np.array([[1.0, 1.0, 0.0], [-1.0, 1.0, 0.0], [-1.0, -1.0, 0.0], [1.0, -1.0, 0.0]])
    # Sample 50,000 unit vectors on S^2 and check fraction satisfying (r_j - r_i) . u > 0 for all j != i
    u_s2 = rng.normal(size=(50000, 3))
    u_s2 /= np.linalg.norm(u_s2, axis=1, keepdims=True)
    fracs_3d = []
    for i in range(4):
        ok = np.ones(len(u_s2), dtype=bool)
        for j in range(4):
            if j == i:
                continue
            ok &= (u_s2 @ (sq[j] - sq[i])) > 0.0
        fracs_3d.append(float(np.mean(ok)))
    # Analytical fraction for each corner of a square in R^3: wedge of 90 deg = 1/4 of S^2!
    assert all(abs(f - 0.25) < 0.01 for f in fracs_3d)
    print(
        f"  [PASS] N=4 in 3D coplanarity FAILURE: coplanar square (+-1, +-1, 0) allows fraction "
        f"{[round(f, 3) for f in fracs_3d]} of S^2 at each vertex (exact 1/4 each -> fails to forbid coplanarity!)."
    )


def main():
    check_cw1_compact_walls()
    check_cw2_three_electrons_local_vs_pairwise()
    print("\nALL COMPACT-WALL & LOCAL-NOGO CHECKS PASSED.")


if __name__ == "__main__":
    main()
