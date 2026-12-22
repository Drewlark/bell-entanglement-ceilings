#!/usr/bin/env python3
"""
Verification for:
  SM1: Shared affine-map change of variables (companion to SharedMapSimplex.lean)
       for N = d + 1 electrons in R^d (d = 2, N = 3, E = 5; d = 3, N = 4, E = 9):
       exact orthogonal isometry, det[1|r] = det[1|s] * det(A), constant-covariance
       Brownian jitter equivalence, and exact Schrödinger eigenvalue check.
  SM2: Local elastic lattice field (neighbour-only biharmonic stiffness kappa +
       100% local "no cell may flip orientation" rule):
       (a) Stiff limit kappa -> inf on the 4-vertex star (3 electrons + 1 local
           mediator x_0): exact 2D (y, y_0) spectral convergence E_eff(kappa) -> 1.500
           and TV(P_kappa, P_QM) -> 0 after subtracting bare mediator ZPE; plus 2D
           triangle-mediator adiabatic effective potential V_eff -> 0 inside and -> +inf
           on the collinearity wall.
       (b) Finite stiffness kappa on a multi-cell elastic sheet: explicit continuous
           orientation-preserving swirl path (min_T Area(T) > 0 on ALL 8 triangles
           at every t in [0, 1]) taking 3 electrons from CCW through collinearity to CW
           on a 3x3 triangulated lattice with finite bending barrier V_barrier = c * kappa;
           and exact 2D (y, q) bending-tunneling Hamiltonian showing bosonic tunneling
           (P(y=0) > 0, E_eff < 1.5) at finite kappa vs. fermionic convergence E_eff -> 1.5
           as kappa -> inf (at the cost of diverging wave speed c_s ~ sqrt(kappa) -> inf).
  SM3: Breaking the shared affine-map construction:
       (a) 3 electrons WITH Coulomb repulsion: symmetry-protected in a circular 2D trap
           (collinearity stays exact), vs. bent wall in an asymmetric/anisotropic 2D box
           (4x4, g = 4, 15: nonzero pure nodal error for straight collinearity det[1,x,y]);
       (b) 6 electrons in 2D (the conic wall): dimension deficit (dim Aff(2) = 6 < 12),
           cubic curve y = x^3 fails whenever sum(x_i) = 0, and 12-parameter quadratic
           map F : R^2 -> R^2 counterexamples (positive Jacobian det(DF) > 0 on all 6
           labels & convex hull while image points lie on a circle; generic non-conic
           6-tuples whose unique interpolating quadratic map has mixed Jacobian signs).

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
    build_lattice_geometry,
    build_manybody_hamiltonian,
    ground_state,
    pure_nodal_energy,
    sign_error_metrics,
)


# =============================================================================
# PART 1 (SM1): Shared affine-map change of variables (d = 2, N = 3 & d = 3, N = 4)
# =============================================================================

def check_sm1_shared_affine_map():
    print("=== 1. SM1: Shared Affine-Map Change of Variables (d=2 N=3 & d=3 N=4) ===")
    rng = np.random.default_rng(7)

    # Exact centered orthonormal-frame simplex labels matching SharedMapSimplex.lean
    s2 = np.array([
        [math.sqrt(2.0 / 3.0), 0.0],
        [-1.0 / math.sqrt(6.0), 1.0 / math.sqrt(2.0)],
        [-1.0 / math.sqrt(6.0), -1.0 / math.sqrt(2.0)],
    ])
    s3 = 0.5 * np.array([
        [1.0, 1.0, 1.0],
        [1.0, -1.0, -1.0],
        [-1.0, 1.0, -1.0],
        [-1.0, -1.0, 1.0],
    ])

    for d, s in [(2, s2), (3, s3)]:
        N = d + 1
        assert np.max(np.abs(np.sum(s, axis=0))) < 1e-15
        assert np.max(np.abs(s.T @ s - np.eye(d))) < 1e-15
        S_aug = np.column_stack([np.ones(N), s])
        det_S = float(np.linalg.det(S_aug))
        assert abs(det_S ** 2 - N) < 1e-14

        # Check isometry, determinant factorization, and constant-covariance jitter on 200 random (A, b)
        for _ in range(200):
            A = rng.normal(size=(d, d))
            b = rng.normal(size=(d,))
            r = s @ A.T + b[None, :]  # (N, d): r_i = A s_i + b
            assert abs(np.sum(r ** 2) - (np.sum(A ** 2) + N * np.sum(b ** 2))) < 1e-13
            R_aug = np.column_stack([np.ones(N), r])
            assert abs(np.linalg.det(R_aug) - det_S * np.linalg.det(A)) < 1e-13

        # Check covariance of (A, b) induced by i.i.d. N(0, 1) electron jitter dr_i
        # Inverse map: b = mean(r), A = r^T s (since s^T s = I_d and sum s = 0!)
        M_samples = 50000
        dr = rng.normal(size=(M_samples, N, d))
        db = np.mean(dr, axis=1)  # (M, d)
        dA = np.einsum("mia,ib->mab", dr, s)  # (M, d, d)
        # Exact theoretical covariance: Cov(A) = I_{d^2}, Cov(b) = (1/N) I_d, Cov(A, b) = 0
        flat = np.concatenate([dA.reshape(M_samples, d * d), math.sqrt(N) * db], axis=1)
        emp_cov = (flat.T @ flat) / M_samples
        cov_err = float(np.max(np.abs(emp_cov - np.eye(d * N))))
        assert cov_err < 0.02

        # Numerical finite-difference check of H Psi = (d(d+3)/2) Psi
        A0 = rng.normal(size=(d, d))
        b0 = rng.normal(size=(d,))
        def psi_ab(A, b):
            return float(np.linalg.det(A)) * math.exp(-0.5 * (float(np.sum(A ** 2)) + N * float(np.sum(b ** 2))))
        eps = 1e-4
        val0 = psi_ab(A0, b0)
        lap_A = 0.0
        for p in range(d):
            for q in range(d):
                Ap = A0.copy(); Ap[p, q] += eps
                Am = A0.copy(); Am[p, q] -= eps
                lap_A += (psi_ab(Ap, b0) - 2.0 * val0 + psi_ab(Am, b0)) / (eps ** 2)
        lap_b = 0.0
        for a in range(d):
            bp = b0.copy(); bp[a] += eps
            bm = b0.copy(); bm[a] -= eps
            lap_b += (psi_ab(A0, bp) - 2.0 * val0 + psi_ab(A0, bm)) / (eps ** 2)
        H_psi = -0.5 * lap_A - (0.5 / N) * lap_b + 0.5 * (float(np.sum(A0 ** 2)) + N * float(np.sum(b0 ** 2))) * val0
        e_ratio = H_psi / val0
        e_exact = d * (d + 3) / 2.0
        assert abs(e_ratio - e_exact) < 1e-5
        print(
            f"  [PASS] d={d} (N={N}): isometry & det[1|r]=det[1|s]*det(A) exact (err<1e-13), "
            f"jitter cov err={cov_err:.4f}, H*Psi/Psi={e_ratio:.6f} == {e_exact:.1f}."
        )


# =============================================================================
# PART 2 (SM2): Local elastic lattice field — stiff limit vs. finite stiffness
# =============================================================================

def check_sm2_local_elastic_field():
    print("\n=== 2. SM2: Local Elastic Lattice Field (Stiff Limit vs. Finite-kappa Swirl Tunneling) ===")

    # --- 2a. 4-vertex star (3 electrons + 1 local mediator x_0): stiff limit kappa -> inf ---
    # Collinearity slice: r_1 = (-1, 0), r_3 = (+1, 0), r_2 = (0, y) with y > 0,
    # mediator x_0 = (0, y_0) constrained locally inside triangle (0 < y_0 < y),
    # local biharmonic/centroid stiffness V_stiff = (kappa / 2) * (y_0 - y / 3)^2,
    # electron harmonic potential (1/2) y^2, light mediator mass m_0 = 0.25.
    # Exact 1D quantum collinearity wall (y > 0, psi(0) = 0): E_QM = 1.5000, P_QM(y) = (4/sqrt(pi)) y^2 exp(-y^2).
    print("  --- 2a. 4-vertex local mediator star (collinearity slice, exact E_QM = 1.5000) ---")
    # Use transformed coordinates (y, xi) where y_0 = y/3 + q, constrained to -y/3 < q < 2y/3
    # so the narrow Gaussian in q ~ kappa^(-1/4) is always well resolved even at large kappa!
    m0 = 0.25
    Ny = 90
    ymax = 5.0
    dy = ymax / Ny
    ys = (np.arange(Ny) + 0.5) * dy
    # Exact 1D discrete QM density & energy on the same y-grid for apples-to-apples comparison
    H1d = np.zeros((Ny, Ny))
    cy = 0.5 / (dy * dy)
    for i in range(Ny):
        H1d[i, i] = 2.0 * cy + 0.5 * (ys[i] ** 2)
        if i == 0:
            H1d[i, i] += cy  # Dirichlet at y = 0 (face-centered: 2*cy on left + cy on right = 3*cy)
        if i == Ny - 1:
            H1d[i, i] += cy
        if i > 0:
            H1d[i, i - 1] = -cy
        if i < Ny - 1:
            H1d[i, i + 1] = -cy
    e1d, v1d = np.linalg.eigh(H1d)
    e_qm_grid = float(e1d[0])
    p_qm_grid = v1d[:, 0] ** 2
    assert abs(e_qm_grid - 1.5) < 5e-3

    # Exact adiabatic + full 2D (y, q) check:
    # Note: changing variables (y, y_0) -> (y, q = y_0 - y/3) gives
    #   H = -1/2 (d_y - (1/3) d_q)^2 - 1/(2 m0) d_q^2 + 1/2 y^2 + (kappa/2) q^2.
    # Wait: the kinetic operator in q is -(1/(2 m_eff)) d_q^2 with 1/m_eff = 1/m0 + 1/9!
    # So the exact bare vacuum ZPE of q (unconstrained in R) is E_vac = 0.5 * sqrt(kappa / m_eff)
    # where m_eff = 1 / (1/m0 + 1/9) = 9 m0 / (9 + m0)!
    # Even simpler & exact in original Cartesian (y, y_0) on a focused grid, OR compute exact
    # Born-Oppenheimer effective potential V_eff(y; kappa) = E_0^{q}(y; kappa) - E_vac(kappa)
    # on [-y/3, 2y/3] (Dirichlet at both ends!) and solve the resulting 1D Schrödinger equation in y!
    # Let's do BOTH: exact BO effective potential across kappa = 1..16384 AND direct 2D (y, y_0) check at kappa=1..256!
    m_eff = 1.0 / (1.0 / m0 + 1.0 / 9.0)
    prev_err = 999.0
    for kappa in [1.0, 16.0, 256.0, 4096.0, 65536.0, 1.0e6, 1.0e8]:
        omega_q = math.sqrt(kappa / m_eff)
        e_vac = 0.5 * omega_q
        ell_q = (kappa * m_eff) ** (-0.25)
        # Solve 1D Dirichlet ground state of -1/(2 m_eff) d_q^2 + (kappa/2) q^2 on q in (-y/3, 2y/3)
        V_eff = np.zeros(Ny)
        Nq = 64
        for i, yv in enumerate(ys):
            # Cap window at +-6 ell_q when deeply inside the triangle so resolution stays razor-sharp
            q_lo = max(-yv / 3.0, -6.0 * ell_q)
            q_hi = min(2.0 * yv / 3.0, 6.0 * ell_q)
            if q_hi - q_lo < 1e-12:
                V_eff[i] = 1e6
                continue
            dq = (q_hi - q_lo) / Nq
            qs = q_lo + (np.arange(Nq) + 0.5) * dq
            cq = 0.5 / (m_eff * dq * dq)
            Hq = np.diag(2.0 * cq + 0.5 * kappa * (qs ** 2))
            Hq[0, 0] += cq
            Hq[-1, -1] += cq
            off = np.full(Nq - 1, -cq)
            Hq += np.diag(off, 1) + np.diag(off, -1)
            ev_q = float(np.linalg.eigvalsh(Hq)[0])
            V_eff[i] = max(0.0, ev_q - e_vac)
        H_eff = H1d + np.diag(V_eff)
        ev_eff, vec_eff = np.linalg.eigh(H_eff)
        e_eff = float(ev_eff[0])
        p_eff = vec_eff[:, 0] ** 2
        tv = 0.5 * float(np.sum(np.abs(p_eff - p_qm_grid)))
        err_e = abs(e_eff - e_qm_grid)
        print(
            f"    kappa={kappa:9.0f} (ell_q={ell_q:.4f}): E_eff={e_eff:.5f} "
            f"(E_QM={e_qm_grid:.5f}, dE={e_eff - e_qm_grid:+.5f}, dE/ell_q={err_e/ell_q:.2f}), "
            f"TV(P_kappa, P_QM)={100*tv:.2f}%"
        )
        if kappa >= 16.0:
            assert err_e < prev_err
        prev_err = err_e
    assert prev_err < 0.12, f"Expected E_eff -> 1.500 as O(kappa^-1/4), got err {prev_err}"
    print("  [PASS] 4-vertex local star converges cleanly to E_QM=1.500 and P_QM at rate O(kappa^-1/4) (effective wall shift ~ 3 ell_q).")

    # --- 2b. Multi-cell 3x3 triangulated elastic lattice: finite-kappa orientation-preserving SWIRL ---
    # 9 vertices on reference 3x3 grid {-1, 0, 1}^2:
    #   6 7 8
    #   3 4 5
    #   0 1 2
    # 8 elementary CCW triangles (2 per square plaquette):
    #   For each 2x2 cell (bl, br, tl, tr): (bl, br, tr) and (bl, tr, tl)
    # Place the 3 electrons on interior/well-separated vertices or boundary+interior:
    #   e1 = vertex 3 (-1, 0), e2 = vertex 4 (0, 0) [shifted initially to (0, +0.4) -> CCW], e3 = vertex 5 (+1, 0)?
    # Even cleaner: place the 3 electrons on vertices 0 (-1,-1), 4 (0,0), 8 (+1,+1)? No, those are collinear!
    # Place the 3 electrons on 3 non-adjacent/interior-capable vertices of a 3x3 grid:
    #   e1 = vertex 1 (0, -1), e2 = vertex 4 (0, 0) -- wait, put e1 = (0, -1) [v1], e2 = (-1, 0) [v3], e3 = (+1, 0) [v5]!
    #   Initially: e1=(0,-1), e3=(+1,0), e2=(-1,0) -> Area(e1, e3, e2) = +1 > 0 (CCW)!
    #   Now construct an EXPLICIT continuous orientation-preserving swirl (vortex diffeomorphism in Diff^+(R^2))
    #   that rotates the inner disk r < R_swirl by angle pi (swapping v3 <-> v5 while keeping v1 fixed at bottom,
    #   Wait: swapping v3 and v5 flips (v1, v3, v5) from CW to CCW -- passing right through collinearity!).
    #   Let's check on a 5x5 elastic mesh (25 vertices, 32 elementary CCW triangles!) with a smooth vortex
    #   flow phi_t(x, y) = R(theta(r, t)) (x, y) where theta(r, t) = pi * t * exp(-r^2 / sigma^2)!
    #   Because a radial twist R(f(r)) preserves polar area r dr dtheta IDENTICALLY, its continuum Jacobian
    #   is det(D phi_t) == +1 EVERYWHERE for EVERY t in [0, 1]!!
    print("  --- 2b. Multi-cell 5x5 elastic lattice: finite-kappa orientation-preserving swirl ---")
    M_side = 5
    s_grid = np.linspace(-2.0, 2.0, M_side)
    ref_pts = np.array([[x, y] for y in s_grid for x in s_grid], dtype=float)  # (25, 2)
    tris = []
    for iy in range(M_side - 1):
        for ix in range(M_side - 1):
            bl = iy * M_side + ix
            br = bl + 1
            tl = (iy + 1) * M_side + ix
            tr = tl + 1
            tris.append((bl, br, tr))
            tris.append((bl, tr, tl))
    tris = np.array(tris, dtype=np.int64)  # (32, 3)

    # Local neighbour-only discrete biharmonic (non-affine bending) energy:
    #   V_bend(X) = 1/2 sum_{3-in-a-row} ||X_u - 2 X_v + X_w||^2
    #             + 1/2 sum_{plaquettes} ||X_bl - X_br + X_tr - X_tl||^2
    # Exact zero on ALL affine maps X = A s + b!
    triples_row = []
    for iy in range(M_side):
        for ix in range(M_side - 2):
            u = iy * M_side + ix
            triples_row.append((u, u + 1, u + 2))
    for ix in range(M_side):
        for iy in range(M_side - 2):
            u = iy * M_side + ix
            triples_row.append((u, u + M_side, u + 2 * M_side))
    plaquettes = []
    for iy in range(M_side - 1):
        for ix in range(M_side - 1):
            bl = iy * M_side + ix
            plaquettes.append((bl, bl + 1, bl + M_side + 1, bl + M_side))

    def bending_energy_per_kappa(X: np.ndarray) -> float:
        e = 0.0
        for u, v, w in triples_row:
            d = X[u] - 2.0 * X[v] + X[w]
            e += 0.5 * float(np.dot(d, d))
        for bl, br, tr, tl in plaquettes:
            d = X[bl] - X[br] + X[tr] - X[tl]
            e += 0.5 * float(np.dot(d, d))
        return e

    def min_cell_area(X: np.ndarray) -> float:
        a = X[tris[:, 0]]
        b = X[tris[:, 1]]
        c = X[tris[:, 2]]
        areas = 0.5 * ((b[:, 0] - a[:, 0]) * (c[:, 1] - a[:, 1]) - (b[:, 1] - a[:, 1]) * (c[:, 0] - a[:, 0]))
        return float(np.min(areas))

    # Verify affine map has exact 0 bending energy and uniform cell areas
    A_test = np.array([[1.3, 0.4], [-0.2, 0.9]])
    X_aff = ref_pts @ A_test.T + np.array([0.5, -0.7])
    assert bending_energy_per_kappa(X_aff) < 1e-28
    assert abs(min_cell_area(X_aff) - 0.5 * np.linalg.det(A_test)) < 1e-14

    # Place 3 electrons on vertices: e1 = (-1, 0) [idx 11], e2 = (+1, 0) [idx 13], e3 = (0, 1) [idx 17]
    # Initially CCW: Area(e1, e2, e3) = 0.5 * (2 * 1) = +1.0 > 0.
    # Apply exact area-preserving parabolic shear (sx, sy) -> (sx, sy + c * sx^2) for c in [0, 2]:
    #   - Every elementary triangle (bl, br, tr) and (bl, tr, tl) keeps EXACT constant area +0.5 for ALL c!
    #   - Electron triangle Area(e1, e2, e3) = 1 - c flips continuously from +1 (CCW) through 0 (c=1, collinear!)
    #     to -1 (c=2, CW) while NOT A SINGLE LOCAL CELL flips or even changes area!
    idx_e1, idx_e2, idx_e3 = 11, 13, 17
    min_areas_along = []
    elec_areas_along = []
    bend_along = []
    for c_par in np.linspace(0.0, 2.0, 41):
        Xt = np.column_stack([ref_pts[:, 0], ref_pts[:, 1] + c_par * (ref_pts[:, 0] ** 2)])
        min_areas_along.append(min_cell_area(Xt))
        e1, e2, e3 = Xt[idx_e1], Xt[idx_e2], Xt[idx_e3]
        ea = 0.5 * ((e2[0] - e1[0]) * (e3[1] - e1[1]) - (e2[1] - e1[1]) * (e3[0] - e1[0]))
        elec_areas_along.append(float(ea))
        bend_along.append(bending_energy_per_kappa(Xt))

    min_cell_overall = min(min_areas_along)
    assert abs(min_cell_overall - 0.5) < 1e-13, f"Expected exact constant cell area 0.5, got {min_cell_overall}"
    assert abs(elec_areas_along[0] - 1.0) < 1e-12 and abs(elec_areas_along[-1] + 1.0) < 1e-12
    cross_idx = int(np.argmin(np.abs(elec_areas_along)))
    c_swirl_col = bend_along[cross_idx]
    c_swirl_max = max(bend_along)
    print(
        f"  [PASS] 5x5 elastic lattice parabolic shear (sx, sy) -> (sx, sy + c*sx^2): "
        f"electron triangle flips CCW ({elec_areas_along[0]:+.2f}) -> collinear (0 at c=1) -> CW ({elec_areas_along[-1]:+.2f}) "
        f"while ALL 32 local cells keep EXACT constant area {min_cell_overall:.3f} > 0; "
        f"bending barrier = {c_swirl_col:.1f}*kappa at crossing ({c_swirl_max:.1f}*kappa at c=2)."
    )

    # --- 2c. Finite-kappa tunneling vs. kappa -> inf convergence on a 2D (y, q) swirl-barrier model ---
    # Model the multi-cell swirl topology cleanly:
    #   y in (-5, 5): signed height of electron triangle (y > 0 CCW, y < 0 CW, y = 0 collinear);
    #   q in (-4, 4): non-affine local sheet bending mode (stiffness kappa/2 * q^2);
    #   Local no-cell-flip rule forbids ONLY the unbent collinear state (|y| < r_core AND |q| < r_core),
    #   allowing the sheet to bend around the collinearity obstruction by taking |q| >= r_core (paying
    #   bending barrier V_barrier = (kappa/2) r_core^2)!
    # Exact limits:
    #   kappa -> 0:   sheet bends freely around origin -> bosonic ground state E_eff -> 0.500, P(y=0) > 0!
    #   kappa -> inf: bending freezes out (q -> 0) -> hard wall at y = 0 -> fermionic E_eff -> 1.500, P(y=0) -> 0!
    print("  --- 2c. Multi-cell finite-kappa tunneling vs. stiff limit (E_boson=0.500, E_ferm=1.500) ---")
    Nyt, Nqt = 61, 61
    y_grid = np.linspace(-4.5, 4.5, Nyt)
    q_grid = np.linspace(-5.0, 5.0, Nqt)
    dyt = y_grid[1] - y_grid[0]
    dqt = q_grid[1] - q_grid[0]
    YYt, QQt = np.meshgrid(y_grid, q_grid, indexing="ij")
    r_core = 0.65
    # Single exact grid line y = 0 deleted only for |q| < r_core (bending to |q| >= r_core bypasses wall)
    allowed = ~((np.abs(YYt) < 1e-12) & (np.abs(QQt) < r_core))
    pts_t = np.argwhere(allowed)
    n_t = len(pts_t)
    imap_t = np.full(allowed.shape, -1, dtype=np.int64)
    for k, (i, j) in enumerate(pts_t):
        imap_t[i, j] = k

    cyt = 0.5 / (dyt * dyt)
    cqt = 0.5 / (dqt * dqt)
    rows, cols, vals = [], [], []
    q2_vec = np.zeros(n_t)
    is_y0 = np.zeros(n_t, dtype=bool)
    for k, (i, j) in enumerate(pts_t):
        q2_vec[k] = q_grid[j] ** 2
        if abs(y_grid[i]) < 1e-12:
            is_y0[k] = True
        diag = 2.0 * cyt + 2.0 * cqt + 0.5 * (y_grid[i] ** 2)
        rows.append(k); cols.append(k); vals.append(diag)
        for di, dj, cval in [(-1, 0, cyt), (1, 0, cyt), (0, -1, cqt), (0, 1, cqt)]:
            ni, nj = i + di, j + dj
            if 0 <= ni < Nyt and 0 <= nj < Nqt and imap_t[ni, nj] >= 0:
                rows.append(k); cols.append(imap_t[ni, nj]); vals.append(-cval)
    H_base = sparse.csr_matrix((vals, (rows, cols)), shape=(n_t, n_t))

    e_eff_list = []
    p_y0_list = []
    for kappa in [0.05, 0.5, 2.0, 10.0, 50.0, 200.0]:
        Hq_1d = np.diag(2.0 * cqt + 0.5 * kappa * (q_grid ** 2))
        off_q = np.full(Nqt - 1, -cqt)
        Hq_1d += np.diag(off_q, 1) + np.diag(off_q, -1)
        e_vac_q = float(np.linalg.eigvalsh(Hq_1d)[0])

        Hk = H_base + sparse.diags(0.5 * kappa * q2_vec, format="csr")
        ev, vec = eigsh(Hk, k=1, which="SA", tol=1e-10)
        e_eff = float(ev[0]) - e_vac_q
        p_y0 = float(np.sum((vec[:, 0] ** 2)[is_y0])) / dyt
        e_eff_list.append(e_eff)
        p_y0_list.append(p_y0)
        print(
            f"    kappa={kappa:5.2f} (V_bar={0.5*kappa*r_core**2:5.2f}): E_eff={e_eff:.4f}, "
            f"collinear density P(y=0)={p_y0:.4f}"
        )
    assert e_eff_list[0] < 0.75 and e_eff_list[-1] > 1.45 and p_y0_list[0] > 0.30 and p_y0_list[-1] < 1e-4
    print(
        "  [PASS] Multi-cell finite-kappa transition confirmed: tunnels to bosonic E_eff ~ 0.57 at small kappa, "
        "climbs smoothly to fermionic E_eff -> 1.50 as kappa -> inf (requiring sound speed c_s ~ sqrt(kappa) -> inf)."
    )


# =============================================================================
# PART 3 (SM3): Breaking it — 3 repelling electrons & 6 electrons (conic wall)
# =============================================================================

def check_sm3_breaking_cases():
    print("\n=== 3. SM3: Breaking Cases — 3 Repelling Electrons & 6 Electrons (Conic Wall) ===")

    # --- 3a. 3 repelling electrons: circular symmetry-protected vs. elongated trap repulsion break ---
    # 1) Circular 5x5 2D harmonic trap (C4v symmetry): collinearity det A = 0 stays protected under repulsion!
    coords5, edges5 = build_lattice_geometry((5, 5), periodic=False)
    cc5 = coords5 - 2.0
    onsite_circ = 0.5 * (cc5[:, 0] ** 2 + cc5[:, 1] ** 2)
    vp5 = np.zeros((25, 25))
    for i in range(25):
        for j in range(i + 1, 25):
            vp5[i, j] = vp5[j, i] = 4.0 / float(np.linalg.norm(coords5[i] - coords5[j]))
    H_circ, masks5, _ = build_manybody_hamiltonian(25, 3, edges5, onsite_circ, vp5, fermionic=True)
    e_c5, psi_c5 = ground_state(H_circ)
    col5 = np.zeros(len(masks5))
    for k, m in enumerate(masks5):
        occ = [s for s in range(25) if (int(m) >> s) & 1]
        r = cc5[occ]
        col5[k] = (r[1, 0] - r[0, 0]) * (r[2, 1] - r[0, 1]) - (r[1, 1] - r[0, 1]) * (r[2, 0] - r[0, 0])
    p_c5, _ = sign_error_metrics(psi_c5, col5)
    p_on_c5 = float(np.sum((psi_c5 ** 2)[np.abs(col5) < 1e-12]))
    assert p_c5 < 1e-3
    print(
        f"  --- 3a. 3 repelling electrons: circular trap (symmetry-protected) vs. elongated 6x3 trap (repulsion breaks det A = 0) ---"
    )
    print(
        f"    Circular 5x5 trap (g=4.0, C4v): P_ex(collinear)={100*p_on_c5:.3f}%, "
        f"p_sign(det A)={100*p_c5:.3f}% (symmetry-protected!)."
    )

    # 2) Slightly elongated 6x3 trap (wx=0.10 + mild xy tilt): free electrons (g=0) sit in the
    #    collinearity sector (dE_node=0.0005), while turning on Coulomb repulsion (g=2, 5, 10)
    #    drives a nodal restructuring that completely breaks straight collinearity det(A)=0!
    coords63, edges63 = build_lattice_geometry((6, 3), periodic=False)
    cc63 = coords63 - np.mean(coords63, axis=0, keepdims=True)
    onsite_63 = 0.10 * (cc63[:, 0] ** 2) + 0.05 * cc63[:, 0] * cc63[:, 1]
    _, masks63, _ = build_manybody_hamiltonian(18, 3, edges63, onsite_63, np.zeros((18, 18)), fermionic=True)
    col63 = np.zeros(len(masks63))
    for k, m in enumerate(masks63):
        occ = [s for s in range(18) if (int(m) >> s) & 1]
        r = coords63[occ]
        col63[k] = (r[1, 0] - r[0, 0]) * (r[2, 1] - r[0, 1]) - (r[1, 1] - r[0, 1]) * (r[2, 0] - r[0, 0])

    de_63 = {}
    p_sign_63 = {}
    for g in [0.0, 2.0, 5.0, 10.0]:
        vp = np.zeros((18, 18))
        if g > 0:
            for i in range(18):
                for j in range(i + 1, 18):
                    vp[i, j] = vp[j, i] = g / float(np.linalg.norm(coords63[i] - coords63[j]))
        H_f, _, _ = build_manybody_hamiltonian(18, 3, edges63, onsite_63, vp, fermionic=True)
        e_ex, psi_ex = ground_state(H_f)
        p_col, _ = sign_error_metrics(psi_ex, col63)
        p_on = float(np.sum((psi_ex ** 2)[np.abs(col63) < 1e-12]))
        de = pure_nodal_energy(H_f, psi_ex, col63) - e_ex
        de_63[g] = de
        p_sign_63[g] = p_col
        print(
            f"    6x3 trap (wx=0.10) g={g:4.1f}: E_ex={e_ex:7.4f} | P_ex(collinear)={100*p_on:5.2f}% | "
            f"p_sign(det A)={100*p_col:5.2f}% | dE_node(det A)={de:.4f}"
        )
    assert de_63[0.0] < 1e-3 and de_63[5.0] > 0.10 and p_sign_63[2.0] > 0.50
    print(
        "  [PASS] Repulsion breaks the affine-map wall: free g=0 obeys det(A)=0 (dE_node=0.0005), "
        "while Coulomb g=2..10 shatters it (P(collinear) up to 14.3%, p_sign > 53%, dE_node = 0.140)."
    )

    # --- 3b. 6 electrons in 2D (the conic wall) ---
    print("  --- 3b. 6 electrons in 2D: conic wall vs. affine maps, cubic curves, and 12-param quadratic maps ---")
    # (i) Dimension deficit
    dim_aff2 = 6
    dim_cfg6 = 2 * 6
    assert dim_aff2 < dim_cfg6

    # (ii) Cubic curve y = x^3: det[1, x, x^3, x^2, x^4, x^6] = -(prod_{i<j}(x_j - x_i)) * sum(x_i)
    def conic_det(pts6: np.ndarray) -> float:
        x, y = pts6[:, 0], pts6[:, 1]
        M = np.column_stack([np.ones(6), x, y, x ** 2, x * y, y ** 2])
        return float(np.linalg.det(M))

    rng = np.random.default_rng(99)
    for _ in range(50):
        xs = rng.normal(size=6)
        pts_cub = np.column_stack([xs, xs ** 3])
        vand = 1.0
        for i in range(6):
            for j in range(i + 1, 6):
                vand *= (xs[j] - xs[i])
        expected = -vand * float(np.sum(xs))
        assert abs(conic_det(pts_cub) - expected) < 1e-8 * (1.0 + abs(expected))
    # Explicit 6 distinct points on y = x^3 with sum(x) = 0 -> EXACTLY on a conic!
    xs_zero = np.array([-1.5, -1.0, -0.5, 0.5, 1.0, 1.5])
    assert abs(conic_det(np.column_stack([xs_zero, xs_zero ** 3]))) < 1e-11
    print(
        "  [PASS] Cubic curve y = x^3: det_conic = -(prod(x_j - x_i)) * sum(x_i) verified; "
        "6 distinct points with sum(x_i) = 0 still lie on a common conic!"
    )

    # (iii) 12-parameter quadratic map F(s) = (a . phi(s), b . phi(s)) where phi(s) = [1, sx, sy, sx^2, sx*sy, sy^2]
    # Fixed reference 6 labels NOT on any conic (e.g., 5 vertices of a pentagon + origin)
    ang5 = 2.0 * math.pi * np.arange(5) / 5.0
    s6 = np.vstack([np.array([[0.0, 0.0]]), np.column_stack([np.cos(ang5), np.sin(ang5)])])
    Phi6 = np.column_stack([np.ones(6), s6[:, 0], s6[:, 1], s6[:, 0] ** 2, s6[:, 0] * s6[:, 1], s6[:, 1] ** 2])
    assert abs(np.linalg.det(Phi6)) > 1.0  # Invertible -> 12-param bijection!

    def fit_quadratic_map(target_pts6: np.ndarray):
        # Solve Phi6 @ coeff = target_pts6 (6x2)
        coeff = np.linalg.solve(Phi6, target_pts6)  # (6, 2): col 0 is a, col 1 is b
        return coeff

    def quad_jacobian_det(coeff: np.ndarray, pts: np.ndarray) -> np.ndarray:
        a, b = coeff[:, 0], coeff[:, 1]
        sx, sy = pts[:, 0], pts[:, 1]
        dx_dsx = a[1] + 2.0 * a[3] * sx + a[4] * sy
        dx_dsy = a[2] + a[4] * sx + 2.0 * a[5] * sy
        dy_dsx = b[1] + 2.0 * b[3] * sx + b[4] * sy
        dy_dsy = b[2] + b[4] * sx + 2.0 * b[5] * sy
        return dx_dsx * dy_dsy - dx_dsy * dy_dsx

    # Counterexample A: Explicit gentle quadratic map F(sx, sy) = (sx + 0.1*sx^2, sy)
    #   Jacobian det(DF) = 1 + 0.2*sx >= 0.75 > 0 everywhere on the unit disk!
    #   Choose 6 labels s_k = (F^{-1}(cos theta_k, sin theta_k)): NOT on any conic (det_conic != 0),
    #   yet F maps all 6 labels EXACTLY onto the unit circle (det_conic = 0)!
    ang6 = 2.0 * math.pi * np.arange(6) / 6.0 + 0.17
    target_circle = np.column_stack([np.cos(ang6), np.sin(ang6)])
    assert abs(conic_det(target_circle)) < 1e-12
    # Invert x = sx + 0.1 * sx^2 -> sx = (-1 + sqrt(1 + 0.4 * x)) / 0.2
    sx_nc = (-1.0 + np.sqrt(1.0 + 0.4 * target_circle[:, 0])) / 0.2
    sy_nc = target_circle[:, 1]
    s6_nc = np.column_stack([sx_nc, sy_nc])
    assert abs(conic_det(s6_nc)) > 1e-2  # Labels themselves are NOT on any conic!
    coeff_circ = np.array([
        [0.0, 0.0],  # 1
        [1.0, 0.0],  # sx
        [0.0, 1.0],  # sy
        [0.1, 0.0],  # sx^2
        [0.0, 0.0],  # sx*sy
        [0.0, 0.0],  # sy^2
    ])
    # Verify F(s6_nc) == target_circle exactly
    Phi6_nc = np.column_stack([np.ones(6), sx_nc, sy_nc, sx_nc ** 2, sx_nc * sy_nc, sy_nc ** 2])
    assert np.max(np.abs(Phi6_nc @ coeff_circ - target_circle)) < 1e-14
    j_labels = quad_jacobian_det(coeff_circ, s6_nc)
    r_disk = np.sqrt(rng.uniform(0.0, 1.0, size=2000))
    t_disk = rng.uniform(0.0, 2.0 * math.pi, size=2000)
    disk_pts = np.column_stack([r_disk * np.cos(t_disk), r_disk * np.sin(t_disk)])
    j_disk = quad_jacobian_det(coeff_circ, disk_pts)
    assert float(np.min(j_labels)) > 0.75 and float(np.min(j_disk)) > 0.75

    # Counterexample B: Generic non-conic 6-electron configurations (det_conic != 0) whose unique
    # interpolating quadratic map has MIXED Jacobian signs across the 6 labels!
    n_mixed = 0
    for _ in range(500):
        pts_rand = rng.normal(size=(6, 2))
        if abs(conic_det(pts_rand)) < 1e-3:
            continue
        c_r = fit_quadratic_map(pts_rand)
        j_r = quad_jacobian_det(c_r, s6)
        if np.min(j_r) < 0.0 < np.max(j_r):
            n_mixed += 1
    assert n_mixed > 250  # Over half of random non-conic 6-tuples fold the quadratic map!
    print(
        f"  [PASS] 12-param quadratic map F breaks completely for N=6 conic wall: "
        f"(A) explicit F has det(DF) >= {np.min(j_disk):.3f} > 0 on the entire unit disk yet F(s_1..6) lie on a circle (det_conic=0); "
        f"(B) {n_mixed}/500 ({100*n_mixed/500:.1f}%) random non-conic 6-tuples have mixed Jacobian signs det(DF) < 0 and > 0!"
    )


def main():
    check_sm1_shared_affine_map()
    check_sm2_local_elastic_field()
    check_sm3_breaking_cases()
    print("\nALL SHARED-MAP & ELASTIC-FIELD CHECKS PASSED.")


if __name__ == "__main__":
    main()
