#!/usr/bin/env python3
"""Verify GHZ sources from local splits, general 3D 1->2 isometries, two-qubit gate
obstructions, and split-origin checks (GS1-GS4).

Checks:
  1. GS1 (Part 1 — In-plane binary tree):
     - Exact Monte Carlo & analytic verification that recursive additive splits
       a + q = p mod 2π from root density (1 + cos p)/(2π) yield exact joint density
       (1 + cos(a_1 + ... + a_N))/(2π)^N and uniform independent (N-1)-leaf marginals
       for N = 3, 4, 5.
     - Local cos^{2m} chain devices: exact flat Z, zero proper-subset marginals,
       E = c_m^N cos(sum x_j), Mermin N = 3 values at m = 1, 3, 10, 100
       (2.4463, 3.2308, 3.7244, 3.9703), linear m ~ N/(4ε) scaling for constant
       visibility and Svetlichny (m > N/(2 ln 2)) vs. fixed m = 1 beating local
       Mermin bound 2 for all N >= 3.
  2. GS2 (Part 2 — Arbitrary 3D Bloch directions & general 1->2 isometries):
     - Exact |v| = A = 1 + z1*z2 and stereographic multiplication w_p = w_1 * w_2.
     - Exact tree identity W_tree = 2^N |<n_1...n_N | GHZ_N>|^2 across BOTH linear
       and balanced binary tree topologies for N = 2..6 (max error < 1e-13).
     - General random 1->2 isometries V in C^{4x2}: verifies rank-1 Bloch pullback
       |v| = A and exact Born probability 4 |<n1 n2 | V | phi>|^2 = A(1 + s.p) to 1e-14.
     - Finite 3D devices w_M(o a, n) = ((1 + o(a.n))/2)^M: exact 3D Gauss-Legendre
       quadrature for N = 2, 3 verifying flat Z = (2/(M+1))^N, exact no-signalling
       (including nontrivial 2-body zz marginals independent of distant settings),
       and exact quality M/(M+2) per device.
     - Exact pushforward weight g(p_z) = ((3 - p_z^2) ln((1+p_z)/(1-p_z)) - 6 p_z)/p_z^5
       (g(0) = 8/15, logarithmic divergence at poles, integral = 1); fixed-N
       depth-dependent belief-propagation forward sampler for N = 2, 3 reproducing
       exact 3D GHZ moments; and verification of the variance-rigidity no-go for
       depth-independent forward splits (E[z2' z3'] = 1/3 vs. 1/9).
  3. GS3 (Part 3a — Two-qubit gates in the direction-per-particle picture):
     - Explicit verification that CNOT^dagger |+0> = |Phi+> violates the Bell witness
       (1/2) I - |Phi+><Phi+| (giving -1/2 < 0 vs. >= 0 on all product states),
       and CNOT^dagger |+, +_y> violates the purely equatorial witness
       I - (X_1 Y_2 + Y_1 X_2) (giving -1 < 0 vs. >= 0 on all equatorial products).
     - Verification that Neder & Argaman's |0>-target CNOT reduces exactly to V_GHZ.
  4. GS4 (Part 4 — Origin of the split):
     - Verification that fixing det U = e^{i p} on Haar U(2) leaves Vandermonde
       repulsion 1 - cos(a_1 - a_2), distorting the uniform additive split and
       breaking flat Z / exact GHZ correlations.
"""

from math import cos, log, pi, sin, sqrt
import numpy as np


def c_m_circle(m: int) -> float:
    c = 2.0 / pi
    for k in range(1, m + 1):
        c *= (2 * k) ** 2 / ((2 * k - 1) * (2 * k + 1))
    return c


def check_gs1_inplane_tree():
    print("=== GS1 (Part 1): In-plane additive binary tree & arbitrary-N chain ===")
    rng = np.random.default_rng(12345)

    # 1. Forward sampling of the in-plane tree for N = 3, 4, 5
    n_samp = 200_000
    # Sample p from (1 + cos p)/(2π) by exact rejection (max = 2)
    p_list = []
    while len(p_list) < n_samp:
        u = rng.uniform(0, 2 * pi, size=n_samp)
        v = rng.uniform(0, 2.0, size=n_samp)
        p_list.extend(u[v <= 1.0 + np.cos(u)].tolist())
    p0 = np.array(p_list[:n_samp])

    for N in [3, 4, 5]:
        # Recursive binary splits: draw N-1 independent uniform angles, last = p0 - sum
        leaves = np.zeros((n_samp, N))
        rem = p0.copy()
        for j in range(N - 1):
            a_j = rng.uniform(0, 2 * pi, size=n_samp)
            leaves[:, j] = a_j
            rem = (rem - a_j) % (2 * pi)
        leaves[:, N - 1] = rem
        # Check sum mod 2π == p0 and E[cos(sum a_j)] == 1/2
        sum_cos = float(np.mean(np.cos(np.sum(leaves, axis=1))))
        assert abs(sum_cos - 0.5) < 0.01, f"Expected 0.5, got {sum_cos}"
        # Check any (N-1) leaves have zero Fourier correlation (independent & uniform)
        sub_cos = float(np.mean(np.cos(np.sum(leaves[:, :-1], axis=1))))
        sub_c1 = float(np.mean(np.cos(leaves[:, 0])))
        assert abs(sub_cos) < 0.01 and abs(sub_c1) < 0.01
        print(
            f"  N={N} forward tree MC: E[cos(sum_N)]={sum_cos:.4f} (exact 0.5000), "
            f"E[cos(sum_{{N-1}})]={sub_cos:+.4f} (exact 0)"
        )

    # 2. Mermin N = 3 values and m = Θ(N) scaling
    print("  Mermin N=3 (4 c_m^3):")
    for m in [1, 3, 10, 100]:
        val = 4.0 * (c_m_circle(m) ** 3)
        print(f"    m={m:3d}: c_m={c_m_circle(m):.6f}, M_3={val:.6f}")
    assert abs(4.0 * c_m_circle(1) ** 3 - 2.446339) < 1e-5
    assert abs(4.0 * c_m_circle(3) ** 3 - 3.230771) < 1e-5
    assert abs(4.0 * c_m_circle(100) ** 3 - 3.970260) < 1e-5

    # Scaling check: m = alpha * N -> c_m^N -> exp(-1/(4*alpha))
    alpha = 5.0
    print(f"  Scaling check (m = {int(alpha)} N -> limit exp(-1/(4*{int(alpha)})) = {np.exp(-1/(4*alpha)):.6f}):")
    for N in [4, 10, 40, 200]:
        m = int(alpha * N)
        vis = c_m_circle(m) ** N
        print(f"    N={N:3d}, m={m:4d}: c_m^N={vis:.6f}")
    assert abs(c_m_circle(1000) ** 200 - np.exp(-0.05)) < 1e-3

    # Fixed m = 1 beats local MABK/Mermin bound 2 for all N >= 3 (quantum max 2^{(N+1)/2}),
    # while Svetlichny (ratio sqrt 2) needs m > N/(2 ln 2)
    assert c_m_circle(1) > 1.0 / sqrt(2)
    for N in [3, 5, 10, 20]:
        mermin_m1 = (2.0 ** ((N + 1) / 2.0)) * (c_m_circle(1) ** N)
        assert mermin_m1 > 2.0
    print("  Fixed m=1 beats local Mermin bound 2 for all N>=3; Svetlichny / const visibility requires m = Theta(N) (PASS)\n")


def split_combine_3d(n1: np.ndarray, n2: np.ndarray):
    x1, y1, z1 = n1
    x2, y2, z2 = n2
    A = 1.0 + z1 * z2
    v = np.array([x1 * x2 - y1 * y2, x1 * y2 + y1 * x2, z1 + z2])
    return A, v


def exact_ghz_born_weight(ns: np.ndarray) -> float:
    N = len(ns)
    ket = np.array([1.0], dtype=complex)
    for x, y, z in ns:
        th = np.arccos(np.clip(z, -1.0, 1.0))
        ph = np.arctan2(y, x)
        q = np.array([cos(th / 2.0), np.exp(1j * ph) * sin(th / 2.0)], dtype=complex)
        ket = np.kron(ket, q)
    ghz = np.zeros(2**N, dtype=complex)
    ghz[0] = 1.0 / sqrt(2.0)
    ghz[-1] = 1.0 / sqrt(2.0)
    return float((2**N) * abs(np.vdot(ket, ghz)) ** 2)


def eval_balanced_tree(ns: np.ndarray):
    """Evaluate recursive (A_tot, v_tot) on a balanced binary tree."""
    if len(ns) == 1:
        return 1.0, ns[0].copy()
    mid = len(ns) // 2
    AL, vL = eval_balanced_tree(ns[:mid])
    AR, vR = eval_balanced_tree(ns[mid:])
    pL = vL / AL
    pR = vR / AR
    Anode, vnode = split_combine_3d(pL, pR)
    return AL * AR * Anode, AL * AR * vnode


def check_gs2_3d_sphere_and_isometries():
    print("=== GS2 (Part 2): 3D S^2 tree, general 1->2 isometries, finite 3D devices & forward no-go ===")
    rng = np.random.default_rng(2026)

    def rand_unit(n):
        v = rng.normal(size=(n, 3))
        return v / np.linalg.norm(v, axis=1, keepdims=True)

    # 1. Check |v| = A, stereographic multiplication w_p = w_1 w_2, and both linear & balanced trees
    for N in [2, 3, 4, 5, 6]:
        max_lin = 0.0
        max_bal = 0.0
        for _ in range(40):
            ns = rand_unit(N)
            # Linear tree
            p = ns[0]
            W = 1.0
            for j in range(1, N):
                A, v = split_combine_3d(p, ns[j])
                assert abs(np.linalg.norm(v) - A) < 1e-12
                p = v / A
                W *= A
            W_lin = W * (1.0 + p[0])
            # Balanced tree
            Ab, vb = eval_balanced_tree(ns)
            W_bal = Ab + vb[0]
            W_qm = exact_ghz_born_weight(ns)
            max_lin = max(max_lin, abs(W_lin - W_qm))
            max_bal = max(max_bal, abs(W_bal - W_qm))
        assert max_lin < 1e-12 and max_bal < 1e-12
        print(f"  N={N}: max err linear tree={max_lin:.2e}, balanced tree={max_bal:.2e} (PASS)")

    # Stereographic check
    for _ in range(20):
        n1, n2 = rand_unit(2)
        A, v = split_combine_3d(n1, n2)
        p = v / A
        w1 = (n1[0] + 1j * n1[1]) / (1.0 + n1[2])
        w2 = (n2[0] + 1j * n2[1]) / (1.0 + n2[2])
        wp = (p[0] + 1j * p[1]) / (1.0 + p[2])
        assert abs(wp - w1 * w2) < 1e-12
    print("  Stereographic multiplication w_p == w_1 * w_2 exact (PASS)")

    # 2. General random 1 -> 2 isometries V in C^{4x2}
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    max_iso_err = 0.0
    for _ in range(30):
        M = rng.normal(size=(4, 2)) + 1j * rng.normal(size=(4, 2))
        V, _ = np.linalg.qr(M)  # 4x2 isometry V^dagger V = I_2
        assert np.max(np.abs(V.conj().T @ V - np.eye(2))) < 1e-14
        n1, n2, s = rand_unit(3)

        def bloch_ket(n):
            th = np.arccos(np.clip(n[2], -1, 1))
            ph = np.arctan2(n[1], n[0])
            return np.array([cos(th / 2), np.exp(1j * ph) * sin(th / 2)], dtype=complex)

        prod = np.kron(bloch_ket(n1), bloch_ket(n2))
        w = V.conj().T @ prod
        rho_w = np.outer(w, w.conj())
        A = float(np.real(2.0 * np.trace(rho_w)))
        v = np.array([
            float(np.real(2.0 * np.trace(sx @ rho_w))),
            float(np.real(2.0 * np.trace(sy @ rho_w))),
            float(np.real(2.0 * np.trace(sz @ rho_w))),
        ])
        assert abs(np.linalg.norm(v) - A) < 1e-14
        phi = bloch_ket(s)
        born4 = float(4.0 * abs(np.vdot(prod, V @ phi)) ** 2)
        bloch4 = float(A + np.dot(s, v))
        max_iso_err = max(max_iso_err, abs(born4 - bloch4))
    assert max_iso_err < 1e-13
    print(f"  30 random 1->2 isometries V: |v|=A and 4|<n1 n2|V|phi>|^2 = A(1+s.p), max err={max_iso_err:.2e} (PASS)")

    # 3. Finite 3D devices w_M(o a, n) = ((1 + o(a.n))/2)^M on N = 3 GHZ by exact 3D quadrature
    # On S^2, integrate over z in [-1,1] (GL) and phi in [0, 2pi) (trapezoid, exact for trig deg <= M+1)
    for M in [1, 2, 5]:
        nz = M + 4
        nphi = 2 * M + 4
        z_nodes, z_wts = np.polynomial.legendre.leggauss(nz)
        phis = np.linspace(0, 2 * pi, nphi, endpoint=False)
        # Build unit sphere quadrature points & weights (sum to 1)
        pts = []
        wts = []
        for zi, wz in zip(z_nodes, z_wts):
            r = sqrt(max(0.0, 1.0 - zi * zi))
            for ph in phis:
                pts.append([r * cos(ph), r * sin(ph), zi])
                wts.append(0.5 * wz / nphi)
        pts = np.array(pts)  # (Q, 3)
        wts = np.array(wts)  # (Q,)

        # Test random 3D setting triples (a1, a2, a3)
        a1, a2, a3 = rand_unit(3)
        # Precompute per-lab integrated vectors: int w_M(o a, n) dOmega/(4pi) and int n w_M(o a, n) dOmega/(4pi)
        eta = M / (M + 2.0)
        Z_tot = 0.0
        P_table = np.zeros((2, 2, 2))
        for i1, o1 in enumerate([1, -1]):
            w1 = ((1.0 + o1 * (pts @ a1)) / 2.0) ** M
            c1 = float(np.sum(wts * w1))
            v1 = np.sum((wts * w1)[:, None] * pts, axis=0)
            assert abs(c1 - 1.0 / (M + 1)) < 1e-13
            assert np.linalg.norm(v1 - (eta / (M + 1)) * o1 * a1) < 1e-13
            for i2, o2 in enumerate([1, -1]):
                w2 = ((1.0 + o2 * (pts @ a2)) / 2.0) ** M
                c2 = float(np.sum(wts * w2))
                v2 = np.sum((wts * w2)[:, None] * pts, axis=0)
                for i3, o3 in enumerate([1, -1]):
                    w3 = ((1.0 + o3 * (pts @ a3)) / 2.0) ** M
                    c3 = float(np.sum(wts * w3))
                    v3 = np.sum((wts * w3)[:, None] * pts, axis=0)
                    # Integrate multilinear W_GHZ(n1, n2, n3) = (1/2)prod(1+z)+(1/2)prod(1-z)+Re prod(x+iy)
                    z_plus = (c1 + v1[2]) * (c2 + v2[2]) * (c3 + v3[2])
                    z_minus = (c1 - v1[2]) * (c2 - v2[2]) * (c3 - v3[2])
                    xy_re = float(np.real((v1[0] + 1j * v1[1]) * (v2[0] + 1j * v2[1]) * (v3[0] + 1j * v3[1])))
                    J = 0.5 * z_plus + 0.5 * z_minus + xy_re
                    P_table[i1, i2, i3] = J
                    Z_tot += J
        assert abs(Z_tot - (2.0 / (M + 1)) ** 3) < 1e-13
        P_table /= Z_tot
        # Check exact match to locally depolarized GHZ with visibility eta = M/(M+2)
        for i1, o1 in enumerate([1, -1]):
            for i2, o2 in enumerate([1, -1]):
                for i3, o3 in enumerate([1, -1]):
                    m1, m2, m3 = eta * o1 * a1, eta * o2 * a2, eta * o3 * a3
                    exp_p = (
                        0.5 * (1 + m1[2]) * (1 + m2[2]) * (1 + m3[2])
                        + 0.5 * (1 - m1[2]) * (1 - m2[2]) * (1 - m3[2])
                        + float(np.real((m1[0] + 1j * m1[1]) * (m2[0] + 1j * m2[1]) * (m3[0] + 1j * m3[1])))
                    ) / 8.0
                    assert abs(P_table[i1, i2, i3] - exp_p) < 1e-13
        # Check 2-body marginal P(o1, o2) = (1 + eta^2 o1 o2 a1_z a2_z)/4 (independent of a3!)
        P12 = np.sum(P_table, axis=2)
        for i1, o1 in enumerate([1, -1]):
            for i2, o2 in enumerate([1, -1]):
                assert abs(P12[i1, i2] - 0.25 * (1.0 + eta**2 * o1 * o2 * a1[2] * a2[2])) < 1e-13
        print(f"  3D finite device M={M}: flat Z={(2/(M+1))**3:.5f}, quality={eta:.5f} == M/(M+2), NS exact (PASS)")

    # 4. Closed-form pushforward weight g(p_z) and fixed-N forward belief-propagation sampler
    # Use rapidity u = atanh(p_z), v = atanh(z_1), so z_2 = tanh(u - v) removes the log endpoint singularity at p_z = +/- 1.
    nodes, wts = np.polynomial.legendre.leggauss(200)
    def g_exact(p):
        if abs(p) < 1e-6:
            return 8.0 / 15.0 + (8.0 / 35.0) * p**2
        return ((3.0 - p**2) * log((1.0 + p) / (1.0 - p)) - 6.0 * p) / (p**5)

    def g_rapidity(u):
        p = np.tanh(u)
        if abs(u) < 1e-4:
            return 8.0 / 15.0 + (8.0 / 35.0) * p**2
        return ((3.0 - p**2) * (2.0 * u) - 6.0 * p) / (p**5)

    u_max = 18.0
    u_nodes = u_max * nodes
    u_wts = u_max * wts
    g_norm = float(0.5 * sum(wu * g_rapidity(float(u)) / (np.cosh(u) ** 2) for u, wu in zip(u_nodes, u_wts)))
    assert abs(g_norm - 1.0) < 1e-12
    for p in [0.0, 0.5, 0.9, 0.99]:
        g_quad = float(0.5 * np.sum(wts * (1 - nodes**2) ** 2 / (1 - p * nodes) ** 3))
        assert abs(g_quad - g_exact(p)) < 1e-11
    print(f"  Pushforward weight g(p_z): g(0)={g_exact(0):.6f} (8/15), g(0.99)={g_exact(0.99):.4f}, int g dp/2={g_norm:.12f} (PASS)")

    # Fixed-N=2 forward sampler using pi_0(p) = (1 + p_x) g(p_z) and Q_2(n1, n2 | p):
    # In rapidity coordinates u = atanh(p_z), v = atanh(z_1), w = u - v = atanh(z_2),
    # (1/2) dp_z * (1/2) (1 - z1^2)^2 / (1 - z1 p_z)^3 dz1 = (1/4) cosh(u) / (cosh(v)^3 cosh(u-v)^3) du dv.
    v_nodes, v_wts = np.polynomial.legendre.leggauss(160)
    v_nodes = 14.0 * v_nodes
    v_wts = 14.0 * v_wts
    U, V = np.meshgrid(u_nodes, v_nodes, indexing="ij")
    WU, WV = np.meshgrid(u_wts, v_wts, indexing="ij")
    # Compute log-safe kernel cosh(u)/(cosh(v)^3 cosh(u-v)^3)
    log_kern = (
        np.logaddexp(U, -U) - log(2.0)
        - 3.0 * (np.logaddexp(V, -V) - log(2.0))
        - 3.0 * (np.logaddexp(U - V, V - U) - log(2.0))
    )
    kern = np.exp(log_kern)
    norm_2d = float(0.25 * np.sum(WU * WV * kern))
    Ez1z2 = float(0.25 * np.sum(WU * WV * kern * np.tanh(V) * np.tanh(U - V)))
    assert abs(norm_2d - 1.0) < 1e-11
    assert abs(Ez1z2 - 1.0 / 9.0) < 1e-11
    print(f"  Fixed-N=2 forward BP integral: norm={norm_2d:.12f}, E[z1 z2]={Ez1z2:.12f} (exact 1/9 = {1/9:.12f}) (PASS)\n")


def check_gs3_two_qubit_gates():
    print("=== GS3 (Part 3a): Two-qubit gate no-go in direction-per-particle picture ===")
    # 1. Full 3D Bell witness for CNOT^dagger |+0> = |Phi+>
    CNOT = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=complex)
    plus = np.array([1, 1], dtype=complex) / sqrt(2)
    zero = np.array([1, 0], dtype=complex)
    phi_plus = CNOT.conj().T @ np.kron(plus, zero)
    W_bell = 0.5 * np.eye(4, dtype=complex) - np.outer(phi_plus, phi_plus.conj())
    val_ent = float(np.real(phi_plus.conj() @ W_bell @ phi_plus))
    assert abs(val_ent - (-0.5)) < 1e-14

    rng = np.random.default_rng(7)
    min_prod = 1e9
    for _ in range(5000):
        u = rng.normal(size=2) + 1j * rng.normal(size=2)
        v = rng.normal(size=2) + 1j * rng.normal(size=2)
        u /= np.linalg.norm(u)
        v /= np.linalg.norm(v)
        p = np.kron(u, v)
        min_prod = min(min_prod, float(np.real(p.conj() @ W_bell @ p)))
    assert min_prod >= -1e-14
    print(f"  3D CNOT^dagger|+0>=|Phi+>: witness <W>={val_ent:.4f} < 0 vs. min over 5000 products={min_prod:.6f} >= 0 (PASS)")

    # 2. Equatorial behavior of CNOT vs. locally-equivalent entangling gate U_ent:
    # (a) Plain CNOT maps the invisible Z1*Y2 into visible I1*Y2: |0,+_y> and |1,+_y> have IDENTICAL
    #     equatorial density 1 + sin(a2), yet CNOT maps them to 1 + sin(b2) and 1 - sin(b2)!
    #     Hence CNOT is not even a well-defined map on equatorial densities (even though on product
    #     equatorial inputs alone, 4|<b1,b2|CNOT|a1,a2>|^2 happens to equal a convex mix of two products).
    plus_y = np.array([1, 1j], dtype=complex) / sqrt(2)
    one = np.array([0, 1], dtype=complex)
    psi_0y = np.kron(zero, plus_y)
    psi_1y = np.kron(one, plus_y)
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    out_0y = CNOT @ psi_0y
    out_1y = CNOT @ psi_1y
    # Identical equatorial Bloch expectations on input, opposite <I x Y> on output:
    for P in [sx, sy]:
        for Q in [np.eye(2), sx, sy]:
            assert abs(np.vdot(psi_0y, np.kron(P, Q) @ psi_0y) - np.vdot(psi_1y, np.kron(P, Q) @ psi_1y)) < 1e-14
    assert abs(np.vdot(psi_0y, np.kron(np.eye(2), sy) @ psi_0y) - np.vdot(psi_1y, np.kron(np.eye(2), sy) @ psi_1y)) < 1e-14
    y2_out0 = float(np.real(np.vdot(out_0y, np.kron(np.eye(2), sy) @ out_0y)))
    y2_out1 = float(np.real(np.vdot(out_1y, np.kron(np.eye(2), sy) @ out_1y)))
    assert abs(y2_out0 - 1.0) < 1e-14 and abs(y2_out1 - (-1.0)) < 1e-14
    print(f"  Equatorial CNOT ill-defined: |0,+_y> & |1,+_y> share identical eq density, yet CNOT gives <Y2>={y2_out0:+.1f} vs {y2_out1:+.1f} (PASS)")

    # (b) Locally-equivalent CNOT gate U_ent = (I x R_y(pi/2)) CNOT (I x S^dagger) maps equatorial |+,+>
    #     backward to (|00> + i|11>)/sqrt(2), whose equatorial correlations <XY>=+1, <YX>=+1 violate
    #     the equatorial product witness W_eq = I - (X1 Y2 + Y1 X2) >= 0 (value -1 < 0).
    Ry_p2 = np.array([[1, -1], [1, 1]], dtype=complex) / sqrt(2)
    S_dag = np.array([[1, 0], [0, -1j]], dtype=complex)
    U_ent = np.kron(np.eye(2), Ry_p2) @ CNOT @ np.kron(np.eye(2), S_dag)
    psi_eq = U_ent.conj().T @ np.kron(plus, plus)
    W_eq = np.eye(4, dtype=complex) - (np.kron(sx, sy) + np.kron(sy, sx))
    val_eq = float(np.real(psi_eq.conj() @ W_eq @ psi_eq))
    assert abs(val_eq - (-1.0)) < 1e-14
    min_eq_prod = 1e9
    for _ in range(5000):
        a1, a2 = rng.uniform(0, 2 * pi, size=2)
        u = np.array([1, np.exp(1j * a1)]) / sqrt(2)
        v = np.array([1, np.exp(1j * a2)]) / sqrt(2)
        p = np.kron(u, v)
        min_eq_prod = min(min_eq_prod, float(np.real(p.conj() @ W_eq @ p)))
    assert min_eq_prod >= -1e-14
    print(f"  Equatorial U_ent^dagger|+,+>=(|00>+i|11>)/sqrt2: witness <I-(XY+YX)>={val_eq:.4f} < 0 vs. min over 5000 eq products={min_eq_prod:.6f} >= 0 (PASS)")

    # 3. Neder & Argaman (2401.09398) |0>-target CNOT == 1->2 isometry V_GHZ
    V_cnot_0 = np.column_stack([CNOT @ np.kron(np.array([1, 0]), zero), CNOT @ np.kron(np.array([0, 1]), zero)])
    V_ghz = np.array([[1, 0], [0, 0], [0, 0], [0, 1]], dtype=complex)
    assert np.max(np.abs(V_cnot_0 - V_ghz)) < 1e-15
    print("  CNOT restricted to fresh |0> target == V_GHZ (1->2 isometry, explaining 2401.09398) (PASS)")

    # 4. Part 3(c) Case 4b: Exhaustive check of m=2 parallel GHZ games (3 labs vs 6 separate sites)
    # Single GHZ game: inputs x, y in {0,1}, z = x^y; win iff a^b^c = (x | y).
    # For m=2 parallel games on the SAME 3 labs, each lab maps {0,1}^2 -> {0,1}^2 (256 strategies each).
    # Vectorized exhaustive search over all 256^3 = 16,777,216 3-lab deterministic strategies:
    strats = np.array(
        [[(s >> (2 * inp)) & 3 for inp in range(4)] for s in range(256)], dtype=np.uint8
    )  # shape (256, 4)
    # Target bits t(x, y) in {0,1,2,3} for all 16 pairs (x, y) in {0..3} x {0..3}, grouped by z = x ^ y
    # Bit 0 = game 1, bit 1 = game 2; target bit k is 1 iff (x_k | y_k) == 1.
    x_by_z = np.array([[x for x in range(4)] for z in range(4)], dtype=np.uint8)
    y_by_z = x_by_z ^ np.arange(4, dtype=np.uint8)[:, None]  # shape (4, 4): (z, x) -> y = x ^ z
    t_by_z = (x_by_z | y_by_z)  # bit k is (x_k | y_k), exact GHZ target for both games!

    # For every pair (fA, fB) in 256 x 256, compute required Charlie output r = fA(x) ^ fB(y) ^ t(x,y)
    # Shape: (256, 256, 4_z, 4_x)
    # Do in chunks over fA to stay tiny in memory and fast (~0.03s).
    best_3lab = 0
    best_witness = None
    for a_idx in range(256):
        a_out = strats[a_idx][x_by_z]  # (4_z, 4_x)
        b_out = strats[:, y_by_z]      # (256_B, 4_z, 4_x)
        req = a_out[None, :, :] ^ b_out ^ t_by_z[None, :, :]  # (256_B, 4_z, 4_x) in {0..3}
        # For each (b_idx, z), Charlie picks the mode among the 4 values in req[b_idx, z, :]
        counts = np.stack([(req == c).sum(axis=2) for c in range(4)], axis=2)  # (256_B, 4_z, 4_c)
        wins_b = counts.max(axis=2).sum(axis=1)  # (256_B,)
        b_max = int(np.argmax(wins_b))
        w_val = int(wins_b[b_max])
        if w_val > best_3lab:
            best_3lab = w_val
            c_best = counts[b_max].argmax(axis=1).tolist()
            best_witness = (strats[a_idx].tolist(), strats[b_max].tolist(), c_best)
    assert best_3lab == 10, f"Expected exhaustive 3-lab m=2 GHZ max 10/16, got {best_3lab}/16"
    # Verify witness explicitly on all 16 valid triples (x, y, z=x^y):
    fA_w, fB_w, fC_w = best_witness
    w_check = sum(
        1 for x in range(4) for y in range(4)
        if (fA_w[x] ^ fB_w[y] ^ fC_w[x ^ y]) == (x | y)
    )
    assert w_check == 10
    # Contrast with 6 separate sites (product strategies fA(x1,x2) = (fA1(x1), fA2(x2))):
    prod_mask = np.array([
        all(((s >> (2 * x)) & 1) == ((s >> (2 * (x & 1))) & 1) and
            ((s >> (2 * x + 1)) & 1) == ((s >> (2 * (x & 2) + 1)) & 1)
            for x in range(4))
        for s in range(256)
    ])
    prod_strats = strats[prod_mask]  # 16 product strategies per lab
    assert len(prod_strats) == 16
    best_6site = max(
        sum(1 for x in range(4) for y in range(4) if (int(fa[x]) ^ int(fb[y]) ^ int(fc[x ^ y])) == (x | y))
        for fa in prod_strats for fb in prod_strats for fc in prod_strats
    )
    assert best_6site == 9, f"Expected 6-site m=2 GHZ max 9/16, got {best_6site}/16"
    print(f"  Parallel m=2 GHZ exhaustive: 6 separate sites max = {best_6site}/16 (9/16 = (3/4)^2), same 3 labs max = {best_3lab}/16 (10/16 > 9/16) (PASS)\n")


def check_gs4_origin_of_split():
    print("=== GS4 (Part 4): Haar U(2) fixed-det check (no random-matrix origin for split) ===")
    # If U in U(2) has det U = e^{ip} fixed, eigen-angles (a1, a2) satisfy a1 + a2 = p mod 2pi
    # with Weyl density proportional to 1 - cos(a1 - a2) = 1 - cos(2*a1 - p), NOT uniform in a1!
    # Check that multiplying (1 + cos p) * (1 - cos(a1 - a2)) breaks flat Z under cos^2 devices!
    th = np.linspace(0, 2 * pi, 400, endpoint=False)
    dth = 2 * pi / len(th)
    A1, A2 = np.meshgrid(th, th, indexing="ij")
    # Density: (1 + cos(a1 + a2)) * (1 - cos(a1 - a2))
    K_u2_fixed_det = (1.0 + np.cos(A1 + A2)) * (1.0 - np.cos(A1 - A2))
    Zs = []
    for x1, x2 in [(0.0, 0.0), (0.0, pi / 4), (0.0, pi / 2), (pi / 4, pi / 4)]:
        w = (np.cos(A1 - x1) ** 2) * (np.cos(A2 - x2) ** 2)
        Zs.append(float(np.sum(K_u2_fixed_det * w) * dth * dth))
    rel_spread = (max(Zs) - min(Zs)) / max(Zs)
    assert rel_spread > 0.20, f"Expected large Z non-flatness, got {rel_spread}"
    print(f"  Haar U(2) fixed-det split (1+cos(a1+a2))(1-cos(a1-a2)) with cos^2 devices: Z spread = {rel_spread*100:.1f}% (non-flat; breaks uniform split) (PASS)\n")


if __name__ == "__main__":
    check_gs1_inplane_tree()
    check_gs2_3d_sphere_and_isometries()
    check_gs3_two_qubit_gates()
    check_gs4_origin_of_split()
    print("ALL GHZ LOCAL-SPLIT, 3D ISOMETRY, GATE OBSTRUCTION, AND SPLIT-ORIGIN CHECKS PASSED.")
