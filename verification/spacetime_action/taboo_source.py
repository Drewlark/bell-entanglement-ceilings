"""
Hard-exclusion taboo source for 1 + cos(Delta) (H1-H5).

Tests a positive-weight local walk on the N-cycle (steps 0, +/-1) with the
antipode Delta = pi forbidden, counting surviving histories with T steps
before and T steps after the mid-time record:

1. H1: Exact T -> infinity limit 1 + cos(Delta) for every even N >= 4,
   eigenbasis sin(pi m j / N), even-mode cancellation, and rate |lam_3/lam_1|^T.
2. H2: Finite T and soft exclusion (antipode weight alpha in (0, 1)):
   S, Delta Z = 1 - Z_min/Z_max (all-angle & 4-angle shared), same-angle excess
   delta_eq, smallest eigenvalue mu_min(K), and the (S, Delta Z) relation.
3. H3: Perturbations — longer steps jumping the antipode, simultaneous vs.
   alternating independent steps, wider forbidden zones, and unequal times
   (including past-only T_+ = 0 giving S = 4(sqrt(2) - 1) < 2).
4. H4: Sphere S^2 (point exclusion vs. polar cap), SO(3)/S^3 codimension-1
   equator, and three-party extensions (collective sum-angle, pairwise hexagon,
   and codimension-2 point-deleted torus).
5. H5: Exact one-sided (past-only) check for mid-time record locality.
"""

import math
import numpy as np
from scipy.linalg import eigh
from scipy.sparse import lil_matrix
from scipy.sparse.linalg import eigsh


# ---------------------------------------------------------------------------
# Core helpers: N-cycle indexing & Bell observables
# ---------------------------------------------------------------------------

def cycle_metrics(W_cycle):
    """
    Given non-negative weights W_cycle[k] for Delta_k = 2*pi*k/N (k = 0..N-1,
    N even, antipode at k = N//2), compute:
      - S (canonical CHSH at Delta = pi/4, 3*pi/4 when 8 | N, else None)
      - Z_all: array of Z(k) = W(k) + W((k + N//2) % N), normalized to mean 1
      - dZ_all = 1 - Z_min / Z_max over all k
      - dZ_4   = 1 - Z_min / Z_max over the 4 shared angles {0, pi/4, pi/2, 3*pi/4}
      - delta_eq = (Z(0) - mean(Z_4)) / mean(Z_4) (same-angle excess in 4-angle test)
      - mu_min = smallest eigenvalue of the circulant kernel K(x, y) = W(x - y) / mean(W)
    """
    W = np.asarray(W_cycle, dtype=float)
    N = len(W)
    assert N % 2 == 0
    half = N // 2
    W_norm = W / np.mean(W)

    # Circulant eigenvalues of normalized K(x, y) = W_norm[(x - y) % N] / N
    # (so top eigenvalue = 1, and 1 + cos(Delta) has eigenvalues 1, 1/2, 1/2, 0, ...).
    eigs = np.fft.fft(W_norm) / N
    assert np.max(np.abs(eigs.imag)) < 1e-10
    mu_min = float(np.min(eigs.real))

    Z_raw = W_norm + np.roll(W_norm, half)
    Z_all = Z_raw / np.mean(Z_raw)
    dZ_all = float(1.0 - np.min(Z_all) / np.max(Z_all))

    E_all = np.where(Z_raw > 0, (W_norm - np.roll(W_norm, half)) / Z_raw, 0.0)

    S = None
    dZ_4 = None
    delta_eq = None
    if N % 8 == 0:
        q = N // 8  # pi/4
        S = float(3.0 * E_all[q] - E_all[3 * q])
        # Shared 4-angle set {0, pi/4, pi/2, 3*pi/4}:
        # Pairwise differences mod N:
        # 4 pairs with Delta = 0, 6 with +-pi/4, 4 with +-pi/2, 2 with +-3*pi/4
        # Wait: exact 4x4 matrix of Z(x - y) for x, y in {0, q, 2q, 3q}
        ang4 = [0, q, 2 * q, 3 * q]
        Z4_mat = np.array([[Z_all[(x - y) % N] for y in ang4] for x in ang4])
        dZ_4 = float(1.0 - np.min(Z4_mat) / np.max(Z4_mat))
        # P(x = y) = sum_x Z(0) / sum_{x,y} Z(x - y); excess over 1/4:
        p_eq = (4.0 * Z_all[0]) / np.sum(Z4_mat)
        delta_eq = float((p_eq - 0.25) / 0.25)

    return {
        "S": S,
        "dZ_all": dZ_all,
        "dZ_4": dZ_4,
        "delta_eq": delta_eq,
        "mu_min": mu_min,
        "E": E_all,
        "Z": Z_all,
        "W_norm": W_norm,
    }


def path_to_cycle(w_path):
    """
    Map path weights w_path[0..N-2] (representing j = 1..N-1 with
    Delta(j) = 2*pi*j/N - pi) to cycle array W_cycle[0..N-1] indexed by
    k = 0..N-1 with Delta_k = 2*pi*k/N (so k = N//2 is antipode = 0,
    and j = (k + N//2) % N for k != N//2).
    """
    N = len(w_path) + 1
    half = N // 2
    W = np.zeros(N, dtype=float)
    for j in range(1, N):
        k = (j - half) % N
        W[k] = w_path[j - 1]
    return W


def build_path_A(N):
    """(N-1) x (N-1) transfer matrix for steps 0, +/-1 on path P_{N-1}."""
    m = N - 1
    A = np.zeros((m, m), dtype=float)
    for i in range(m):
        A[i, i] = 1.0
        if i > 0:
            A[i, i - 1] = 1.0
        if i + 1 < m:
            A[i, i + 1] = 1.0
    return A


# ---------------------------------------------------------------------------
# 1. H1: Exact T -> infinity limit & convergence rate
# ---------------------------------------------------------------------------

def check_h1():
    print("=== 1. H1: Exact T -> infinity Limit 1 + cos(Delta) & Convergence Rate ===")
    for N in [4, 6, 8, 12, 16, 32]:
        A = build_path_A(N)
        m = N - 1
        js = np.arange(1, N)
        # Verify exact orthonormal eigenbasis
        V = np.zeros((m, m))
        lams = np.zeros(m)
        for idx in range(1, N):
            v = math.sqrt(2.0 / N) * np.sin(math.pi * idx * js / N)
            lam = 1.0 + 2.0 * math.cos(math.pi * idx / N)
            assert np.max(np.abs(A @ v - lam * v)) < 1e-13
            V[:, idx - 1] = v
            lams[idx - 1] = lam
            if idx % 2 == 0:
                assert abs(np.sum(v)) < 1e-13
        assert np.max(np.abs(V.T @ V - np.eye(m))) < 1e-13

        # Top eigenvector squared = (1 + cos Delta) / N
        W_inf = path_to_cycle(V[:, 0] ** 2)
        ks = np.arange(N)
        target = 1.0 + np.cos(2.0 * math.pi * ks / N)
        err_inf = np.max(np.abs(W_inf / np.mean(W_inf) - target))
        assert err_inf < 1e-14

        # Check convergence rate |lam_3 / lam_1|^T for uniform start
        r3 = abs(lams[2] / lams[0])
        r2 = abs(lams[1] / lams[0])
        ones = np.ones(m)
        T1 = max(3, int(-14.0 / math.log(r3)))
        T2 = T1 + max(2, int(-6.0 / math.log(r3)))
        A_sc = A / lams[0]
        vec1 = np.linalg.matrix_power(A_sc, T1) @ ones
        vec2 = np.linalg.matrix_power(A_sc, T2) @ ones
        vec1 = vec1 / np.linalg.norm(vec1)
        vec2 = vec2 / np.linalg.norm(vec2)
        W1 = path_to_cycle(vec1 ** 2)
        W2 = path_to_cycle(vec2 ** 2)
        e1 = np.max(np.abs(W1 / np.mean(W1) - target))
        e2 = np.max(np.abs(W2 / np.mean(W2) - target))
        emp_rate = (e2 / e1) ** (1.0 / (T2 - T1))
        assert abs(emp_rate - r3) < 1e-3, f"N={N}: emp={emp_rate}, r3={r3}"
        print(
            f"  [PASS] N={N:2d}: err_inf={err_inf:.1e}, "
            f"|lam_3/lam_1|={r3:.6f} (emp={emp_rate:.6f}), |lam_2/lam_1|={r2:.6f}"
        )


# ---------------------------------------------------------------------------
# 2. H2: Finite T & soft exclusion (S, Delta Z, delta_eq, mu_min)
# ---------------------------------------------------------------------------

def check_h2():
    print("\n=== 2. H2: Finite T and Soft Exclusion: S, Delta Z, delta_eq, mu_min(K) ===")
    S_tsir = 2.0 * math.sqrt(2.0)

    print("  --- 2a. Finite T (hard antipode exclusion, uniform start/end) ---")
    for N in [8, 16, 32]:
        A = build_path_A(N)
        ones = np.ones(N - 1)
        Ts = [1, 2, 4, 8, 16, 32] if N == 8 else ([2, 4, 8, 16, 32, 64] if N == 16 else [8, 16, 32, 64, 128, 256])
        print(f"  N = {N}:")
        vec = ones.copy()
        cur_T = 0
        for T in Ts:
            while cur_T < T:
                vec = A @ vec
                vec = vec / np.linalg.norm(vec)
                cur_T += 1
            W = path_to_cycle(vec ** 2)
            m = cycle_metrics(W)
            gap = S_tsir - m["S"]
            ratio_4 = m["dZ_4"] / gap if gap > 1e-13 else float("nan")
            ratio_eq = m["delta_eq"] / gap if gap > 1e-13 else float("nan")
            print(
                f"    T={T:3d}: S={m['S']:.6f} (gap={gap:.2e}), "
                f"dZ_4={m['dZ_4']:.5f} (dZ_4/gap={ratio_4:.3f}), "
                f"delta_eq={m['delta_eq']:+.5f} (deq/gap={ratio_eq:+.3f}), "
                f"mu_min={m['mu_min']:+.5f}"
            )
            # Every finite T for N >= 8 has strictly negative mu_min and delta_eq < 0
            if gap > 1e-11:
                assert m["mu_min"] < 0.0
                assert m["delta_eq"] < 0.0
        # Asymptotic check: dZ_4 / gap -> 1/sqrt(2) and delta_eq / gap -> -1/(2*sqrt(2))
        assert abs(ratio_4 - 1.0 / math.sqrt(2.0)) < 0.05
        assert abs(ratio_eq - (-1.0 / (2.0 * math.sqrt(2.0)))) < 0.05

    print("\n  --- 2b. Soft exclusion (T -> inf, multiplicative weight alpha at antipode) ---")
    # Build symmetric transfer matrix A_alpha = D_alpha A_cycle D_alpha,
    # where D_alpha[antipode] = sqrt(alpha) and 1 elsewhere.
    for N in [8, 16, 32, 64]:
        A_cyc = np.zeros((N, N))
        for k in range(N):
            A_cyc[k, k] = 1.0
            A_cyc[k, (k + 1) % N] = 1.0
            A_cyc[k, (k - 1) % N] = 1.0
        half = N // 2
        alphas = [0.0, 0.01, 0.1, 0.25, 0.5, 0.75] if N < 64 else [0.0, 0.01, 0.1, 0.5]
        print(f"  N = {N} (multiplicative antipode weight alpha in (0, 1)):")
        for alpha in alphas:
            d = np.ones(N)
            d[half] = math.sqrt(alpha)
            A_a = (d[:, None] * A_cyc) * d[None, :]
            vals, vecs = eigh(A_a)
            v1 = vecs[:, -1]
            W = v1 ** 2
            m = cycle_metrics(W)
            gap = S_tsir - m["S"]
            ratio_4 = m["dZ_4"] / gap if gap > 1e-12 else float("nan")
            ratio_eq = m["delta_eq"] / gap if gap > 1e-12 else float("nan")
            print(
                f"    alpha={alpha:4.2f}: S={m['S']:.6f} (gap={gap:.4f}), "
                f"dZ_4={m['dZ_4']:.5f} (dZ_4/gap={ratio_4:.3f}), "
                f"delta_eq={m['delta_eq']:+.5f} (deq/gap={ratio_eq:+.3f}), "
                f"mu_min/N={m['mu_min']:+.5f}"
            )
            if alpha > 0.0:
                assert m["S"] < S_tsir
                assert m["mu_min"] < 0.0
                assert m["delta_eq"] < 0.0
    # Verify continuum Robin limit at N=64, alpha=0.01 approaches 1 - 1/sqrt(2) = 0.2929
    # and -1/(4*sqrt(2)) = -0.1768
    d64 = np.ones(64)
    d64[32] = math.sqrt(0.01)
    A64 = np.zeros((64, 64))
    for k in range(64):
        A64[k, k] = A64[k, (k + 1) % 64] = A64[k, (k - 1) % 64] = 1.0
    _, vecs64 = eigh((d64[:, None] * A64) * d64[None, :])
    m64 = cycle_metrics(vecs64[:, -1] ** 2)
    r_robin = m64["dZ_4"] / (S_tsir - m64["S"])
    assert abs(r_robin - (1.0 - 1.0 / math.sqrt(2.0))) < 0.02
    print(f"  [PASS] Continuum Robin slope check (N=64, alpha=0.01): dZ_4/gap={r_robin:.4f} (limit 1-1/sqrt(2)={1-1/math.sqrt(2):.4f})")


# ---------------------------------------------------------------------------
# 3. H3: Which details matter? (4 perturbations)
# ---------------------------------------------------------------------------

def check_h3():
    print("\n=== 3. H3: Which Details Matter? (4 Perturbations) ===")
    S_tsir = 2.0 * math.sqrt(2.0)

    print("  --- 3a. Longer steps jumping the antipode (0, +/-1, +/-2) ---")
    for N in [8, 16, 32, 64, 128]:
        # Full cycle with steps 0, +-1, +-2, then delete antipode k = N//2
        keep = [k for k in range(N) if k != N // 2]
        A = np.zeros((N, N))
        for k in range(N):
            for step in [-2, -1, 0, 1, 2]:
                A[k, (k + step) % N] = 1.0
        A_sub = A[np.ix_(keep, keep)]
        vals, vecs = eigh(A_sub)
        v1 = vecs[:, -1]
        W = np.zeros(N)
        W[keep] = v1 ** 2
        m = cycle_metrics(W)
        print(
            f"    N={N:3d} (range 2): S={m['S']:.6f} (gap={S_tsir - m['S']:.5f}), "
            f"dZ_4={m['dZ_4']:.5f}, delta_eq={m['delta_eq']:+.5f}, mu_min={m['mu_min']:+.5f}"
        )
    # Fixed angular jump range r = N // 8 (jumps angle pi/4 regardless of N!)
    print("  --- 3a'. Fixed angular jump range r = N/8 (angle +/- pi/4) ---")
    for N in [16, 32, 64]:
        r = N // 8
        keep = [k for k in range(N) if k != N // 2]
        A = np.zeros((N, N))
        for k in range(N):
            for step in range(-r, r + 1):
                A[k, (k + step) % N] = 1.0
        A_sub = A[np.ix_(keep, keep)]
        vals, vecs = eigh(A_sub)
        v1 = vecs[:, -1]
        W = np.zeros(N)
        W[keep] = v1 ** 2
        m = cycle_metrics(W)
        print(
            f"    N={N:3d} (r={r:2d}=pi/4): S={m['S']:.6f}, "
            f"dZ_4={m['dZ_4']:.5f}, mu_min={m['mu_min']:+.5f}"
        )

    print("  --- 3b. Independent steps for theta_A, theta_B ---")
    # Simultaneous (0, +-1) x (0, +-1) -> Delta steps {-2:1, -1:2, 0:3, +1:2, +2:1}
    weights_sim = {-2: 1.0, -1: 2.0, 0: 3.0, 1: 2.0, 2: 1.0}
    for N in [8, 16, 32, 64, 128]:
        keep = [k for k in range(N) if k != N // 2]
        A = np.zeros((N, N))
        for k in range(N):
            for step, wt in weights_sim.items():
                A[k, (k + step) % N] += wt
        A_sub = A[np.ix_(keep, keep)]
        vals, vecs = eigh(A_sub)
        v1 = vecs[:, -1]
        W = np.zeros(N)
        W[keep] = v1 ** 2
        m = cycle_metrics(W)
        print(
            f"    Simultaneous N={N:3d}: S={m['S']:.6f} (gap={S_tsir - m['S']:.5f}), "
            f"dZ_4={m['dZ_4']:.5f}, mu_min={m['mu_min']:+.5f}"
        )
    # Alternating (A moves 0,+-1 then B moves 0,+-1, taboo enforced after EACH sub-step):
    # That is literally A_path^2 -> same top eigenvector sin(pi j / N) -> exact 1 + cos Delta!
    A8 = build_path_A(8)
    vals, vecs = eigh(A8 @ A8)
    m_alt = cycle_metrics(path_to_cycle(vecs[:, -1] ** 2))
    assert abs(m_alt["S"] - S_tsir) < 1e-13 and m_alt["dZ_all"] < 1e-13
    print(f"    [PASS] Alternating / continuous-time (N=8): exact S={m_alt['S']:.6f}, dZ_all={m_alt['dZ_all']:.1e}")

    print("  --- 3c. Wider forbidden zone (remove 2w+1 sites around antipode, N=32) ---")
    N = 32
    for w in [0, 1, 2, 3, 4]:
        # Remove k in [N//2 - w, N//2 + w], leaving path of length L = N - (2w + 1)
        L = N - (2 * w + 1)
        A = build_path_A(L + 1)
        vals, vecs = eigh(A)
        v1 = vecs[:, -1]
        W = np.zeros(N)
        # Path vertices j'=1..L sit at k = (N//2 + w + j') % N
        for jp in range(1, L + 1):
            k = (N // 2 + w + jp) % N
            W[k] = v1[jp - 1] ** 2
        m = cycle_metrics(W)
        deg = 360.0 * w / N
        print(
            f"    w={w} (half-width={deg:4.1f} deg, {2*w+1}/32 deleted): "
            f"S={m['S']:.6f}, dZ_4={m['dZ_4']:.5f}, mu_min={m['mu_min']:+.5f}"
        )
        if w >= 1:
            assert m["S"] > S_tsir  # overshoots 2*sqrt(2)!
            assert m["mu_min"] < 0.0
    # At w = 4 (N=32 -> 45 deg half-width), E(pi/4) = 1 -> S = 4!
    assert abs(m["S"] - 4.0) < 1e-12

    print("  --- 3d. Unequal times T_- != T_+ (N=16) ---")
    N = 16
    A = build_path_A(N)
    ones = np.ones(N - 1)
    vals, vecs = eigh(A)
    v_inf = vecs[:, -1]
    if v_inf[0] < 0:
        v_inf = -v_inf
    pairs = [(0, 0), (1000, 0), (1000, 1), (1000, 4), (1000, 16), (32, 8), (32, 32)]
    for Tm, Tp in pairs:
        vm = v_inf if Tm == 1000 else np.linalg.matrix_power(A, Tm) @ ones
        vp = v_inf if Tp == 1000 else np.linalg.matrix_power(A, Tp) @ ones
        vm = vm / np.linalg.norm(vm)
        vp = vp / np.linalg.norm(vp)
        W = path_to_cycle(vm * vp)
        m = cycle_metrics(W)
        print(
            f"    (T_-={Tm:4d}, T_+={Tp:4d}): S={m['S']:.6f}, "
            f"dZ_4={m['dZ_4']:.5f}, delta_eq={m['delta_eq']:+.5f}, mu_min={m['mu_min']:+.5f}"
        )
    # Verify exact one-sided (past-only) value S = 4(sqrt(2) - 1)
    W_one = path_to_cycle(v_inf)
    m_one = cycle_metrics(W_one)
    S_one_exact = 4.0 * (math.sqrt(2.0) - 1.0)
    assert abs(m_one["S"] - S_one_exact) < 1e-13
    print(f"    [PASS] Past-only (T_-=inf, T_+=0): S={m_one['S']:.6f} == 4(sqrt(2)-1)={S_one_exact:.6f} < 2")


# ---------------------------------------------------------------------------
# 4. H4: Sphere S^2, SO(3)/S^3, and Three-Party Extensions
# ---------------------------------------------------------------------------

def sphere_azimuthal_walk(M, cap_drop=1):
    """
    Reversible finite-volume nearest-neighbor random walk on S^2 partitioned into
    M polar rings theta_i = (i + 0.5) * pi / M (i = 0..M-1), with equilibrium area
    measure pi_i = cos(i*pi/M) - cos((i+1)*pi/M) and symmetric conductance
    c_{i,i+1} = sin((i+1)*pi/M) / (pi/M) across the latitude circle between
    rings i and i+1.

    Deleting the last `cap_drop` rings removes a polar cap of angular radius
    eps_0 = cap_drop * pi / M around the south pole theta = pi.

    Returns theta_centers, W(theta) = h(theta)^2 (Doob/bridge density relative
    to uniform area measure pi_i, i.e. v_sym(i)^2 / pi_i!).
    """
    dth = math.pi / M
    edges = np.linspace(0.0, math.pi, M + 1)
    centers = 0.5 * (edges[:-1] + edges[1:])
    area = np.cos(edges[:-1]) - np.cos(edges[1:])  # sum = 2

    # Generator L of isotropic diffusion on S^2:
    # (L f)_i = (1 / area_i) * [ c_{i-1,i} (f_{i-1} - f_i) + c_{i,i+1} (f_{i+1} - f_i) ]
    # Symmetrized operator S_op = D^{1/2} L D^{-1/2} is symmetric; if S_op u = -lam u,
    # then h = D^{-1/2} u is the eigenfunction of L, and the mid-time bridge density
    # per unit area is proportional to h(theta)^2!
    keep = M - cap_drop
    S_op = np.zeros((keep, keep))
    for i in range(keep):
        # Coupling to i-1
        if i > 0:
            c_left = math.sin(edges[i]) / dth
            S_op[i, i] -= c_left / area[i]
            S_op[i, i - 1] += c_left / math.sqrt(area[i] * area[i - 1])
        # Coupling to i+1 (even if i+1 == keep, i.e., absorbing boundary!)
        if i + 1 < M:
            c_right = math.sin(edges[i + 1]) / dth
            S_op[i, i] -= c_right / area[i]
            if i + 1 < keep:
                S_op[i, i + 1] += c_right / math.sqrt(area[i] * area[i + 1])

    vals, vecs = eigh(S_op)
    lam_top = -vals[-1]  # smallest Dirichlet eigenvalue of -Delta_{S^2}
    u1 = vecs[:, -1]
    if u1[0] < 0:
        u1 = -u1
    h = np.zeros(M)
    h[:keep] = u1 / np.sqrt(area[:keep])
    W = h ** 2
    W = W / np.mean(W)  # just for scale
    return centers, W, lam_top


def s3_radial_walk(M):
    """
    Reversible finite-volume isotropic diffusion on the hemisphere of S^3
    (SO(3) rotation angle theta in [0, pi), with polar angle psi = theta/2 in [0, pi/2),
    volume element sin^2(psi) dpsi, absorbing boundary at the codimension-1 equator
    psi = pi/2 i.e. theta = pi).
    """
    dpsi = (math.pi / 2.0) / M
    edges = np.linspace(0.0, math.pi / 2.0, M + 1)
    centers_psi = 0.5 * (edges[:-1] + edges[1:])
    # Integral of sin^2(psi) dpsi = [psi/2 - sin(2psi)/4]
    def F(p):
        return 0.5 * p - 0.25 * math.sin(2.0 * p)
    vol = np.array([F(edges[i + 1]) - F(edges[i]) for i in range(M)])

    S_op = np.zeros((M, M))
    for i in range(M):
        if i > 0:
            c_left = (math.sin(edges[i]) ** 2) / dpsi
            S_op[i, i] -= c_left / vol[i]
            S_op[i, i - 1] += c_left / math.sqrt(vol[i] * vol[i - 1])
        # At i = M-1, edges[M] = pi/2 is the absorbing equator (Dirichlet h = 0)
        c_right = (math.sin(edges[i + 1]) ** 2) / dpsi
        if i + 1 < M:
            S_op[i, i] -= c_right / vol[i]
            S_op[i, i + 1] += c_right / math.sqrt(vol[i] * vol[i + 1])
        else:
            # Distance from center of last cell to boundary is dpsi / 2
            c_bdry = (math.sin(edges[M]) ** 2) / (0.5 * dpsi)
            S_op[i, i] -= c_bdry / vol[i]

    vals, vecs = eigh(S_op)
    lam_top = -vals[-1]
    u1 = vecs[:, -1]
    if u1[0] < 0:
        u1 = -u1
    h = u1 / np.sqrt(vol)
    W = h ** 2
    # Normalize so W(0) -> 2 (matching 1 + cos(theta))
    W = W * (2.0 / W[0])
    return 2.0 * centers_psi, W, lam_top


def eval_sphere_chsh(centers, W):
    """Evaluate CHSH S and 4-angle dZ from a function W(theta) on [0, pi]."""
    def interp_W(th):
        return float(np.interp(th, centers, W))
    w0 = interp_W(0.0)
    w_pi = interp_W(math.pi)
    w_45 = interp_W(math.pi / 4.0)
    w_90 = interp_W(math.pi / 2.0)
    w_135 = interp_W(3.0 * math.pi / 4.0)
    Z0 = w0 + w_pi
    Z45 = w_45 + w_135
    Z90 = 2.0 * w_90
    E45 = (w_45 - w_135) / Z45 if Z45 > 0 else 0.0
    S = 4.0 * E45
    Zs = [Z0, Z45, Z90]
    dZ = 1.0 - min(Zs) / max(Zs)
    return S, dZ, E45


def check_h4():
    print("\n=== 4. H4: Sphere S^2, SO(3)/S^3, and Three-Party Extensions ===")

    print("  --- 4a. Sphere S^2: single-point antipode deletion (cap_drop=1, M -> inf) ---")
    S_prev = 10.0
    for M in [16, 32, 64, 128, 256, 512]:
        centers, W, lam = sphere_azimuthal_walk(M, cap_drop=1)
        S, dZ, _ = eval_sphere_chsh(centers, W)
        eps_deg = 180.0 / M
        print(f"    M={M:3d} (eps={eps_deg:5.2f} deg): lam_1={lam:.5f}, S={S:.5f}, dZ={dZ:.5f}")
        assert S < S_prev
        S_prev = S
    assert S_prev < 0.8  # decays logarithmically toward 0!

    print("  --- 4a'. Sphere S^2: finite polar cap exclusion (M=180, 1 deg/ring) ---")
    M = 180
    for cap_deg in [1, 5, 15, 22, 30, 45, 60, 75, 90]:
        centers, W, lam = sphere_azimuthal_walk(M, cap_drop=cap_deg)
        S, dZ, _ = eval_sphere_chsh(centers, W)
        # Check max error against 1 + cos(theta) (scaled so W(0)=2)
        W_scaled = W * (2.0 / W[0])
        cos_err = float(np.max(np.abs(W_scaled - (1.0 + np.cos(centers)))))
        print(
            f"    cap={cap_deg:2d} deg: lam_1={lam:.4f}, S={S:.5f}, "
            f"dZ={dZ:.5f}, max|W - (1+cos)|={cos_err:.4f}"
        )
    # Verify cap=90 deg (hemisphere) reaches S=4
    assert abs(S - 4.0) < 1e-3

    print("  --- 4a''. SO(3) / S^3: codimension-1 equator (theta = pi) deleted ---")
    for M in [32, 64, 128]:
        thetas, W, lam = s3_radial_walk(M)
        cos_err = float(np.max(np.abs(W - (1.0 + np.cos(thetas)))))
        S, dZ, _ = eval_sphere_chsh(thetas, W)
        print(
            f"    S^3 M={M:3d}: lam_1={lam:.6f} (exact=3.0), "
            f"max|W - (1+cos)|={cos_err:.2e}, S={S:.6f}, dZ={dZ:.2e}"
        )
    assert abs(lam - 3.0) < 1e-3 and cos_err < 1e-3 and abs(S - 2.0 * math.sqrt(2.0)) < 1e-3

    print("  --- 4b. Three-party extensions ---")
    # (i) Collective sum-angle Sigma = alpha + beta + gamma != pi on Z_N (N = 16)
    N = 16
    A = build_path_A(N)
    _, vecs = eigh(A)
    W_coll = path_to_cycle(vecs[:, -1] ** 2)
    m_coll = cycle_metrics(W_coll)
    E_coll = m_coll["E"]
    # Mermin M3: angles (0, pi/2) -> indices (0, N/4=4):
    # M3 = E(0,0,0) - E(0,1,1) - E(1,0,1) - E(1,1,0)
    # Wait: canonical GHZ Mermin uses A0=0, A1=pi/2; B0=0, B1=pi/2; C0=0, C1=pi/2:
    # sums: 0, pi, pi, pi -> E(0) - 3*E(pi) = 1 - 3*(-1) = 4!
    q90 = N // 4
    q45 = N // 8
    M3_coll = E_coll[0] - 3.0 * E_coll[2 * q90]
    # Svetlichny S3: A0=0, A1=pi/2; B0=-pi/4 (14), B1=+pi/4 (2); C0=0, C1=pi/2:
    # S3 = E(000)+E(001)+E(010)-E(011)+E(100)-E(101)-E(110)-E(111)
    # Wait: with A in {0, pi/2}, B in {pi/4, 3pi/4}? Let's compute exact Svetlichny directly!
    def svet_val(E_fn, a_ang, b_ang, c_ang):
        # Standard Svetlichny:
        # S3 = E000 + E001 + E010 - E011 + E100 - E101 - E110 - E111
        signs = [
            (0, 0, 0, +1), (0, 0, 1, +1), (0, 1, 0, +1), (0, 1, 1, -1),
            (1, 0, 0, +1), (1, 0, 1, -1), (1, 1, 0, -1), (1, 1, 1, -1),
        ]
        return sum(s * E_fn(a_ang[i], b_ang[j], c_ang[k]) for i, j, k, s in signs)

    def merm_val(E_fn, a_ang, b_ang, c_ang):
        return (
            E_fn(a_ang[0], b_ang[0], c_ang[0])
            - E_fn(a_ang[0], b_ang[1], c_ang[1])
            - E_fn(a_ang[1], b_ang[0], c_ang[1])
            - E_fn(a_ang[1], b_ang[1], c_ang[0])
        )

    E_coll_fn = lambda a, b, c: E_coll[(a + b + c) % N]
    M3_c = merm_val(E_coll_fn, (0, q90), (0, q90), (0, q90))
    # For cos(a+b+c): A in {0, pi/2}, B in {0, pi/2}, C in {-pi/4, pi/4} -> sums:
    # 000: -pi/4 (+), 001: +pi/4 (+), 010: +pi/4 (+), 011: +3pi/4 (-)
    # 100: +pi/4 (+), 101: +3pi/4 (-), 110: +3pi/4 (-), 111: +5pi/4 (-) -> all 8 give +cos(pi/4)!
    S3_c = svet_val(E_coll_fn, (0, q90), (0, q90), (N - q45, q45))
    assert abs(M3_c - 4.0) < 1e-12 and abs(S3_c - 4.0 * math.sqrt(2.0)) < 1e-12
    print(f"    [PASS] 3-party collective (Sigma=a+b+c != pi, N={N}): M3={M3_c:.6f}, S3={S3_c:.6f} (flat Z)")

    # (ii) Pairwise antipode exclusions on 3 angles on Z_N:
    # u = alpha - beta != pi, v = beta - gamma != pi, u + v = alpha - gamma != pi.
    # Random walk on (u, v) in Z_N^2 where one of (alpha, beta, gamma) steps by +-1
    # (or 0): delta(u, v) in {(0,0), (+-1,0), (0,+-1), (+1,-1), (-1,+1)}!
    for N in [8, 12, 16]:
        half = N // 2
        allowed = []
        idx_map = {}
        for u in range(N):
            for v in range(N):
                if u != half and v != half and (u + v) % N != half:
                    idx_map[(u, v)] = len(allowed)
                    allowed.append((u, v))
        n_states = len(allowed)
        A2 = lil_matrix((n_states, n_states), dtype=float)
        # Alternating single-party steps on (alpha, beta, gamma) ->
        # A+-1: (u+-1, v); B+-1: (u-+1, v+-1); C+-1: (u, v-+1); plus stay (0,0)
        steps_uv = [(0, 0), (1, 0), (-1, 0), (-1, 1), (1, -1), (0, -1), (0, 1)]
        for i, (u, v) in enumerate(allowed):
            for du, dv in steps_uv:
                nxt = ((u + du) % N, (v + dv) % N)
                j = idx_map.get(nxt)
                if j is not None:
                    A2[i, j] += 1.0
        vals, vecs = eigsh(A2.tocsr(), k=1, which="LA")
        v1 = vecs[:, 0]
        W_uv = np.zeros((N, N))
        for i, (u, v) in enumerate(allowed):
            W_uv[u, v] = v1[i] ** 2

        # Outcome readout: outcome (a,b,c) shifts angle by pi if outcome = -1.
        # Note: flipping (a,b,c) -> (-a,-b,-c) leaves (u, v) unchanged!
        # Let's compute E_3(alpha, beta, gamma) = <abc> from W_uv:
        # Four even-parity patterns (abc=+1): (+++),(+--),(-+-),(--+)
        # Four odd-parity patterns  (abc=-1): (---),(-++),(+-+),(++-)
        # Wait: (+++) and (---) give same (u, v)!
        # (+--) shifts alpha by pi -> (u+pi, v); (-++) shifts beta,gamma by pi -> (u+pi, v)!
        # SO EVERY EVEN PATTERN HAS THE EXACT SAME (u, v) AS ITS OPPOSITE ODD PATTERN!
        # THEREFORE E_3(alpha, beta, gamma) === 0 IDENTICALLY FOR ANY PAIRWISE-DIFFERENCE W(u, v)!!
        # Let's check BOTH E_3 = <abc> (identically 0!) AND pairwise CHSH on marginal <ab>!
        def E3_pair(a, b, c):
            num = 0.0
            den = 0.0
            for sa in [0, half]:
                for sb in [0, half]:
                    for sc in [0, half]:
                        u = ((a + sa) - (b + sb)) % N
                        v = ((b + sb) - (c + sc)) % N
                        w = W_uv[u, v]
                        sgn = 1 if ((sa + sb + sc) // half) % 2 == 0 else -1
                        num += sgn * w
                        den += w
            return num / den if den > 0 else 0.0

        # Check E3_pair == 0 identically!
        max_E3 = max(abs(E3_pair(a, b, c)) for a in range(N) for b in range(N) for c in range(N))
        assert max_E3 < 1e-14

        # Also check pairwise 2-body correlator E_AB(a, b) averaged over c = 0 (fixing c)
        # or marginalizing c (summing over sc):
        def E_AB_marg(a, b, c=0):
            num = 0.0
            den = 0.0
            for sa in [0, half]:
                for sb in [0, half]:
                    for sc in [0, half]:
                        u = ((a + sa) - (b + sb)) % N
                        v = ((b + sb) - (c + sc)) % N
                        w = W_uv[u, v]
                        sgn = 1 if ((sa + sb) // half) % 2 == 0 else -1
                        num += sgn * w
                        den += w
            return num / den if den > 0 else 0.0

        S_ab = None
        if N % 8 == 0:
            q = N // 8
            S_ab = (
                E_AB_marg(0, q)
                - E_AB_marg(0, 3 * q)
                + E_AB_marg(2 * q, q)
                + E_AB_marg(2 * q, 3 * q)
            )
        print(
            f"    Pairwise hexagon (N={N:2d}, {n_states:3d} states): "
            f"max|E_ABC|={max_E3:.1e} (M3=S3=0 by global spin-flip symmetry!), "
            f"marginal S_AB={S_ab if S_ab is not None else 'n/a'}"
        )

    # (iii) Single-point exclusion on 2-torus (u, v) != (pi, pi) — codimension 2!
    print("  --- 4b'. Single-point exclusion on 2-torus (u, v) != (pi, pi) (codim 2) ---")
    for N in [8, 16, 32]:
        half = N // 2
        allowed = [(u, v) for u in range(N) for v in range(N) if not (u == half and v == half)]
        idx_map = {p: i for i, p in enumerate(allowed)}
        n_states = len(allowed)
        A2 = lil_matrix((n_states, n_states), dtype=float)
        for i, (u, v) in enumerate(allowed):
            for du, dv in [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]:
                j = idx_map.get(((u + du) % N, (v + dv) % N))
                if j is not None:
                    A2[i, j] += 1.0
        vals, vecs = eigsh(A2.tocsr(), k=1, which="LA")
        v1 = vecs[:, 0]
        W_uv = np.zeros((N, N))
        for i, (u, v) in enumerate(allowed):
            W_uv[u, v] = v1[i] ** 2
        # Check contrast W(0,0) vs W(pi/4, 0) / max variation of marginal W_u = sum_v W(u, v)
        W_u = np.sum(W_uv, axis=1)
        m_u = cycle_metrics(W_u)
        print(
            f"    2-torus point-deleted N={N:2d}: marginal S={m_u['S']:.5f}, "
            f"dZ_4={m_u['dZ_4']:.5f} (collapses -> 0 as N grows!)"
        )


def main():
    check_h1()
    check_h2()
    check_h3()
    check_h4()
    print("\nALL TABOO SOURCE CHECKS PASSED.")


if __name__ == "__main__":
    main()
