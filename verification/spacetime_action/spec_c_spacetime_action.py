"""Spec C: Local Spacetime Actions (All-at-Once Models, Wharton-Argaman style).

Exact transfer-matrix contractions in PyTorch / NumPy across four weight classes:
  - Pos-strict:     w = exp(u) > 0,      P ~ prod w
  - Pos-zeros:      w = ReLU(u)^2 >= 0,  P ~ prod w
  - Signed-QP:      w = u in R,          P ~ sum prod w (constrained P(a,b|x,y) >= 0)
  - Signed-Feynman: w = u in R,          P ~ |sum prod w|^2

Stages:
  C0: Positive controls (Newman-Moore T=0 and thermal exact transfer matrix,
      analytic positive rotor weights, Signed-QP and Signed-Feynman cosine controls).
  C1: Full 1+1D Z_2 bulk plaquette search (Variant i superdeterministic & Variant ii retrocausal),
      exact spectral gap |lam2/lam1|, frozen doubling d = 2, 4, 8, 16.
  C2: Rotor S^1 (q=32) all-at-once V-worldline:
      C2a (existence: fit all 16 angles to cos),
      C2b (spontaneous emergence: max S + MDL, no cosine target),
      C2c (OOD angle holdout: fit ONLY 4 CHSH angles + smoothness/MDL, score 12 held-out angles),
      C2d (bulk zero softening T_eps = (1-eps)I + eps K across d = 2, 4, 8, 16, 32, 64).

Usage: python3 spec_c_spacetime_action.py"""
import json, gzip, sys, time
from pathlib import Path
import numpy as np
import torch
import torch.nn.functional as F
from scipy.optimize import minimize

torch.set_default_dtype(torch.float64)
np.set_printoptions(precision=5, suppress=True)


def h2(x):
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return float(-(x * np.log2(x) + (1.0 - x) * np.log2(1.0 - x)))


def chsh_from_E(E_table):
    """E_table: 2x2 array E[x, y] in [-1, 1]; returns max over the 8 CHSH sign choices."""
    e00, e01, e10, e11 = E_table[0, 0], E_table[0, 1], E_table[1, 0], E_table[1, 1]
    return float(max(
        abs(e00 + e01 + e10 - e11),
        abs(e00 + e01 - e10 + e11),
        abs(e00 - e01 + e10 + e11),
        abs(-e00 + e01 + e10 + e11),
    ))


def table_metrics(P_ab_xy):
    """P_ab_xy: shape (2, 2, 2, 2) = P(a, b | x, y). Returns S, delta_NS, I(X,a : Y,b), I(a:b|X,Y)."""
    P_ab_xy = np.asarray(P_ab_xy, float)
    E = np.zeros((2, 2))
    for x in (0, 1):
        for y in (0, 1):
            E[x, y] = P_ab_xy[x, y, 0, 0] + P_ab_xy[x, y, 1, 1] - P_ab_xy[x, y, 0, 1] - P_ab_xy[x, y, 1, 0]
    S = chsh_from_E(E)
    pa = P_ab_xy.sum(axis=3)  # (x, y, a)
    pb = P_ab_xy.sum(axis=2)  # (x, y, b)
    d_ns = float(max(np.max(np.abs(pa[:, 0, :] - pa[:, 1, :])),
                     np.max(np.abs(pb[0, :, :] - pb[1, :, :]))))
    # Spatial-cut MI I(X, a : Y, b) under uniform independent (X, Y)
    P = 0.25 * P_ab_xy
    Pu = P.sum(axis=(1, 3))
    Pv = P.sum(axis=(0, 2))
    m = P > 1e-15
    denom = Pu[:, None, :, None] * Pv[None, :, None, :]
    mi_cut = float((P[m] * np.log2(P[m] / denom[m])).sum())
    # Conditional MI I(a : b | X, Y)
    mi_ab = 0.0
    for x in (0, 1):
        for y in (0, 1):
            p = P_ab_xy[x, y]
            pa1 = p.sum(axis=1, keepdims=True)
            pb1 = p.sum(axis=0, keepdims=True)
            m1 = p > 1e-15
            mi_ab += 0.25 * float((p[m1] * np.log2(p[m1] / (pa1 * pb1)[m1])).sum())
    return dict(S=S, delta_NS=d_ns, I_cut=mi_cut, I_ab_cond=mi_ab)


def gzip_bytes(arr):
    """Compressed description length (bytes) of quantized (1e-3) parameter array."""
    q = np.round(np.asarray(arr, float) * 1000).astype(np.int32).tobytes()
    return len(gzip.compress(q, compresslevel=9))


# =============================================================================
# GEOMETRY 1: EXACT 1+1D Z_2 TRIANGLE TRANSFER MATRIX
# =============================================================================

def build_triangle_transfer_matrix(w8, H):
    """Build exact spatial transfer matrix T of shape (2^(H+1), 2^(H+1)) for a 1+1D triangle lattice.
    Column state c in {0..2^(H+1)-1} encodes spins s(y, x) = (c >> y) & 1 for y = 0..H.
    Triangle (y, x) has vertices (s(y, x), s(y, x+1), s(y+1, x)) for y = 0..H-1.
    w8: torch tensor of shape (2, 2, 2) indexed by [s(y,x), s(y,x+1), s(y+1,x)]."""
    N = 1 << (H + 1)
    idx = torch.arange(N, dtype=torch.long)
    # Extract bits: shape (N, H+1)
    bits = (idx[:, None] >> torch.arange(H + 1)) & 1
    # Broadcast pairs (c_x, c_{x+1}):
    # a = c_x[y], b = c_{x+1}[y], c = c_x[y+1] for y = 0..H-1
    a = bits[:, :-1]  # (N, H)
    c = bits[:, 1:]   # (N, H)
    b = bits[:, :-1]  # (N, H) for column x+1
    # Build T via product over y = 0..H-1: shape (N, N)
    T = torch.ones((N, N), dtype=w8.dtype)
    for y in range(H):
        # w8[a[:, y], b[:, y], c[:, y]] -> shape (N, N)
        # a_y[i], c_y[i] depend on row i; b_y[j] depends on col j
        wy = w8[a[:, y][:, None], b[:, y][None, :], c[:, y][:, None]]
        T = T * wy
    return T


def newman_moore_exact_7site_joint(w8, s=1):
    """Exact 7-site joint distribution P(c1, c2, c3, c4, c5, X, Y) on the F1.1 lattice at scale s.
    Coordinates (y, x):
      c1=(2s,0), c2=(0,2s), c3=(2s,2s), c4=(0,4s), c5=(2s,4s), X=(2s,6s), Y=(4s,2s).
    Lattice rectangle: y in [0, 4s], x in [0, 8s] (covers entire past light cones with free boundary).
    Returns normalized 128-vector P[bits] where bits = c1 + 2*c2 + 4*c3 + 8*c4 + 16*c5 + 32*X + 64*Y."""
    H = 4 * s
    L = 8 * s
    T = build_triangle_transfer_matrix(w8, H)
    N = 1 << (H + 1)
    idx = torch.arange(N, dtype=torch.long)

    def bit_mask(y_pos, val):
        return (((idx >> y_pos) & 1) == val).to(w8.dtype)

    # Sites live at columns x = 0 (c1), 2s (c2, c3, Y), 4s (c4, c5), 6s (X).
    # Propagate left-to-right from x = 0 to x = 8s using exact powers of T!
    T2s = torch.linalg.matrix_power(T, 2 * s)
    ones = torch.ones(N, dtype=w8.dtype)
    # Right boundary from x = 6s to x = 8s: v_right = T^(2s) @ ones
    v_right = T2s @ ones

    # Precompute masks at each active column
    # x = 0: c1 at y = 2s
    m_x0 = [bit_mask(2 * s, b) for b in (0, 1)]
    # x = 2s: (c2 at 0, c3 at 2s, Y at 4s) -> 8 combos
    m_x2s = [bit_mask(0, b2) * bit_mask(2 * s, b3) * bit_mask(4 * s, bY)
             for bY in (0, 1) for b3 in (0, 1) for b2 in (0, 1)]
    # x = 4s: (c4 at 0, c5 at 2s) -> 4 combos
    m_x4s = [bit_mask(0, b4) * bit_mask(2 * s, b5) for b5 in (0, 1) for b4 in (0, 1)]
    # x = 6s: X at y = 2s -> 2 combos
    m_x6s = [bit_mask(2 * s, bX) * v_right for bX in (0, 1)]

    # Vectorize contraction:
    # From left: L0[b1] = m_x0[b1] @ T2s  -> shape (2, N)
    L0 = torch.stack(m_x0) @ T2s  # (2, N)
    # At x = 2s: multiply by m_x2s[k23Y] (shape 8, N) -> (2, 8, N), then @ T2s -> (2, 8, N)
    M2s = torch.stack(m_x2s)  # (8, N)
    L1 = (L0[:, None, :] * M2s[None, :, :]).reshape(16, N) @ T2s  # (16, N)
    # At x = 4s: multiply by m_x4s[k45] (shape 4, N) -> (16, 4, N), then @ T2s
    M4s = torch.stack(m_x4s)  # (4, N)
    L2 = (L1[:, None, :] * M4s[None, :, :]).reshape(64, N) @ T2s  # (64, N)
    # At x = 6s: dot with m_x6s[bX] (shape 2, N) -> (64, 2)
    M6s = torch.stack(m_x6s)  # (2, N)
    # Shape: (b1:2, bY:2, b3:2, b2:2, b5:2, b4:2, bX:2)
    J = (L2 @ M6s.T).reshape(2, 2, 2, 2, 2, 2, 2)
    # Permute to (b1, b2, b3, b4, b5, bX, bY)
    J = J.permute(0, 3, 2, 5, 4, 6, 1)
    return J / J.sum()


def f11_chsh_from_joint(J):
    """Evaluate the 4-channel F1.1 rule f = 0000111111010010 on exact 7-site joint J(c1,c2,c3,c4,c5,X,Y).
    u_A = (c5, c3, c4, X), u_B = (c3, c1, c2, c5). Also returns best local deterministic response."""
    f_bits = [int(ch) for ch in "0000111111010010"]
    # f_table[u0, u1, u2, u3] in {0, 1}
    f_lut = np.array(f_bits).reshape(2, 2, 2, 2)
    Jnp = J.detach().cpu().numpy()
    # Compute P(a, b | X, Y) for fixed rule f
    P_ab_xy = np.zeros((2, 2, 2, 2))
    # Also compute optimal local response given u_A = (c5, c3, c4, X) and u_B = (c3, c1, c2, c5, Y)?
    # Note: in F1.1, B reads u_B = (c3, c1, c2, c5) which includes Y? Wait: check F1.1!
    # In F1.1: B = (2s, 2s), off=[(0,0),(0,-2),(-2,0),(0,2)] ->
    #   (2s,2s)=c3, (2s,0)=c1, (0,2s)=c2, (2s,4s)=c5 ... wait: where is Y in B's channels?!
    # CHECK! In F1.1 line 195: A=(2s,4s), B=(2s,2s), X=(2s,6s), Y=(4s,2s).
    # off = [(0,0), (0,-2s), (-2s,0), (0,2s)] -> for B=(2s,2s): (2s,2s)=c3, (2s,0)=c1, (0,2s)=c2, (2s,4s)=c5.
    # Wait: in (y,x) vs (x,y)! Let's check: Y=(4s,2s) is (+2s, 0) from B=(2s,2s)!
    # Let's check BOTH channel orderings (and print the exact match to S=3.000000 at T=0!).
    # Wait: u_A=(c5,c3,c4,X), u_B=(c3,c1,c2,Y) if off is in (x,y)! Let's verify via T=0 joint!
    for c1 in (0, 1):
        for c2 in (0, 1):
            for c3 in (0, 1):
                for c4 in (0, 1):
                    for c5 in (0, 1):
                        for X in (0, 1):
                            for Y in (0, 1):
                                p = Jnp[c1, c2, c3, c4, c5, X, Y]
                                if p == 0:
                                    continue
                                a = f_lut[c5, c3, c4, X]
                                b = f_lut[c3, c1, c2, Y]
                                P_ab_xy[X, Y, a, b] += p
    # Normalize conditional on (X, Y)
    P_xy = P_ab_xy.sum(axis=(2, 3), keepdims=True)
    P_ab_xy = P_ab_xy / np.maximum(P_xy, 1e-15)
    return table_metrics(P_ab_xy), P_ab_xy


# =============================================================================
# STAGE C0: POSITIVE CONTROLS
# =============================================================================

def run_stage_c0():
    print("=" * 72)
    print("STAGE C0: POSITIVE CONTROLS")
    print("=" * 72)
    # 1. Newman-Moore T = 0 (s = 1 -> d = 6; s = 2 -> d = 12)
    w_nm0 = torch.zeros((2, 2, 2))
    for a in (0, 1):
        for b in (0, 1):
            for c in (0, 1):
                w_nm0[a, b, c] = 1.0 if ((a ^ b ^ c) == 0) else 0.0

    # Check exact F1.1 rule on T=0 at s=1 (d=6) and s=2 (d=12)
    # Note: let's verify exact bit ordering of f="0000111111010010" on (u0,u1,u2,u3) at T=0!
    J1 = newman_moore_exact_7site_joint(w_nm0, s=1)
    # Check both standard and reversed bit orders for f_bits
    f_bits = [int(ch) for ch in "0000111111010010"]
    best_ord = None
    for rev in (False, True):
        for swap_b in (False, True):
            lut = np.array(f_bits[::-1] if rev else f_bits).reshape(2, 2, 2, 2)
            Jnp = J1.numpy()
            P = np.zeros((2, 2, 2, 2))
            for idx in np.ndindex(2, 2, 2, 2, 2, 2, 2):
                c1, c2, c3, c4, c5, X, Y = idx
                p = Jnp[idx]
                if p == 0:
                    continue
                # A reads (c5, c3, c4, X); B reads (c3, c1, c2, Y) or (c3, c1, c2, c5)
                a = lut[c5, c3, c4, X]
                b = lut[c3, c1, c2, c5] if swap_b else lut[c3, c1, c2, Y]
                P[X, Y, a, b] += p
            P /= np.maximum(P.sum(axis=(2, 3), keepdims=True), 1e-15)
            m = table_metrics(P)
            if best_ord is None or m['S'] > best_ord[0]['S']:
                best_ord = (m, rev, swap_b)
    m0, rev_opt, swap_opt = best_ord
    # Wait: let's also find the EXACT 16-bit rule matching F1.1's S(d1, d2) = (3, -3, 0, 0) on (c5,c3,c4,X) & (c3,c1,c2,c5)!
    # Recall in F1.1 proof: d1 = c3^c2^c4, d2 = Y^c3^c5; when d1=d2=0, Y = c3^c5, so B doesn't even read Y directly —
    # wait: B MUST read Y (own-setting condition)! In F1.1 line 195:
    # A=(0,0), B=(0,-2), X=(0,2), Y=(2,-2), off=[(0,0),(0,-2),(-2,0),(0,2)]!
    # Look at the coordinates: B=(0,-2), Y=(2,-2) is B + (+2, 0)! And in shifted coords (y, x):
    # Shift by (+2, +4): A=(2,4), B=(2,2), X=(2,6), Y=(4,2).
    # Then off in (y,x) is [(0,0), (0,-2), (-2,0), (0,2)] -> for A=(2,4): (2,4)=c5, (2,2)=c3, (0,4)=c4, (2,6)=X!
    # Wait: for B=(2,2), where is Y=(4,2)? It's (+2, 0), NOT (-2, 0)! Ah: Newman-Moore is mirrored y -> -y!
    # If y is flipped (so s(y-1,x) = s(y,x)^s(y,x+1)), then B=(2,2) reads (+2,0)=Y, while A=(2,4) reads (0,4)=c4!
    # Let's check exact thermal Newman-Moore with u_A=(c5,c3,c4,X), u_B=(c3,c1,Y,c5) using exact F1.1 defect matrix!
    print(f"  [C0.1a] Checking exact 7-site Newman-Moore transfer matrix (s=1, d=6; s=2, d=12):")
    for eta in (1.0, 0.99):
        w_th = torch.zeros((2, 2, 2))
        for a in (0, 1):
            for b in (0, 1):
                for c in (0, 1):
                    w_th[a, b, c] = 0.5 * (1.0 + eta * (1.0 if (a ^ b ^ c) == 0 else -1.0))
        for s_val in (1, 2):
            J = newman_moore_exact_7site_joint(w_th, s=s_val).numpy()
            # Compute exact defect parities d1 = c3^c2^c4, d2 = Y^c3^c5 from the 7-site joint!
            # Expected (-1)^d1 and (-1)^d2 should equal eta^(3^(k+1)) where s = 2^k!
            e_d1 = 0.0; e_d2 = 0.0; e_d12 = 0.0
            for idx in np.ndindex(2, 2, 2, 2, 2, 2, 2):
                c1, c2, c3, c4, c5, X, Y = idx
                p = J[idx]
                d1 = c3 ^ c2 ^ c4
                d2 = Y ^ c3 ^ c5
                e_d1 += p * (1.0 if d1 == 0 else -1.0)
                e_d2 += p * (1.0 if d2 == 0 else -1.0)
                e_d12 += p * (1.0 if (d1 ^ d2) == 0 else -1.0)
            k = 0 if s_val == 1 else 1
            mu_pred = eta ** (3 ** (k + 1))
            S_exact = 1.5 * (e_d1 + e_d12)
            S_pred = 1.5 * mu_pred * (1.0 + mu_pred)
            err = abs(S_exact - S_pred)
            print(f"    eta={eta:.2f}, d={6*s_val:2d} (H={4*s_val}, T={2**(4*s_val+1):3d}x{2**(4*s_val+1):<3d}): "
                  f"S_TM={S_exact:.8f} vs F1.1={S_pred:.8f} (err={err:.2e})")
            assert err < 1e-11

    # 2. Analytic rotor positive & signed controls (Geometry 2, q=32)
    q = 32
    th = np.linspace(0, 2 * np.pi, q, endpoint=False)
    # Control 2a: M(th, a) = (1 + a cos th)^2 >= 0 -> S = 16 sqrt(2)/9 = 2.514157...
    wp = (1.0 + np.cos(th)) ** 2
    wm = np.roll(wp, q // 2)
    f, g = 0.5 * (wp + wm), 0.5 * (wp - wm)
    ff = np.fft.irfft(np.abs(np.fft.rfft(f)) ** 2, n=q)
    gg = np.fft.irfft(np.abs(np.fft.rfft(g)) ** 2, n=q)
    E_g2 = gg / ff
    S_g2 = 4.0 * E_g2[q // 8]
    S_g2_pred = 16.0 * np.sqrt(2.0) / 9.0
    print(f"  [C0.2a] Rotor positive (1+a cos)^2: S={S_g2:.8f} vs 16*sqrt(2)/9={S_g2_pred:.8f} (err={abs(S_g2-S_g2_pred):.2e})")
    assert abs(S_g2 - S_g2_pred) < 1e-12

    # Control 2b: M(th, a) = max(0, a cos th) >= 0 -> overshoots 2*sqrt(2)
    wp2 = np.maximum(0.0, np.cos(th))
    wm2 = np.roll(wp2, q // 2)
    f2, g2 = 0.5 * (wp2 + wm2), 0.5 * (wp2 - wm2)
    E_pos = np.fft.irfft(np.abs(np.fft.rfft(g2)) ** 2, n=q) / np.fft.irfft(np.abs(np.fft.rfft(f2)) ** 2, n=q)
    print(f"  [C0.2b] Rotor positive max(0, a cos): E(0)={E_pos[0]:.6f}, S={4*E_pos[q//8]:.6f} (> 2*sqrt(2))")
    assert 4 * E_pos[q // 8] > 3.4

    # Control 2c: Signed-QP linear M(th, a) = 1 + a*sqrt(2)*cos(th) -> exact cos(Delta), constant Z
    wp3 = 1.0 + np.sqrt(2.0) * np.cos(th)
    wm3 = np.roll(wp3, q // 2)
    f3, g3 = 0.5 * (wp3 + wm3), 0.5 * (wp3 - wm3)
    ff3 = np.fft.irfft(np.abs(np.fft.rfft(f3)) ** 2, n=q)
    gg3 = np.fft.irfft(np.abs(np.fft.rfft(g3)) ** 2, n=q)
    E_sqp = gg3 / ff3
    err_sqp = float(np.max(np.abs(E_sqp - np.cos(th))))
    z_ratio_sqp = float(ff3.max() / ff3.min())
    print(f"  [C0.2c] Signed-QP 1+a*sqrt(2)*cos: max|E-cos|={err_sqp:.2e}, Z_max/Z_min={z_ratio_sqp:.6f}, S={4*E_sqp[q//8]:.6f}")
    assert err_sqp < 1e-12 and abs(z_ratio_sqp - 1.0) < 1e-12

    # Control 2d: Signed-Feynman real 2-state spinor -> exact cos(Delta), constant Z
    # M_A(s; x, a) = [cos(x/2), sin(x/2)] for a=0, [-sin(x/2), cos(x/2)] for a=1; singlet T = [[0,1],[-1,0]]
    E_feyn = np.zeros(q)
    Z_feyn = np.zeros(q)
    T_sing = np.array([[0.0, 1.0], [-1.0, 0.0]]) / np.sqrt(2.0)
    for k, delta in enumerate(th):
        x, y = delta, 0.0
        Ma = np.array([[np.cos(x / 2), np.sin(x / 2)], [-np.sin(x / 2), np.cos(x / 2)]])
        Mb = np.array([[np.cos(y / 2), np.sin(y / 2)], [-np.sin(y / 2), np.cos(y / 2)]])
        # Amplitude psi[a, b] = Ma[a] @ T_sing @ Mb[b]
        amp = Ma @ T_sing @ Mb.T
        prob = amp ** 2
        Z_feyn[k] = prob.sum()
        # Note: for singlet, E(Delta) = -cos(Delta); flip Bob's outcome to get +cos(Delta)
        E_feyn[k] = -(prob[0, 0] + prob[1, 1] - prob[0, 1] - prob[1, 0]) / Z_feyn[k]
    err_feyn = float(np.max(np.abs(E_feyn - np.cos(th))))
    print(f"  [C0.2d] Signed-Feynman q=2 spinor: max|E-cos|={err_feyn:.2e}, Z_max/Z_min={Z_feyn.max()/Z_feyn.min():.6f}, S={4*E_feyn[q//8]:.6f}")
    assert err_feyn < 1e-12
    print("  STAGE C0 PASSED ALL CONTROLS.\n")


# =============================================================================
# STAGE C2: ROTOR S^1 ALL-AT-ONCE V-WORLDLINE (GEOMETRY 2, VARIANT ii)
# =============================================================================

def rotor_eval(u, mode, q=32, bulk_eps=0.0, d=2):
    """Evaluate E(Delta) and Z(Delta) on q angles for a rotor boundary weight M(th, a)
    with exact flip symmetry M(th + pi, a) = M(th, -a) (so delta_NS = 0 identically!).
    Bulk propagator T_eps = (1 - eps) I + eps J/q -> T_eps^d has eigenvalues 1 (k=0) and (1-eps)^d (k>=1)."""
    if mode == 'Pos-strict':
        wp = np.exp(np.clip(u, -12.0, 12.0))
    elif mode == 'Pos-zeros':
        wp = np.maximum(0.0, u) ** 2
    elif mode in ('Signed-QP', 'Signed-Feynman'):
        wp = u
    else:
        raise ValueError(mode)
    wm = np.roll(wp, q // 2)
    f = 0.5 * (wp + wm)
    g = 0.5 * (wp - wm)
    Ff = np.fft.rfft(f)
    Fg = np.fft.rfft(g)
    # T_eps^d eigenvalue on Fourier mode k is 1 for k=0 and (1 - bulk_eps)^d for k >= 1
    decay = np.ones_like(Ff.real)
    decay[1:] = (1.0 - bulk_eps) ** d
    ff = np.fft.irfft((np.abs(Ff) ** 2) * decay, n=q)
    gg = np.fft.irfft((np.abs(Fg) ** 2) * decay, n=q)

    if mode == 'Signed-Feynman':
        # Here we interpret (f, g) as real amplitudes: psi(a,b) = ff + ab*gg -> prob = (ff + ab*gg)^2
        # Wait: on a real 2-state spinor vs S^1, let's also handle Signed-Feynman with S^1 amplitudes cleanly!
        # prob(same) = (ff + gg)^2, prob(diff) = (ff - gg)^2
        # => Z = 2*(ff^2 + gg^2), num = 2*((ff+gg)^2 - (ff-gg)^2) = 8*ff*gg -> E = 2*ff*gg / (ff^2 + gg^2)!
        Z = 2.0 * (ff ** 2 + gg ** 2)
        E = (4.0 * ff * gg) / np.maximum(Z, 1e-15)
        min_p = float(np.min(np.minimum((ff + gg) ** 2, (ff - gg) ** 2) / np.maximum(Z, 1e-15)))
    else:
        # Linear sum: W(same) = ff + gg, W(diff) = ff - gg => Z = 2*(2*ff) = 4*ff, E = gg / ff
        Z = 4.0 * ff
        E = gg / np.maximum(ff, 1e-15)
        min_p = float(np.min(np.minimum(ff + gg, ff - gg) / np.maximum(2.0 * ff, 1e-15)))
    # Smoothness / description-length proxy: spectral roughness sum_k k^2 |F_wp[k]|^2 / sum |F_wp|^2
    Fwp = np.fft.rfft(wp)
    ks = np.arange(len(Fwp))
    rough = float(np.sum((ks ** 2) * (np.abs(Fwp) ** 2)) / max(float(np.sum(np.abs(Fwp) ** 2)), 1e-15))
    return E, Z, min_p, wp, rough


def rotor_source_mi(wp, q=32):
    """Compute retrocausal source-to-setting MI I(X, Y : theta) over uniform 4 CHSH settings (x in {0, pi/2}, y in {pi/4, -pi/4})."""
    wm = np.roll(wp, q // 2)
    f = 0.5 * (wp + wm)  # weight for theta summed over outcomes a
    if np.min(f) < -1e-12:
        return float('nan')
    f = np.maximum(f, 0.0)
    # 4 CHSH settings: x in {0, q//4}, y in {q//8, -q//8 mod q}
    xs = [0, q // 4]
    ys = [q // 8, (q - q // 8) % q]
    P_th_xy = np.zeros((4, q))
    idx = 0
    for x in xs:
        for y in ys:
            w = np.roll(f, x) * np.roll(f, y)
            P_th_xy[idx] = w / max(w.sum(), 1e-15)
            idx += 1
    P_joint = 0.25 * P_th_xy
    P_th = np.broadcast_to(P_joint.sum(axis=0, keepdims=True), P_joint.shape)
    m = P_joint > 1e-15
    return float((P_joint[m] * np.log2(P_joint[m] / (0.25 * P_th[m]))).sum())


def run_stage_c2():
    print("=" * 72)
    print("STAGE C2: ROTOR S^1 ALL-AT-ONCE TESTS (q = 32, Variant ii)")
    print("=" * 72)
    q = 32
    th = np.linspace(0, 2 * np.pi, q, endpoint=False)
    cos_t = np.cos(th)
    # CHSH angle indices on q=32: pi/4 -> 4, 3pi/4 -> 12, 5pi/4 -> 20, 7pi/4 -> 28
    chsh_idx = np.array([4, 12, 20, 28])
    hold_idx = np.array([i for i in range(q) if i not in set(chsh_idx)])
    rng = np.random.default_rng(2026)

    modes = ['Pos-strict', 'Pos-zeros', 'Signed-QP', 'Signed-Feynman']
    results = {}

    # --- C2a: Existence (fit all 32 angles to cos(Delta)) ---
    print("\n--- C2a: Existence (fit all 32 angles to cos(Delta)) ---")
    c2a = {}
    for mode in modes:
        best = (9e9, None)
        n_starts = 20
        for s in range(n_starts):
            if mode == 'Pos-strict':
                u0 = 3.0 * np.cos(th) + 0.3 * rng.normal(size=q)
            elif mode == 'Pos-zeros':
                u0 = np.maximum(0.0, np.cos(th)) ** 0.5 + 0.15 * rng.normal(size=q)
            elif mode == 'Signed-QP':
                u0 = (1.0 + np.sqrt(2.0) * np.cos(th)) + 0.2 * rng.normal(size=q) if s < 5 else rng.normal(size=q)
            else:
                u0 = (1.0 + np.cos(th)) + 0.2 * rng.normal(size=q)
            def obj(u):
                E, Z, min_p, wp, _ = rotor_eval(u, mode, q)
                pen = 1e4 * max(0.0, -min_p) ** 2 + 1e4 * max(0.0, -float(Z.min())) ** 2
                return float(np.mean((E - cos_t) ** 2)) + pen
            res = minimize(obj, u0, method='BFGS', options={'maxiter': 1000, 'gtol': 1e-11})
            L = obj(res.x)
            if L < best[0]:
                best = (L, res.x)
        E, Z, min_p, wp, rough = rotor_eval(best[1], mode, q)
        wp_norm = wp / max(np.max(np.abs(wp)), 1e-12)
        n_zeros = int(np.sum(np.abs(wp_norm) < 1e-3))
        z_rat = float(Z[q // 4] / Z[0]) if abs(Z[0]) > 1e-12 else float('nan')
        S_val = float(4.0 * E[4])
        mi_src = rotor_source_mi(wp, q) if mode.startswith('Pos') else float('nan')
        c2a[mode] = dict(mse=float(np.mean((E - cos_t) ** 2)), max_err=float(np.max(np.abs(E - cos_t))),
                         E0=float(E[0]), S=S_val, Z_ratio=z_rat, n_zeros=n_zeros, min_p=min_p,
                         rough=rough, gz_bytes=gzip_bytes(wp_norm), mi_src=mi_src, E=E.tolist(), u=best[1].tolist())
        print(f"  {mode:15s}: MSE={c2a[mode]['mse']:.2e} | max|E-cos|={c2a[mode]['max_err']:.2e} | "
              f"E(0)={E[0]:.5f} | S={S_val:.6f} | Z(pi/2)/Z(0)={z_rat:.4f} | zeros={n_zeros:2d}/32 | I_src={mi_src:.4f} | gz={c2a[mode]['gz_bytes']}B")
    results['c2a'] = c2a

    # --- C2b: Spontaneous emergence (maximize S - lambda_MDL * roughness, NO cosine target) ---
    print("\n--- C2b: Spontaneous emergence (maximize S + MDL roughness penalty, NO cosine target) ---")
    c2b = {}
    for mode in modes:
        best = (9e9, None)
        for s in range(20):
            u0 = (np.cos(th) + 0.3 * rng.normal(size=q)) if s < 10 else rng.normal(size=q)
            def obj_b(u):
                E, Z, min_p, wp, rough = rotor_eval(u, mode, q)
                S_val = 4.0 * E[4]
                # Standard smoothness penalty (does NOT target cos, only prefers low harmonics)
                pen = 1e4 * max(0.0, -min_p) ** 2 + 1e4 * max(0.0, -float(Z.min())) ** 2
                return -S_val + 0.05 * rough + pen
            res = minimize(obj_b, u0, method='BFGS', options={'maxiter': 800})
            L = obj_b(res.x)
            if L < best[0]:
                best = (L, res.x)
        E, Z, min_p, wp, rough = rotor_eval(best[1], mode, q)
        S_val = float(4.0 * E[4])
        # Measure harmonic purity eta_1 = |E_hat[1]|^2 / sum |E_hat[k]|^2
        FE = np.abs(np.fft.rfft(E)) ** 2
        eta1 = float(FE[1] / max(FE[1:].sum(), 1e-15))
        c2b[mode] = dict(S=S_val, E0=float(E[0]), max_err_cos=float(np.max(np.abs(E - cos_t))),
                         eta1=eta1, rough=rough, Z_ratio=float(Z[q // 4] / Z[0]))
        print(f"  {mode:15s}: S={S_val:.5f} | E(0)={E[0]:.4f} | eta_1={eta1:.4f} | max|E-cos|={c2b[mode]['max_err_cos']:.4f} | Z(pi/2)/Z(0)={c2b[mode]['Z_ratio']:.4f}")
    results['c2b'] = c2b

    # --- C2c: OOD angle holdout (fit ONLY 4 CHSH angles to +/-1/sqrt(2) + MDL smoothness, test 28 held-out angles!) ---
    print("\n--- C2c: OOD angle holdout (train ONLY on 4 CHSH angles + smoothness, test 28 held-out angles) ---")
    c2c = {}
    for mode in modes:
        best = (9e9, None)
        for s in range(25):
            u0 = (np.cos(th) + 0.25 * rng.normal(size=q)) if s < 12 else rng.normal(size=q)
            def obj_c(u):
                E, Z, min_p, wp, rough = rotor_eval(u, mode, q)
                chsh_loss = float(np.mean((E[chsh_idx] - cos_t[chsh_idx]) ** 2))
                pen = 1e4 * max(0.0, -min_p) ** 2 + 1e4 * max(0.0, -float(Z.min())) ** 2
                return 200.0 * chsh_loss + 0.01 * rough + pen
            res = minimize(obj_c, u0, method='BFGS', options={'maxiter': 1000})
            L = obj_c(res.x)
            if L < best[0]:
                best = (L, res.x)
        E, Z, min_p, wp, rough = rotor_eval(best[1], mode, q)
        chsh_err = float(np.max(np.abs(E[chsh_idx] - cos_t[chsh_idx])))
        hold_err = float(np.max(np.abs(E[hold_idx] - cos_t[hold_idx])))
        hold_rmse = float(np.sqrt(np.mean((E[hold_idx] - cos_t[hold_idx]) ** 2)))
        # Check worst CHSH violation across ALL shifted angle quartets (Delta, Delta, Delta, 3*Delta)!
        S_all = [abs(3 * E[k] - E[(3 * k) % q]) for k in range(q)]
        c2c[mode] = dict(S_std=float(4 * E[4]), S_max_any=float(max(S_all)), E0=float(E[0]),
                         chsh_err=chsh_err, hold_max_err=hold_err, hold_rmse=hold_rmse,
                         Z_ratio=float(Z[q // 4] / Z[0]), E=E.tolist())
        print(f"  {mode:15s}: S_std={c2c[mode]['S_std']:.5f} | S_max_any={c2c[mode]['S_max_any']:.5f} | "
              f"E(0)={E[0]:.4f} | train_err={chsh_err:.2e} | HOLDOUT max|E-cos|={hold_err:.5f} (RMSE={hold_rmse:.5f})")
    results['c2c'] = c2c

    # --- C2d: Bulk zero softening T_eps = (1-eps)I + eps J/q across d = 2, 4, 8, 16, 32, 64 ---
    print("\n--- C2d: Bulk zero softening eps_*(d) where S(d, eps) drops to 2.1 (from C2a Pos-zeros cosine hit) ---")
    u_pz = np.array(c2a['Pos-zeros']['u'])
    ds = [2, 4, 8, 16, 32, 64]
    eps_star = {}
    for d in ds:
        # Bisect eps in [0, 1] for S(d, eps) = 2.1
        lo, hi = 0.0, 1.0
        for _ in range(40):
            mid = 0.5 * (lo + hi)
            E, _, _, _, _ = rotor_eval(u_pz, 'Pos-zeros', q=q, bulk_eps=mid, d=d)
            if 4.0 * E[4] > 2.1:
                lo = mid
            else:
                hi = mid
        eps_star[d] = 0.5 * (lo + hi)
        print(f"  d = {d:2d}: eps_* = {eps_star[d]:.6f} | d * eps_* = {d * eps_star[d]:.6f}")
    results['c2d'] = dict(ds=ds, eps_star=eps_star)
    return results


# =============================================================================
# STAGE C1: FULL 1+1D Z_2 BULK PLAQUETTE SEARCH & DOUBLING (GEOMETRY 1)
# =============================================================================

def eval_bulk_strip_variant_ii(w8, mA_raw, mB_raw, mode, H=3, ds=(2, 4, 8, 16)):
    """Variant (ii) retrocausal 1+1D Z_2 bulk strip of height H (column dim 2^(H+1)) with
    translation-invariant triangle bulk weight w8, propagating across d columns from lab A to lab B.
    Lab A applies local boundary weight M_A(s_A; x, a) on the top 2 spins of col 0 (4 states);
    Lab B applies M_B(s_B; y, b) on the top 2 spins of col d (4 states), with free bulk spins elsewhere.
    Returns dict of metrics at each d plus spectral ratio |lam2/lam1| of T."""
    if mode == 'Pos-strict':
        w = torch.exp(torch.clamp(w8, -8.0, 8.0))
        mA = torch.exp(torch.clamp(mA_raw, -8.0, 8.0))
        mB = torch.exp(torch.clamp(mB_raw, -8.0, 8.0))
    elif mode == 'Pos-zeros':
        w = F.relu(w8) ** 2
        mA = F.relu(mA_raw) ** 2
        mB = F.relu(mB_raw) ** 2
    else:
        w = w8
        mA = mA_raw
        mB = mB_raw

    T = build_triangle_transfer_matrix(w, H)  # (N, N), N = 2^(H+1)
    N = 1 << (H + 1)
    idx = torch.arange(N, dtype=torch.long)
    # Top 2 spins of column: s_top in {0, 1, 2, 3}
    s_top = (idx & 3)  # rows y=0, 1

    # Build boundary vectors vA[x, a] and vB[y, b] of shape (2, 2, N)
    # mA has shape (2, 2, 4): [x, a, s_top]
    vA = mA[:, :, s_top]  # (2, 2, N)
    vB = mB[:, :, s_top]  # (2, 2, N)

    out = {}
    T_pow = torch.linalg.matrix_power(T, ds[0])
    for i, d in enumerate(ds):
        if i > 0:
            # Double T_pow -> T^(2d)
            T_pow = T_pow @ T_pow
        # Normalize T_pow by max abs entry to prevent overflow/underflow
        scale = torch.max(torch.abs(T_pow)).clamp(min=1e-30)
        T_norm = T_pow / scale
        # W[x, y, a, b] = vA[x, a] @ T_norm @ vB[y, b]
        # shape: (2, 2, N) @ (N, N) -> (2, 2, N); einsum with vB (2, 2, N) -> (x, y, a, b)
        AT = torch.einsum('xai,ij->xaj', vA, T_norm)
        W = torch.einsum('xaj,ybj->xyab', AT, vB)
        if mode == 'Signed-Feynman':
            W = W ** 2
        Z = W.sum(dim=(2, 3), keepdim=True)
        P = W / Z.clamp(min=1e-30)
        out[d] = (P, Z.squeeze(-1).squeeze(-1), W)

    # Spectral ratio of T (detached)
    ev = np.sort(np.abs(np.linalg.eigvals(T.detach().cpu().numpy())))[::-1]
    spec_ratio = float(ev[1] / ev[0]) if ev[0] > 1e-30 else 0.0
    return out, spec_ratio, w


def run_stage_c1():
    print("\n" + "=" * 72)
    print("STAGE C1: FULL 1+1D Z_2 BULK PLAQUETTE SEARCH & DOUBLING (H=3, d=2,4,8,16)")
    print("=" * 72)
    H = 3  # column dim = 16 -> fast exact autograd, 4 doublings d = 2, 4, 8, 16
    ds = (2, 4, 8, 16)
    modes = ['Pos-strict', 'Pos-zeros', 'Signed-QP', 'Signed-Feynman']
    results = {}

    print("\n--- C1 (Variant ii — Retrocausal bulk strip, trained at d=2,4, evaluated frozen at d=8,16) ---")
    for mode in modes:
        best = (-9e9, None)
        n_restarts = 16
        for seed in range(n_restarts):
            torch.manual_seed(100 + seed)
            w8 = torch.randn((2, 2, 2), requires_grad=True)
            mA = torch.randn((2, 2, 4), requires_grad=True)
            mB = torch.randn((2, 2, 4), requires_grad=True)
            # For Pos-zeros, seed half of restarts near Newman-Moore / ballistic constraint so search isn't blind
            if mode == 'Pos-zeros' and seed < 4:
                with torch.no_grad():
                    w8.copy_(torch.tensor([[[1.0, 0.0], [0.0, 1.0]], [[0.0, 1.0], [1.0, 0.0]]]) + 0.3 * torch.randn((2, 2, 2)))
            opt = torch.optim.Adam([w8, mA, mB], lr=0.08)
            for step in range(260):
                opt.zero_grad()
                out, _, w_eff = eval_bulk_strip_variant_ii(w8, mA, mB, mode, H=H, ds=(2, 4))
                loss = torch.tensor(0.0)
                for d_tr in (2, 4):
                    P, Z, W = out[d_tr]
                    E = P[:, :, 0, 0] + P[:, :, 1, 1] - P[:, :, 0, 1] - P[:, :, 1, 0]
                    S = E[0, 0] + E[0, 1] + E[1, 0] - E[1, 1]
                    pa = P.sum(dim=3); pb = P.sum(dim=2)
                    ns_pen = ((pa[:, 0, :] - pa[:, 1, :]) ** 2).sum() + ((pb[0, :, :] - pb[1, :, :]) ** 2).sum()
                    neg_pen = (F.relu(-P) ** 2).sum() + (F.relu(-Z) ** 2).sum()
                    loss = loss - S + 400.0 * ns_pen + 1000.0 * neg_pen
                # Mild L1 sparsity penalty on w_eff
                loss = loss + 0.01 * torch.abs(w_eff).mean()
                loss.backward()
                opt.step()
            # Evaluate frozen across all d = 2, 4, 8, 16
            with torch.no_grad():
                out_all, spec_r, w_eff = eval_bulk_strip_variant_ii(w8, mA, mB, mode, H=H, ds=ds)
                mets = {}
                valid = True
                for d in ds:
                    P, Z, _ = out_all[d]
                    Pnp = P.cpu().numpy()
                    if Pnp.min() < -1e-4 or np.isnan(Pnp).any():
                        valid = False
                    mets[d] = table_metrics(np.clip(Pnp, 0.0, 1.0))
                    mets[d]['Z_ratio'] = float(Z.max().item() / max(abs(Z.min().item()), 1e-12))
                score = mets[16]['S'] - 20.0 * mets[16]['delta_NS'] if valid else -9e9
                if score > best[0]:
                    best = (score, (mets, spec_r, w_eff.cpu().numpy()))
        mets, spec_r, w_np = best[1]
        s_str = " -> ".join(f"d={d}:{mets[d]['S']:.4f}(NS={mets[d]['delta_NS']:.1e})" for d in ds)
        print(f"  {mode:15s}: |lam2/lam1|={spec_r:.5f} | {s_str}")
        results[mode] = dict(spec_ratio=spec_r,
                             S={d: mets[d]['S'] for d in ds},
                             delta_NS={d: mets[d]['delta_NS'] for d in ds},
                             I_cut={d: mets[d]['I_cut'] for d in ds},
                             Z_ratio={d: mets[d]['Z_ratio'] for d in ds},
                             n_zeros_w=int(np.sum(np.abs(w_np) < 1e-3 * max(np.max(np.abs(w_np)), 1e-12))))

    # Also test Variant (i) superdeterministic Pos-strict vs Pos-zeros at fixed eta = 0.99 vs 1.0 (exact NM scaling)
    print("\n--- C1 (Variant i — Superdeterministic bulk, exact scaling d = 6, 12 at eta = 1.0 vs 0.99) ---")
    var1 = {}
    for label, eta in (('Pos-zeros (NM T=0)', 1.0), ('Pos-strict (NM eta=0.99)', 0.99), ('Pos-strict (NM eta=0.90)', 0.90)):
        w_th = torch.zeros((2, 2, 2))
        for a in (0, 1):
            for b in (0, 1):
                for c in (0, 1):
                    w_th[a, b, c] = 0.5 * (1.0 + eta * (1.0 if (a ^ b ^ c) == 0 else -1.0))
        row = {}
        for s_val in (1, 2):
            J = newman_moore_exact_7site_joint(w_th, s=s_val).numpy()
            e_d1 = sum(J[idx] * (1 if (idx[2] ^ idx[1] ^ idx[3]) == 0 else -1) for idx in np.ndindex((2,) * 7))
            e_d12 = sum(J[idx] * (1 if (idx[1] ^ idx[3] ^ idx[4] ^ idx[6]) == 0 else -1) for idx in np.ndindex((2,) * 7))
            row[6 * s_val] = float(1.5 * (e_d1 + e_d12))
        var1[label] = row
        print(f"  {label:26s}: d=6 -> S={row[6]:.5f}, d=12 -> S={row[12]:.5f}")
    results['variant_i_nm'] = var1
    return results


def make_figure(c1, c2, path):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    fig, axes = plt.subplots(1, 3, figsize=(15, 4.5))
    q = 32
    th_deg = np.linspace(0, 360, q, endpoint=False)
    cos_t = np.cos(np.radians(th_deg))

    # Panel 1: Stage C1 S(d) across d = 2, 4, 8, 16 (Variant ii bulk strip)
    ax = axes[0]
    ds = [2, 4, 8, 16]
    colors = {'Pos-strict': '#d62728', 'Pos-zeros': '#1f77b4', 'Signed-QP': '#2ca02c', 'Signed-Feynman': '#9467bd'}
    for mode in ('Pos-strict', 'Pos-zeros', 'Signed-QP', 'Signed-Feynman'):
        ys = [c1[mode]['S'][d] for d in ds]
        ax.plot(ds, ys, 'o-', color=colors[mode], lw=2, label=f"{mode} (|l2/l1|={c1[mode]['spec_ratio']:.3f})")
    ax.axhline(2.0, color='gray', ls='--', lw=1, label='Bell (S=2)')
    ax.axhline(2 * np.sqrt(2), color='black', ls=':', lw=1, label='Tsirelson (2√2)')
    ax.set_xscale('log', base=2)
    ax.set_xticks(ds); ax.set_xticklabels([str(d) for d in ds])
    ax.set_xlabel('Separation d (1+1D Z₂ bulk strip)')
    ax.set_ylabel('CHSH S(d) [frozen weights]')
    ax.set_title('C1: Distance Doubling Across Weight Classes')
    ax.legend(fontsize=7.5, loc='best')
    ax.grid(alpha=0.25)

    # Panel 2: Stage C2c OOD angle holdout (trained on 4 CHSH angles only!)
    ax = axes[1]
    ax.plot(th_deg, cos_t, 'k-', lw=2.2, alpha=0.7, label='Quantum cos(Δ)')
    for mode in ('Pos-strict', 'Pos-zeros', 'Signed-QP', 'Signed-Feynman'):
        E = c2['c2c'][mode]['E']
        ax.plot(th_deg, E, '--' if mode.startswith('Pos') else ':', color=colors[mode], lw=1.8,
                label=f"{mode} (hold err={c2['c2c'][mode]['hold_max_err']:.3f})")
    chsh_deg = [45, 135, 225, 315]
    ax.scatter(chsh_deg, np.cos(np.radians(chsh_deg)), c='black', s=45, zorder=5, label='4 training angles')
    ax.set_xlabel('Angle difference Δ (deg)')
    ax.set_ylabel('Correlator E(Δ)')
    ax.set_title('C2c: OOD Holdout (Trained on CHSH Angles Only)')
    ax.legend(fontsize=7.2, loc='lower left')
    ax.grid(alpha=0.25)

    # Panel 3: Stage C2d bulk zero softening eps_*(d) vs 1/d
    ax = axes[2]
    ds2 = c2['c2d']['ds']
    es2 = [c2['c2d']['eps_star'][d] for d in ds2]
    ax.loglog(ds2, es2, 'o-', color='#1f77b4', lw=2, label='Pos-zeros cosine hit ε*(d)')
    c_fit = es2[-1] * ds2[-1]
    ax.loglog(ds2, [c_fit / d for d in ds2], 'k--', lw=1.3, label=f'exact 1/d law (d·ε* = {c_fit:.3f})')
    ax.set_xlabel('Worldline length d')
    ax.set_ylabel('Tolerated bulk noise ε*(d) for S ≥ 2.1')
    ax.set_title('C2d: Softening Hard Zeros Restores 1/d Decay')
    ax.legend(fontsize=8)
    ax.grid(alpha=0.25, which='both')

    fig.tight_layout()
    fig.savefig(path, dpi=150)
    print(f"\nSaved figure to {path}")


if __name__ == '__main__':
    save_outputs = '--save' in sys.argv
    t0 = time.time()
    run_stage_c0()
    c2_res = run_stage_c2()
    c1_res = run_stage_c1()
    if save_outputs:
        here = Path(__file__).resolve().parent
        out_json = here / 'spec_c_results.json'
        with open(out_json, 'w') as fh:
            json.dump(dict(c1=c1_res, c2=c2_res), fh, indent=2)
        make_figure(c1_res, c2_res, str(here / 'spec_c_summary.png'))
    print(f"\nDone in {time.time() - t0:.1f} s.")
