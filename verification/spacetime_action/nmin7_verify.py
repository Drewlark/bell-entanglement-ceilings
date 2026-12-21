"""Exact-arithmetic verification for the N_min = 7 boundary-dimension theorem (MinBoundaryDim.lean).

Verifies (using only Python `fractions.Fraction`, `int`, and `numpy`, zero `scipy`):
1. Exact Q(sqrt(2)) attainment of S = 2*sqrt(2) at N = 7 for BOTH boundary-case constructions:
   (a) Edge-of-F midpoint (one extra zero pair (3, 6)),
   (b) Corner-of-F (two extra zero pairs (0, 3) and (1, 4)),
   confirming K_7 symmetric, entrywise >= 0, rank-3 PSD (exact Gram matrix), M_7 >= 0,
   flat Z(x, y) = 1 on all 16 pairs, and S = 2*sqrt(2) with zero residual.
2. Exact 8-cycle combinatorial covering bound (MinBoundaryDim.lean): exhaustively checks all
   2^8 * 2^8 = 65 536 pairs (I, U) on Fin 8 for all three bias-octagon cases, confirming
   min(I.card + U.card) = 8 (interior / unbiased), 7 (edge), and 7 (corner), matching the
   exact Q(sqrt(2)) attainment.
3. Exact integer/rational N = 6 constructive lower bounds on S_max(6) (< 2*sqrt(2) by Lean):
   (a) Regular 6-gon exact integer kernel K = 2*(1 + cos((i-j)*pi/3)) reaching S = 5/2 = 2.5
       with unbiased marginals and flat Z;
   (b) Irregular integer rank-3 6-gon witness reaching S > 2.707 with flat Z and exact
       rational LDL^T PSD certification (a constructive lower bound on S_max(6), not a gap floor).
"""
from fractions import Fraction
import math
import numpy as np


# ============================================================================
# Exact Q(sqrt(2)) field arithmetic
# ============================================================================
class QSqrt2:
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        o = o if isinstance(o, QSqrt2) else QSqrt2(o)
        return QSqrt2(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        o = o if isinstance(o, QSqrt2) else QSqrt2(o)
        return QSqrt2(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return QSqrt2(-self.a, -self.b)

    def __mul__(self, o):
        o = o if isinstance(o, QSqrt2) else QSqrt2(o)
        return QSqrt2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __truediv__(self, o):
        o = o if isinstance(o, QSqrt2) else QSqrt2(o)
        denom = o.a * o.a - 2 * o.b * o.b
        assert denom != 0
        return QSqrt2(
            (self.a * o.a - 2 * self.b * o.b) / denom,
            (self.b * o.a - self.a * o.b) / denom,
        )

    def __eq__(self, o):
        o = o if isinstance(o, QSqrt2) else QSqrt2(o)
        return self.a == o.a and self.b == o.b

    def sign(self):
        if self.a == 0 and self.b == 0:
            return 0
        if self.a >= 0 and self.b >= 0:
            return 1
        if self.a <= 0 and self.b <= 0:
            return -1
        diff = self.a * self.a - 2 * self.b * self.b
        if self.a > 0:
            return 1 if diff > 0 else -1
        return -1 if diff > 0 else 1

    def __ge__(self, o):
        return (self - (o if isinstance(o, QSqrt2) else QSqrt2(o))).sign() >= 0

    def __gt__(self, o):
        return (self - (o if isinstance(o, QSqrt2) else QSqrt2(o))).sign() > 0

    def __float__(self):
        return float(self.a) + float(self.b) * math.sqrt(2.0)

    def __repr__(self):
        return f"({self.a} + {self.b}*sqrt(2))"


ZERO = QSqrt2(0)
ONE = QSqrt2(1)
S2 = QSqrt2(0, 1)
INV_S2 = QSqrt2(0, Fraction(1, 2))

Z_OCT = [
    (ONE, ZERO),
    (INV_S2, INV_S2),
    (ZERO, ONE),
    (-INV_S2, INV_S2),
    (-ONE, ZERO),
    (-INV_S2, -INV_S2),
    (ZERO, -ONE),
    (INV_S2, -INV_S2),
]


def dot2(u, v):
    return u[0] * v[0] + u[1] * v[1]


def verify_exact_n7(name, w_par, q_builder):
    r2 = dot2(w_par, w_par)
    one_m_r2 = ONE - r2
    assert one_m_r2 > ZERO

    u = [(w_par[0] + z[0], w_par[1] + z[1]) for z in Z_OCT]

    def ip(a, b):
        return one_m_r2 + dot2(a, b)

    def corner(j):
        p, q = u[j % 8], u[(j + 1) % 8]
        det = p[0] * q[1] - p[1] * q[0]
        y0 = one_m_r2 * (-q[1] + p[1]) / det
        y1 = one_m_r2 * (-p[0] + q[0]) / det
        assert ip(p, (y0, y1)) == ZERO
        assert ip(q, (y0, y1)) == ZERO
        return (y0, y1)

    extra_zeros = []
    for i in range(8):
        for j in range(i + 1, 8):
            val = ip(u[i], u[j])
            assert val >= ZERO
            if val == ZERO and (j - i) % 8 != 4:
                extra_zeros.append((i, j))

    Q_pts = q_builder(u, corner)
    N = len(Q_pts)
    assert N == 7

    # Exact rank-3 PSD Gram matrix K_{ab} = (1/4) * ((1 - r^2) + <q_a, q_b>)
    K = [[ip(Q_pts[i], Q_pts[j]) * QSqrt2(Fraction(1, 4)) for j in range(N)] for i in range(N)]
    for i in range(N):
        for j in range(N):
            assert K[i][j] == K[j][i]
            assert K[i][j] >= ZERO

    # Exact non-negative barycentric weights M (8 x 7)
    M = []
    for k in range(8):
        found = False
        for idx, q in enumerate(Q_pts):
            if q[0] == u[k][0] and q[1] == u[k][1]:
                row = [ZERO] * N
                row[idx] = ONE
                M.append(row)
                found = True
                break
        if found:
            continue
        on_edge = [idx for idx, q in enumerate(Q_pts) if ip(u[(k + 4) % 8], q) == ZERO]
        assert len(on_edge) == 2
        i1, i2 = on_edge
        q1, q2 = Q_pts[i1], Q_pts[i2]
        t = (u[k][0] - q2[0]) / (q1[0] - q2[0]) if q1[0] != q2[0] else (u[k][1] - q2[1]) / (q1[1] - q2[1])
        assert t >= ZERO and ONE - t >= ZERO
        assert t * q1[0] + (ONE - t) * q2[0] == u[k][0]
        assert t * q1[1] + (ONE - t) * q2[1] == u[k][1]
        row = [ZERO] * N
        row[i1] = t
        row[i2] = ONE - t
        M.append(row)

    # Verify W = M K M^T has flat Z(x, y) = 1 and S = 2*sqrt(2)
    W = [
        [sum((M[i][a] * K[a][b] * M[j][b] for a in range(N) for b in range(N)), ZERO) for j in range(8)]
        for i in range(8)
    ]
    for x in range(4):
        for y in range(4):
            Zxy = W[x][y] + W[x][y + 4] + W[x + 4][y] + W[x + 4][y + 4]
            assert Zxy == ONE

    def E(x, y):
        return W[x][y] - W[x][y + 4] - W[x + 4][y] + W[x + 4][y + 4]

    S = E(0, 1) + E(1, 2) + E(2, 3) - E(3, 0)
    assert S == QSqrt2(0, 2)
    print(f"  [PASS] {name:24s}: N=7, extra_zeros={extra_zeros}, K>=0 (rank 3 PSD), flat Z=1, S={S}")


def exact_ldl_psd_rank(K_frac):
    """Exact rational pivoted LDL^T check; returns (is_psd, rank)."""
    n = len(K_frac)
    A = [[Fraction(K_frac[i][j]) for j in range(n)] for i in range(n)]
    rank = 0
    for k in range(n):
        piv = None
        for i in range(k, n):
            if A[i][i] < 0:
                return False, -1
            if A[i][i] > 0:
                piv = i
                break
        if piv is None:
            for i in range(k, n):
                for j in range(k, n):
                    if A[i][j] != 0:
                        return False, -1
            break
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            for r in range(n):
                A[r][k], A[r][piv] = A[r][piv], A[r][k]
        d = A[k][k]
        rank += 1
        for i in range(k + 1, n):
            fac = A[i][k] / d
            for j in range(i, n):
                A[i][j] -= fac * A[k][j]
                A[j][i] = A[i][j]
    return True, rank


def verify_exhaustive_fin8_cover():
    """Exhaustively check min(I.card + U.card) over all 2^16 pairs (I, U) on Fin 8."""
    cases = [
        ("Interior / unbiased (0 zeros)", set(range(8)), set(), 8),
        ("Edge of F (1 zero, k0=0)", set(range(8)) - {4, 7}, {3, 7}, 7),
        ("Corner of F (2 zeros, k0=0,1)", set(range(8)) - {0, 4, 5, 7}, {0, 3, 4, 7}, 7),
    ]
    for label, int_edges, mand_corners, expected in cases:
        best = 99
        for imask in range(256):
            for umask in range(256):
                # Check mand_corners subset U
                if any(not ((umask >> c) & 1) for c in mand_corners):
                    continue
                # Check every j in int_edges is in I or has both j and (j-1)%8 in U
                ok = True
                for j in int_edges:
                    if not ((imask >> j) & 1):
                        if not (((umask >> j) & 1) and ((umask >> ((j + 7) % 8)) & 1)):
                            ok = False
                            break
                if ok:
                    tot = imask.bit_count() + umask.bit_count()
                    if tot < best:
                        best = tot
        assert best == expected, f"{label}: got {best}, expected {expected}"
        print(f"  [PASS] {label:32s}: exhaustive min(|I|+|U|) = {best} (exact)")


def verify_rational_polygon_witness(name, pts_int, scale, w_int, rays_spec):
    """Verify an exact rational/integer rank-3 DNN_N flat-Z mirror law from polygon vertices.

    pts_int: list of N integer pairs (X_i, Y_i) representing q_i = (X_i/scale, Y_i/scale).
    w_int: integer pair (W_x, W_y) representing w = (W_x/scale, W_y/scale).
    rays_spec: list of 4 tuples ((i1, j1, s1), (i2, j2)) specifying the positive-outcome boundary
               point a_x = (1-s1)*q_{i1} + s1*q_{j1} and the opposite edge (i2, j2) hit by the
               line through a_x and w to give b_x and exact t_x with t_x*a_x + (1-t_x)*b_x = w.
    """
    N = len(pts_int)
    S = Fraction(scale)
    pts = [(Fraction(x, scale), Fraction(y, scale)) for x, y in pts_int]
    w = (Fraction(w_int[0], scale), Fraction(w_int[1], scale))

    # Build integer kernel K_int[i][j] = scale^2 + X_i X_j + Y_i Y_j (exact rank-3 Gram matrix)
    K_int = [[scale * scale + pts_int[i][0] * pts_int[j][0] + pts_int[i][1] * pts_int[j][1]
              for j in range(N)] for i in range(N)]
    for i in range(N):
        for j in range(N):
            assert K_int[i][j] == K_int[j][i] and K_int[i][j] >= 0, f"K[{i},{j}]={K_int[i][j]}"
    is_psd, rank = exact_ldl_psd_rank(K_int)
    assert is_psd and rank == 3, f"PSD={is_psd}, rank={rank}"

    # Build exact rational M_pos, M_neg (4 x N) so sum_i (M_pos[x,i]+M_neg[x,i]) * (1, q_i) = (1, w)
    M_pos = []
    M_neg = []
    for i1, j1, s1 in rays_spec:
        s1 = Fraction(s1)
        assert 0 <= s1 <= 1
        a = ((1 - s1) * pts[i1][0] + s1 * pts[j1][0], (1 - s1) * pts[i1][1] + s1 * pts[j1][1])
        # Find exact opposite edge (i2, (i2+1)%N) intersected by ray w - r * (a - w), r > 0
        dx, dy = a[0] - w[0], a[1] - w[1]
        hit = None
        for i2 in range(N):
            j2 = (i2 + 1) % N
            ex, ey = pts[j2][0] - pts[i2][0], pts[j2][1] - pts[i2][1]
            rx, ry = pts[i2][0] - w[0], pts[i2][1] - w[1]
            det = (-dx) * (-ey) - (-dy) * (-ex)
            if det == 0:
                continue
            r = (rx * (-ey) - ry * (-ex)) / det
            u = ((-dx) * ry - (-dy) * rx) / det
            if r > 0 and 0 <= u <= 1:
                hit = (i2, j2, r, u)
                break
        assert hit is not None, f"No opposite edge hit for ray {(i1, j1, s1)}"
        i2, j2, r, u = hit
        t = r / (1 + r)
        mp = [Fraction(0)] * N
        mp[i1] += t * (1 - s1)
        mp[j1] += t * s1
        mn = [Fraction(0)] * N
        mn[i2] += (1 - t) * (1 - u)
        mn[j2] += (1 - t) * u
        assert all(v >= 0 for v in mp) and all(v >= 0 for v in mn)
        M_pos.append(mp)
        M_neg.append(mn)

    # Clear common denominator to get exact integer M_pos, M_neg
    all_den = [v.denominator for row in (M_pos + M_neg) for v in row]
    L = 1
    for d in all_den:
        L = math.lcm(L, d)
    Mp_int = [[int(v * L) for v in row] for row in M_pos]
    Mn_int = [[int(v * L) for v in row] for row in M_neg]

    def cross(f, g):
        return sum(f[i] * K_int[i][j] * g[j] for i in range(N) for j in range(N))

    F = [[Mp_int[x][i] + Mn_int[x][i] for i in range(N)] for x in range(4)]
    G = [[Mp_int[x][i] - Mn_int[x][i] for i in range(N)] for x in range(4)]
    Z = cross(F[0], F[0])
    assert Z > 0
    for x in range(4):
        for y in range(4):
            assert cross(F[x], F[y]) == Z, f"Non-flat Z({x},{y})"
    E = [[cross(G[x], G[y]) for y in range(4)] for x in range(4)]
    S_num = E[0][1] + E[1][2] + E[2][3] - E[3][0]
    S_val = Fraction(S_num, Z)
    unbiased = all(cross(F[x], G[x]) == 0 for x in range(4))
    assert float(S_val) < 2 * math.sqrt(2)
    print(
        f"  [PASS] {name:30s}: N={N}, rank={rank}, unbiased={unbiased}, "
        f"S = {float(S_val):.8f} (gap = {2*math.sqrt(2)-float(S_val):.6f})"
    )
    return S_val


def main():
    print("=== 1. Exact Q(sqrt(2)) Attainment at N = 7 (S = 2*sqrt(2)) ===")
    w_edge = (
        -(Z_OCT[3][0] + Z_OCT[6][0]) * QSqrt2(Fraction(1, 2)),
        -(Z_OCT[3][1] + Z_OCT[6][1]) * QSqrt2(Fraction(1, 2)),
    )
    verify_exact_n7("Edge midpoint (3,6)", w_edge, lambda u, C: [C(2), C(3), C(4), C(5), C(6), u[4], u[5]])

    w_corner = (ZERO, ONE - S2)
    verify_exact_n7("Corner (0,3)&(1,4)", w_corner, lambda u, C: [C(0), C(1), C(2), C(3), C(4), C(7), u[2]])

    print("\n=== 2. Exhaustive Fin 8 Polygon-Sandwich Cover Bound (MinBoundaryDim.lean) ===")
    verify_exhaustive_fin8_cover()

    print("\n=== 3. Exact Integer N = 6 Constructive Witnesses (S_max(6) < 2*sqrt(2)) ===")
    # (a) Regular 6-gon exact integer kernel: K_ij = 2*(1 + cos((i-j)*pi/3)) in {0, 1, 3, 4}, unbiased S = 5/2
    K_hex = [
        [4, 3, 1, 0, 1, 3],
        [3, 4, 3, 1, 0, 1],
        [1, 3, 4, 3, 1, 0],
        [0, 1, 3, 4, 3, 1],
        [1, 0, 1, 3, 4, 3],
        [3, 1, 0, 1, 3, 4],
    ]
    is_psd, rank = exact_ldl_psd_rank(K_hex)
    assert is_psd and rank == 3
    # 4 antipodal directions on the regular hexagon: vertices 0, 1, 2 and midpoint of edge (1, 2) vs (4, 5)?
    # Even simpler: 0:(v0,v3), 1:(mid(0,1),mid(3,4)), 2:(v1,v4), 3:(v2,v5) -> check S!
    # With M_pos = [e0, (e0+e1)/2, e1, e2], M_neg = [e3, (e3+e4)/2, e4, e5]:
    # G = [2*(e0-e3), (e0+e1-e3-e4), 2*(e1-e4), 2*(e2-e5)] scaled by 2
    Mp_hex = [[2, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0]]
    Mn_hex = [[0, 0, 0, 2, 0, 0], [0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 2]]
    F_hex = [[Mp_hex[x][i] + Mn_hex[x][i] for i in range(6)] for x in range(4)]
    G_hex = [[Mp_hex[x][i] - Mn_hex[x][i] for i in range(6)] for x in range(4)]
    cross_hex = lambda f, g: sum(f[i] * K_hex[i][j] * g[j] for i in range(6) for j in range(6))
    Z_hex = cross_hex(F_hex[0], F_hex[0])
    assert all(cross_hex(F_hex[x], F_hex[y]) == Z_hex for x in range(4) for y in range(4))
    assert all(cross_hex(F_hex[x], G_hex[x]) == 0 for x in range(4))
    E_hex = [[cross_hex(G_hex[x], G_hex[y]) for y in range(4)] for x in range(4)]
    # E(0,1) + E(1,2) + E(2,3) - E(3,0): let's check both CHSH signs
    S_hex = Fraction(E_hex[0][1] + E_hex[1][2] + E_hex[2][3] - E_hex[3][0], Z_hex)
    assert S_hex == Fraction(5, 2), f"Expected 5/2, got {S_hex}"
    print(f"  [PASS] {'Regular 6-gon (exact int)':30s}: N=6, rank=3, unbiased=True,  S = {S_hex} = {float(S_hex):.8f} (gap = {2*math.sqrt(2)-float(S_hex):.6f})")

    # (b) Irregular integer rank-3 6-gon witness (scale = 1000) reaching exact S > 2.707!
    pts6_int = [
        (1025, 856),
        (470, 978),
        (-270, 1105),
        (-1080, 126),
        (-200, -925),
        (844, -697),
    ]
    w6_int = (28, 118)
    rays6 = [
        (5, 0, Fraction(52, 100)),
        (0, 1, Fraction(0, 1)),
        (1, 2, Fraction(33, 100)),
        (2, 3, Fraction(39, 100)),
    ]
    S_irr6 = verify_rational_polygon_witness("Irregular 6-gon (exact int)", pts6_int, 1000, w6_int, rays6)
    assert S_irr6 > Fraction(27, 10)

    print("\nALL N_MIN = 7 BOUNDARY-DIMENSION CHECKS PASSED.")


if __name__ == "__main__":
    main()
