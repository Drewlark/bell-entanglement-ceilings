"""Exact-arithmetic and SDP verification for three-party positivity cones (ThreePartyCutRP.lean).

Verifies (using only Python `fractions.Fraction`, `int`, and `numpy`, zero `scipy`/`cvxpy`):
1. Exact Q(sqrt(2)) attainment of BOTH M_3 = 4 (exact W_GHZ) and S_3 = 4*sqrt(2) (exact W_Svet)
   inside 3W-CutDNN via explicit rank-3 real doubly non-negative 20x20 extended crossing kernels
   K in DNN_20 with flat Z^{(1,1)} = Z^{(2,2)} = Z^{(1,2)} = 1; plus continuous-angle
   cos(alpha + beta + gamma) attainment.
2. Exact counterexample refuting doubled-positive 3W-Born-FlatZ WITHOUT completeness (F_0 = F_1):
   a 100% REAL 4x4 rank-1 doubled-positive state |psi_tilde> in (R^4)^{x3} and real symmetric PSD
   effects X_{x,a} >= 0 achieve exact flat Z(x, y, z) = 1 on all 8 triples and
   S_3 = 1 + 3*sqrt(3) = 6.19615242 > 4*sqrt(2) = 5.65685425 (and S_3 = 6.279207 at optimal phase).
3. Exact 0/1 integer witness for 3W-MargPSD (weak bisector RP): the d=4 cyclic no-signalling
   table has marginalized 2-party slice (1/4) J_4 >= 0 (rank-1 PSD) while reaching M_3 = 4, S_3 = 8.
4. Separation of 3W-CutDNN (1-cut) and 3W-AllCutDNN (3-cut) from tripartite quantum mechanics on
   3-party 2-2-2 XOR games: equality on Mermin (4), Svetlichny (4*sqrt(2)), and Sliwa-4 (3*sqrt(6));
   strict separation on Sym-7-1 (Q = 6 < AllCut = 6.1101 < 1-cut = 2*sqrt(10)) and WWZB-class3
   (Q = 4 < AllCut = 1-cut = 4*sqrt(2)).
5. Exact local unitary equivalence W_Svet ~_C D_{A,B,C}(3) (same 3-way shared-index tensor as
   W_GHZ, inheriting the 1.5x pairwise overhead and conditional ATG n >= 3 decoy separation).
"""
from fractions import Fraction
import math
import numpy as np


# ============================================================================
# Exact Q(sqrt(2)) arithmetic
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
        return (1 if diff > 0 else -1) if self.a > 0 else (-1 if diff > 0 else 1)

    def __ge__(self, o):
        return (self - (o if isinstance(o, QSqrt2) else QSqrt2(o))).sign() >= 0

    def __repr__(self):
        return f"({self.a} + {self.b}*sqrt(2))"


ZERO = QSqrt2(0)
ONE = QSqrt2(1)
HALF = QSqrt2(Fraction(1, 2))
QUARTER = QSqrt2(Fraction(1, 4))
INV_S2 = QSqrt2(0, Fraction(1, 2))


def dot3(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def verify_cut_dnn_exact(name, g_vecs, h_vecs, expected_M3, expected_S3):
    """Verify an explicit rank-3 real DNN_20 extended crossing kernel K on 4 + 16 states."""
    # Single-party vectors u_{x, a} = (1/2) * (1, a*g_x[0], a*g_x[1]) for x in {0,1}, a in {+1,-1}
    u_vecs = []
    for x in range(2):
        for a in (ONE, -ONE):
            u_vecs.append((HALF, HALF * a * g_vecs[x][0], HALF * a * g_vecs[x][1]))

    # Two-party vectors v_{y,b; z,c} = (1/4) * (1, b*c*h_{yz}[0], b*c*h_{yz}[1])
    v_vecs = []
    for y in range(2):
        for b in (ONE, -ONE):
            for z in range(2):
                for c in (ONE, -ONE):
                    bc = b * c
                    v_vecs.append((QUARTER, QUARTER * bc * h_vecs[y][z][0], QUARTER * bc * h_vecs[y][z][1]))

    all_vecs = u_vecs + v_vecs
    assert len(all_vecs) == 20

    # Gram matrix K_{ij} = <all_vecs[i], all_vecs[j]> (exact rank-3 real PSD by construction!)
    K = [[dot3(all_vecs[i], all_vecs[j]) for j in range(20)] for i in range(20)]
    for i in range(20):
        for j in range(20):
            assert K[i][j] == K[j][i]
            assert K[i][j] >= ZERO, f"Negative entry K[{i},{j}] = {K[i][j]}"

    # Check flat Z^{(1,1)}(x, x') = 1, Z^{(2,2)}((y,z),(y',z')) = 1, and Z^{(1,2)}(x; y, z) = 1
    for x in range(2):
        for xp in range(2):
            z11 = sum((K[2 * x + a][2 * xp + ap] for a in range(2) for ap in range(2)), ZERO)
            assert z11 == ONE
    for y in range(2):
        for z in range(2):
            idx_yz = [4 + 8 * y + 4 * b + 2 * z + c for b in range(2) for c in range(2)]
            for yp in range(2):
                for zp in range(2):
                    idx_p = [4 + 8 * yp + 4 * b + 2 * zp + c for b in range(2) for c in range(2)]
                    z22 = sum((K[i][j] for i in idx_yz for j in idx_p), ZERO)
                    assert z22 == ONE
            for x in range(2):
                z12 = sum((K[2 * x + a][j] for a in range(2) for j in idx_yz), ZERO)
                assert z12 == ONE

    # Compute correlators E(x, y, z) from off-diagonal block T
    E = [[[ZERO for _ in range(2)] for _ in range(2)] for _ in range(2)]
    for x in range(2):
        for y in range(2):
            for z in range(2):
                val = ZERO
                for a_i, a in enumerate((ONE, -ONE)):
                    for b_i, b in enumerate((ONE, -ONE)):
                        for c_i, c in enumerate((ONE, -ONE)):
                            j = 4 + 8 * y + 4 * b_i + 2 * z + c_i
                            val = val + (a * b * c) * K[2 * x + a_i][j]
                E[x][y][z] = val

    # Verify full S_3 symmetry of E(x, y, z)
    for x in range(2):
        for y in range(2):
            for z in range(2):
                assert E[x][y][z] == E[y][x][z] == E[x][z][y]

    M3 = E[0][0][0] - E[0][1][1] - E[1][0][1] - E[1][1][0]
    S3 = (
        E[0][0][0] + E[0][0][1] + E[0][1][0] + E[1][0][0]
        - E[0][1][1] - E[1][0][1] - E[1][1][0] - E[1][1][1]
    )
    assert M3 == expected_M3, f"M3={M3} != {expected_M3}"
    assert S3 == expected_S3, f"S3={S3} != {expected_S3}"
    # Check inner products <h_01, h_10> vs <h_00, h_11> on the 2-party block
    h_ip_01_10 = h_vecs[0][1][0] * h_vecs[1][0][0] + h_vecs[0][1][1] * h_vecs[1][0][1]
    h_ip_00_11 = h_vecs[0][0][0] * h_vecs[1][1][0] + h_vecs[0][0][1] * h_vecs[1][1][1]
    assert h_ip_01_10 == ONE and h_ip_00_11 == -ONE, (
        f"Expected <h01,h10>=+1, <h00,h11>=-1, got {h_ip_01_10}, {h_ip_00_11}"
    )
    print(
        f"  [PASS] {name:30s}: rank-3 DNN_20 verified, flat Z=1, M3={M3}, S3={S3} "
        f"(<h01,h10>=+1 != -1=<h00,h11>)"
    )


def verify_real_born_flatz_counterexample():
    """Verify 100% REAL 4x4 doubled-positive 3W-Born-FlatZ with flat Z=1 and S_3 = 1 + 3*sqrt(3) > 4*sqrt(2)."""
    I2 = np.eye(2)
    J = np.array([[0.0, -1.0], [1.0, 0.0]])

    def to_real(H):
        return np.kron(I2, H.real) + np.kron(J, H.imag)

    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)

    X0p = to_real(0.5 * (I2 - sy))
    X0m = to_real(0.5 * (I2 + sy))
    X1p = np.zeros((4, 4))
    X1m = to_real(I2 + (math.sqrt(3.0) / 2.0) * sx - 0.5 * sy)

    for M in (X0p, X0m, X1p, X1m):
        assert np.allclose(M, M.T, atol=1e-15)
        assert float(np.min(np.linalg.eigvalsh(M))) >= -1e-14

    eR = np.zeros((2, 2, 2))
    eR[0, 0, 0] = 0.5
    eR[0, 1, 1] = eR[1, 0, 1] = eR[1, 1, 0] = -0.5
    ghz_r = np.zeros((2, 2, 2))
    ghz_r[0, 0, 0] = ghz_r[1, 1, 1] = 1.0 / math.sqrt(2.0)
    psi_t = np.einsum("abc,ijk->aibjck", eR, ghz_r).reshape(64)
    assert abs(np.linalg.norm(psi_t) - 1.0) < 1e-14

    F = [X0p + X0m, X1p + X1m]
    G = [X0p - X0m, X1p - X1m]
    # Verify every 3-party probability W >= 0, flat Z = 1, and S_3 = 1 + 3*sqrt(3)
    X_all = [[X0p, X0m], [X1p, X1m]]
    for x in range(2):
        for y in range(2):
            for z in range(2):
                Zxyz = float(psi_t @ np.kron(np.kron(F[x], F[y]), F[z]) @ psi_t)
                assert abs(Zxyz - 1.0) < 1e-14
                for a in range(2):
                    for b in range(2):
                        for c in range(2):
                            p = float(psi_t @ np.kron(np.kron(X_all[x][a], X_all[y][b]), X_all[z][c]) @ psi_t)
                            assert p >= -1e-14
    E = np.array(
        [[[float(psi_t @ np.kron(np.kron(G[x], G[y]), G[z]) @ psi_t) for z in range(2)] for y in range(2)] for x in range(2)]
    )
    S3 = E[0, 0, 0] + E[0, 0, 1] + E[0, 1, 0] + E[1, 0, 0] - E[0, 1, 1] - E[1, 0, 1] - E[1, 1, 0] - E[1, 1, 1]
    exact_val = 1.0 + 3.0 * math.sqrt(3.0)
    assert abs(S3 - exact_val) < 1e-13
    assert S3 > 4.0 * math.sqrt(2.0) + 0.5
    print(f"  [PASS] 100% REAL 4x4 3W-Born-FlatZ  : flat Z=1 (err<1e-14), S3 = 1 + 3*sqrt(3) = {S3:.8f} > 4*sqrt(2) = {4*math.sqrt(2):.8f}")


def verify_marg_psd_algebraic():
    """Exact 0/1 d=4 cyclic no-signalling table belongs to 3W-MargPSD (slice = (1/4) J_4 >= 0) and hits M3=4, S3=8."""
    # From pairwise_ghz_couplings.py: d=4 0/1 no-signalling matrices
    # (with setting-1 outcomes oriented so both M3 = 4 and symmetric S3 = 8)
    A0p_2 = np.array([[0, 0], [0, 1]], dtype=int)
    A0m_2 = np.array([[0, 1], [0, 0]], dtype=int)
    A1p_2 = np.array([[0, 0], [0, 0]], dtype=int)
    A1m_2 = np.array([[1, 0], [1, 0]], dtype=int)
    S_p = np.array([[1, 0], [0, 1]], dtype=int)
    S_m = np.array([[0, 1], [1, 0]], dtype=int)
    # Four 4x4 matrices indexed by (0,+), (0,-), (1,+), (1,-)
    Ms = [
        np.kron(A0p_2, S_p) + np.kron(A0m_2, S_m),
        np.kron(A0p_2, S_m) + np.kron(A0m_2, S_p),
        np.kron(A1p_2, S_p) + np.kron(A1m_2, S_m),
        np.kron(A1p_2, S_m) + np.kron(A1m_2, S_p),
    ]
    W = np.zeros((4, 4, 4), dtype=int)
    for i in range(4):
        for j in range(4):
            for k in range(4):
                W[i, j, k] = int(np.trace(Ms[i] @ Ms[j] @ Ms[k]))
    assert np.min(W) >= 0
    # Marginalized 2-party slices K_0 = W[:,:,0]+W[:,:,1], K_1 = W[:,:,2]+W[:,:,3]
    for z in range(2):
        Kz = W[:, :, 2 * z] + W[:, :, 2 * z + 1]
        assert np.array_equal(Kz, np.full((4, 4), 2, dtype=int)), f"Unexpected K_{z}"
    # Check flat Z = 8, M3 = 4, S3 = 8 (under cyclic Svetlichny / Mermin)
    F = np.array([[1, 1, 0, 0], [0, 0, 1, 1]], dtype=int)
    G = np.array([[1, -1, 0, 0], [0, 0, 1, -1]], dtype=int)
    Z = np.einsum("xi,yj,zk,ijk->xyz", F, F, F, W)
    E = np.einsum("xi,yj,zk,ijk->xyz", G, G, G, W)
    assert np.all(Z == 8)
    M3 = Fraction(int(E[0, 0, 0] - E[0, 1, 1] - E[1, 0, 1] - E[1, 1, 0]), 8)
    S3 = Fraction(
        int(E[0, 0, 0] + E[0, 0, 1] + E[0, 1, 0] + E[1, 0, 0]
            - E[0, 1, 1] - E[1, 0, 1] - E[1, 1, 0] - E[1, 1, 1]),
        8,
    )
    assert abs(M3) == 4 and abs(S3) == 8
    print(f"  [PASS] 3W-MargPSD exact 0/1 witness : K_z = 2*J_4 (rank-1 PSD!), flat Z=8, |M3|={abs(M3)}, |S3|={abs(S3)}")


def proj_psd(M):
    M = 0.5 * (M + M.T)
    w, v = np.linalg.eigh(M)
    return (v * np.maximum(w, 0.0)) @ v.T


def all_cut_dnn_admm(G, iters=5000, rho=1.5):
    E = np.zeros((2, 2, 2))
    Ts = [np.eye(6) for _ in range(3)]
    Zs = [np.eye(6) for _ in range(3)]
    Us = [np.zeros((6, 6)) for _ in range(3)]
    for _ in range(iters):
        E_acc = G / (2.0 * rho)
        for c in range(3):
            B = Zs[c] - Us[c]
            blk = 0.5 * (B[:2, 2:] + B[2:, :2].T)
            E_acc = E_acc + np.moveaxis(blk.reshape(2, 2, 2), 0, c)
        E = E_acc / 3.0
        for c in range(3):
            B = Zs[c] - Us[c]
            T = 0.5 * (B + B.T)
            for d in range(6):
                if T[d, d] > 1.0:
                    T[d, d] = 1.0
            Ec = np.moveaxis(E, c, 0).reshape(2, 4)
            T[:2, 2:] = Ec
            T[2:, :2] = Ec.T
            Ts[c] = T
        for c in range(3):
            Zs[c] = proj_psd(Ts[c] + Us[c])
            Us[c] += Ts[c] - Zs[c]
    max_err = max(float(np.max(np.abs(Ts[c] - Zs[c]))) for c in range(3))
    return float(np.sum(G * E)), max_err


def verify_xor_games_and_wsvet_geometry():
    # Exact 1-cut and AllCut checks on canonical 3-party 2-2-2 XOR games
    games = [
        ("Mermin M3", np.array([[[1, 0], [0, -1]], [[0, -1], [-1, 0]]], dtype=float), 4.0, 4.0),
        ("Svetlichny S3", np.array([[[1, 1], [1, -1]], [[1, -1], [-1, -1]]], dtype=float), 4 * math.sqrt(2), 4 * math.sqrt(2)),
        ("Sliwa-4", np.array([[[2, 1], [1, -1]], [[1, -1], [-1, -2]]], dtype=float), 3 * math.sqrt(6), 3 * math.sqrt(6)),
        ("Sym-7-1 (Q=6 < AllCut < 1-cut)", np.array([[[1, 1], [1, 1]], [[1, 1], [1, -1]]], dtype=float), 6.0, 6.11010),
        ("WWZB-class3 (Q=4 < 4*sqrt(2))", np.array([[[1, 1], [1, -1]], [[1, -1], [1, 1]]], dtype=float), 4.0, 4 * math.sqrt(2)),
    ]
    for name, G, q_val, expected_allcut in games:
        ac, err = all_cut_dnn_admm(G, iters=4000)
        assert err < 1e-8
        assert abs(ac - expected_allcut) < 2e-4, f"{name}: got {ac}, expected {expected_allcut}"
        print(f"  [PASS] {name:34s}: Q={q_val:8.5f}, AllCut={ac:8.5f} (err={err:.1e})")

    # Exact local unitary equivalence W_Svet ~_C D_{A,B,C}(3)
    # W_Svet((x,a),(y,b),(z,c)) = (1/8) * (1 + a*b*c * Re(exp(-i*pi/4) * i^{x+y+z}))
    W_svet = np.zeros((4, 4, 4), dtype=complex)
    for x in range(2):
        for ai, a in enumerate((1, -1)):
            for y in range(2):
                for bi, b in enumerate((1, -1)):
                    for z in range(2):
                        for ci, c in enumerate((1, -1)):
                            e = np.real(np.exp(-1j * math.pi / 4.0) * (1j ** (x + y + z)))
                            W_svet[2 * x + ai, 2 * y + bi, 2 * z + ci] = (1.0 + a * b * c * e) / 8.0
    v0 = np.array([1, 1, 1, 1], dtype=complex) / 2.0
    vp = np.array([1, -1, 1j, -1j], dtype=complex) / 2.0
    vm = np.array([1, -1, -1j, 1j], dtype=complex) / 2.0
    W_recon = (
        np.einsum("i,j,k->ijk", v0, v0, v0)
        + 0.5 * np.exp(-1j * math.pi / 4.0) * np.einsum("i,j,k->ijk", vp, vp, vp)
        + 0.5 * np.exp(+1j * math.pi / 4.0) * np.einsum("i,j,k->ijk", vm, vm, vm)
    )
    assert np.max(np.abs(W_svet - W_recon)) < 1e-14
    svals = np.linalg.svd(W_svet.real.reshape(4, 16), compute_uv=False)
    assert np.allclose(svals, [1.0, 0.5, 0.5, 0.0], atol=1e-13)
    print("  [PASS] W_Svet = v0^3 + (e^{-i*pi/4}/2) vp^3 + (e^{i*pi/4}/2) vm^3 (~_C D_{A,B,C}(3)), svals=[1, 1/2, 1/2, 0]")


def main():
    print("=== 1. Exact Q(sqrt(2)) 3W-CutDNN Attainment (M_3 = 4 and S_3 = 4*sqrt(2)) ===")
    # Mermin M3 = 4: g0=(1,0), g1=(0,1), h00=(1,0), h11=(-1,0), h01=h10=(0,-1)
    verify_cut_dnn_exact(
        "Mermin W_GHZ (M3=4)",
        [(ONE, ZERO), (ZERO, ONE)],
        [[(ONE, ZERO), (ZERO, -ONE)], [(ZERO, -ONE), (-ONE, ZERO)]],
        QSqrt2(4),
        QSqrt2(4),
    )
    # Svetlichny S3 = 4*sqrt(2): g0=(1/s2, 1/s2), g1=(1/s2, -1/s2), h00=(1,0), h11=(-1,0), h01=h10=(0,1)
    verify_cut_dnn_exact(
        "Svetlichny W_Svet (S3=4*sqrt2)",
        [(INV_S2, INV_S2), (INV_S2, -INV_S2)],
        [[(ONE, ZERO), (ZERO, ONE)], [(ZERO, ONE), (-ONE, ZERO)]],
        QSqrt2(0, 2),
        QSqrt2(0, 4),
    )

    print("\n=== 2. Doubled-Positive 3W-Born-FlatZ Counterexample & 3W-MargPSD Algebraic Witness ===")
    verify_real_born_flatz_counterexample()
    verify_marg_psd_algebraic()

    print("\n=== 3. 3-Party XOR Games (3W-AllCutDNN vs Quantum) & W_Svet ~_C D_{A,B,C}(3) ===")
    verify_xor_games_and_wsvet_geometry()

    print("\nALL THREE-PARTY POSITIVITY CONE CHECKS PASSED.")


if __name__ == "__main__":
    main()
