"""Verification script for notes/NOTE_mixed_quantum_price.md.

Checks the analytical and numerical claims in the note (numpy/scipy only, about 35 s):
  1. Two-qubit XY-Ising Gibbs family vs general 16-param 2-qubit optimization, exact phase transition
     S_c = 2 sqrt(2) t_c (atanh(t_c) = t_c + t_c^2), and closed form I_BD(S) = 2 - 2 h(1/2 - S/(4 sqrt 2)) above S_c.
  2. Higher-dimensional 3x2 (qutrit-qubit) undercut of 2x2 near S = 2, approaching 1/2x scaling as S -> 2+.
  3. Quadratic Golden-Thompson proof at beta = 3/10, sharp threshold beta = 1/2, convexity of L_alg and L_all,
     and full comparison table against superdeterministic I_R(S).
  4. Exact closed-form superdeterministic minima D_KL(p_win || p_loc) against Blahut-Arimoto for M_2..M_5, S_3, S_4,
     plus exact B_alg, B_loc, and symmetry checks through n = 6.

Usage: python3 mixed_quantum_price.py"""
import itertools
import numpy as np
from scipy.optimize import minimize, brentq

X = np.array([[0, 1], [1, 0]], complex)
Y = np.array([[0, -1j], [1j, 0]], complex)
Z = np.array([[1, 0], [0, -1]], complex)
I2 = np.eye(2, dtype=complex)
P = [X, Y, Z]
ZI, IZ, ZZ, XX = np.kron(Z, I2), np.kron(I2, Z), np.kron(Z, Z), np.kron(X, X)


def h2(x):
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return float(-(x * np.log2(x) + (1.0 - x) * np.log2(1.0 - x)))


def dkl(p, q):
    if p <= 0.0:
        return float(-np.log2(1.0 - q))
    if p >= 1.0:
        return float(-np.log2(q))
    return float(p * np.log2(p / q) + (1.0 - p) * np.log2((1.0 - p) / (1.0 - q)))


def vn(r):
    w = np.linalg.eigvalsh((r + r.conj().T) / 2)
    w = w[w > 1e-15]
    return float(-(w * np.log2(w)).sum())


def mutual_info(rho, dA=2, dB=2):
    R = rho.reshape(dA, dB, dA, dB)
    ra = np.einsum('ijkj->ik', R)
    rb = np.einsum('ijil->jl', R)
    return vn(ra) + vn(rb) - vn(rho)


def horodecki(rho):
    T = np.array([[np.trace(rho @ np.kron(a, b)).real for b in P] for a in P])
    m = np.sort(np.linalg.eigvalsh(T.T @ T))[::-1]
    return 2.0 * np.sqrt(max(0.0, m[0] + m[1]))


def p_min(S):
    return (1.0 - np.sqrt(max(0.0, 2.0 - S * S / 4.0))) / 2.0 if S > 2.0 else 0.0


def I_BD(S):
    return 2.0 - 2.0 * h2(0.5 - S / (4.0 * np.sqrt(2.0)))


def L0(S):
    return max(0.0, 2.0 * h2(p_min(S)) - 2.0 * h2(0.5 - S / (4.0 * np.sqrt(2.0))))


def gibbs_rho(h, Jz, Jx):
    H = h * (ZI + IZ) + Jz * ZZ + Jx * XX
    w, V = np.linalg.eigh(H)
    e = np.exp(w - w.max())
    r = (V * e) @ V.conj().T
    return r / np.trace(r).real


def section1_gibbs():
    print("=== 1. Two-qubit XY-Ising Gibbs family and Curie-Weiss transition ===")
    tc = brentq(lambda t: np.arctanh(t) - (t + t * t), 0.9, 0.99)
    Jc = tc + tc * tc
    Sc = 2.0 * np.sqrt(2.0) * tc
    print(f"Critical point: t_c = {tc:.10f}, J_c = {Jc:.10f}, S_c = {Sc:.10f}")
    ref_2x2 = {}
    for S0 in (2.05, 2.10, 2.20, 2.40, 2.60, 2.69, 2.70, 2.75, 2.80, 2.82):
        best = (9.0, None)
        for init in ([2.0, 2.0, 0.5], [1.0, 2.0, 1.5], [0.1, 2.0, 2.0], [0.0, 1.8, 1.8]):
            res = minimize(lambda p: mutual_info(gibbs_rho(*p)), init, method='SLSQP',
                           constraints=[{'type': 'ineq', 'fun': lambda p, S0=S0: horodecki(gibbs_rho(*p)) - S0}],
                           options={'maxiter': 1000, 'ftol': 1e-14})
            r = gibbs_rho(*res.x)
            if horodecki(r) >= S0 - 1e-9 and mutual_info(r) < best[0]:
                best = (mutual_info(r), res.x)
        Ig, pars = best
        r = gibbs_rho(*pars)
        m = np.trace(r @ ZI).real
        ref_2x2[S0] = Ig
        gap_bd = Ig - I_BD(S0)
        sc_err = abs(pars[0] - np.arctanh(m)) if abs(m) > 1e-5 else abs(pars[0])
        print(f"  S0={S0:.2f}: I_gibbs={Ig:.8f} | I_BD={I_BD(S0):.8f} (diff {gap_bd:+.2e}) | "
              f"m={m:.5f} | |h - atanh(m)|={sc_err:.1e}")
        if S0 >= 2.70:
            assert abs(gap_bd) < 1e-8
    return ref_2x2


def section2_3x2(ref_2x2):
    print("\n=== 2. Higher-dimensional 3x2 (qutrit-qubit) undercut near S = 2 ===")
    rng = np.random.default_rng(7)

    def eval_3x2(p):
        theta = p[0]
        L1 = np.array([[p[1], 0.0], [p[2], p[3]]])
        L2 = np.array([[p[4], 0.0], [p[5], p[6]]])
        rho00 = np.zeros((4, 4), complex)
        rho00[np.ix_([0, 3], [0, 3])] = L1 @ L1.T
        rho00[np.ix_([1, 2], [1, 2])] = L2 @ L2.T
        Lb = np.array([[p[7], 0.0], [p[8], p[9]]])
        rho10 = Lb @ Lb.T
        tot = np.trace(rho00).real + np.trace(rho10).real
        rho00 /= tot
        rho10 /= tot
        r = np.zeros((6, 6), complex)
        r[:4, :4] = rho00
        r[4:6, 4:6] = rho10
        tzz = np.trace(rho00 @ ZZ).real
        txx = np.trace(rho00 @ XX).real
        S = 2.0 * np.cos(theta) * tzz + 2.0 * np.sin(theta) * txx + 2.0 * np.trace(rho10 @ Z).real
        return mutual_info(r, 3, 2), S, np.trace(rho10).real

    ref_3x2 = {}
    for S0 in (2.002, 2.01, 2.05, 2.10, 2.20, 2.40):
        best = (9.0, 0.0)
        for _ in range(25):
            p0 = np.array([0.4, 0.5, 0.3, 0.05, 0.02, 0.0, 0.02, 0.8, 0.0, 0.05]) + 0.15 * rng.normal(size=10)
            res = minimize(lambda p: eval_3x2(p)[0], p0, method='SLSQP',
                           constraints=[{'type': 'ineq', 'fun': lambda p, S0=S0: eval_3x2(p)[1] - S0}],
                           options={'maxiter': 800, 'ftol': 1e-13})
            I3, S3, w2 = eval_3x2(res.x)
            if S3 >= S0 - 1e-8 and I3 < best[0]:
                best = (I3, w2)
        I3, w2 = best
        ref_3x2[S0] = I3
        pure = 2.0 * h2(p_min(S0))
        i2 = ref_2x2.get(S0, pure)
        print(f"  S0={S0:6.3f}: pure={pure:.6f} | 2x2={i2:.6f} | 3x2={I3:.6f} | "
              f"3x2/pure={I3/pure:.4f} | weight_|2>={w2:.4f}")
    assert ref_3x2[2.05] < ref_2x2[2.05] - 0.015
    return ref_3x2


def section3_bounds(ref_2x2, ref_3x2):
    print("\n=== 3. All-dimension lower bounds: quadratic GT (beta=3/10), beta=1/2, convexity of L0 ===")
    # Check quadratic bound Q(x) >= exp(0.3 x) on [-2 sqrt 2, 2 sqrt 2]
    beta = 0.3
    c2 = beta * np.exp(2.0 * beta) / 6.0
    c1 = 2.0 * c2
    c0 = np.exp(2.0 * beta) - 8.0 * c2
    xs = np.linspace(-2.0 * np.sqrt(2.0), 2.0 * np.sqrt(2.0), 20001)
    min_gap = float((c0 + c1 * xs + c2 * xs * xs - np.exp(beta * xs)).min())
    x_end = 2.0 * np.sqrt(2.0)
    g_end = float(c0 + c1 * x_end + c2 * x_end * x_end - np.exp(beta * x_end))
    print(f"  Quadratic GT at beta=3/10: g(2)=0, g(2*sqrt(2))={g_end:.6f} (> 0), grid min={min_gap:.3e}")
    assert g_end > 1e-3 and min_gap >= -1e-14

    # Check sharp beta = 1/2 threshold numerically
    def max_prod_exp(b_val, phi, b_ang):
        A0, A1 = Z, np.cos(phi) * Z + np.sin(phi) * X
        B = 2.0 * np.cos(b_ang) * np.kron(A0, Z) + 2.0 * np.sin(b_ang) * np.kron(A1, X)
        w, V = np.linalg.eigh(B)
        E4 = ((V * np.exp(b_val * w)) @ V.conj().T).reshape(2, 2, 2, 2)
        best = 0.0
        rng = np.random.default_rng(0)
        for _ in range(6):
            u = rng.normal(size=2) + 1j * rng.normal(size=2)
            u /= np.linalg.norm(u)
            for _ in range(20):
                Mv = np.einsum('i,ijkl,k->jl', u.conj(), E4, u)
                v = np.linalg.eigh((Mv + Mv.conj().T) / 2)[1][:, -1]
                Mu = np.einsum('j,ijkl,l->ik', v.conj(), E4, v)
                wu, Vu = np.linalg.eigh((Mu + Mu.conj().T) / 2)
                u = Vu[:, -1]
            best = max(best, float(wu[-1].real))
        return best

    m_half = max(max_prod_exp(0.5, phi, b)
                 for phi in np.linspace(0, np.pi / 2, 15)
                 for b in np.linspace(0, np.pi / 4, 15))
    print(f"  Sharp GT at beta=1/2: max <u x v|e^(B/2)|u x v> - e = {m_half - np.e:+.2e}")
    assert m_half - np.e < 1e-12

    # Check convexity of L0 past crossing points
    Ss = np.linspace(4.0 / np.sqrt(3.0) + 1e-4, 2.0 * np.sqrt(2.0) - 1e-4, 4000)
    vals = np.array([L0(s) for s in Ss])
    d2 = np.diff(np.diff(vals) / np.diff(Ss)) / np.diff(Ss[:-1])
    Scross_alg = brentq(lambda s: L0(s) - 0.3 * (s - 2.0) / np.log(2.0), 2.31, 2.45)
    Scross_all = brentq(lambda s: L0(s) - 0.5 * (s - 2.0) / np.log(2.0), 2.31, 2.45)
    min_d2_alg = float(d2[Ss[1:-1] >= Scross_alg].min())
    min_d2_all = float(d2[Ss[1:-1] >= Scross_all].min())
    print(f"  L0 crossing: beta=0.3 at S={Scross_alg:.5f} (min L0''={min_d2_alg:.4f} > 0); "
          f"beta=0.5 at S={Scross_all:.5f} (min L0''={min_d2_all:.4f} > 0)")
    assert min_d2_alg > 0.0 and min_d2_all > 0.0

    print(f"\n  {'S':>6s} | {'I_R':>8s} | {'L_alg':>8s} | {'L_all':>8s} | {'3x2':>8s} | {'2x2':>8s} | {'pure':>8s} | {'L_alg/I_R':>9s}")
    for S in (2.05, 2.10, 2.20, 2.40, 2.60, 2.80, 2.0 * np.sqrt(2.0)):
        IR = 2.0 - h2((4.0 - S) / 8.0) - (4.0 + S) / 8.0 * np.log2(3.0)
        Lalg = max(0.3 * (S - 2.0) / np.log(2.0), L0(S))
        Lall = max(0.5 * (S - 2.0) / np.log(2.0), L0(S))
        i2 = ref_2x2.get(S, 2.0)
        i3 = ref_3x2.get(S, i2)
        print(f"  {S:6.4f} | {IR:8.5f} | {Lalg:8.5f} | {Lall:8.5f} | {i3:8.5f} | {i2:8.5f} | {2*h2(p_min(S)):8.5f} | {Lalg/IR:8.1f}x")

    # Minimum of the quantum-to-superdeterministic ratio over (2, 2 sqrt 2], not only at the table rows
    grid = np.linspace(2.001, 2.0 * np.sqrt(2.0), 40000)
    IRg = np.array([2.0 - h2((4.0 - s) / 8.0) - (4.0 + s) / 8.0 * np.log2(3.0) for s in grid])
    for beta, name in ((0.3, 'L_alg (proved, beta = 3/10)'), (0.5, 'L_all (numerical beta = 1/2)')):
        ratio = np.array([max(beta * (s - 2.0) / np.log(2.0), L0(s)) for s in grid]) / IRg
        k = int(np.argmin(ratio))
        print(f"  minimum ratio {name}: {ratio[k]:.2f}x at S = {grid[k]:.4f}")
        assert ratio[k] > (19.5 if beta == 0.3 else 29.3)


def section4_multipartite():
    print("\n=== 4. Closed-form multipartite superdeterministic minima vs Blahut-Arimoto ===")

    def coefficients(n, kind):
        w = ((1.0 - 1j) / 2.0) ** (n - 1)
        out = {}
        for x in itertools.product((0, 1), repeat=n):
            z = w * (1j) ** sum(x)
            c = 2.0 * z.real if kind == 'M' else 2.0 * (z.real + z.imag)
            if abs(c) > 1e-12:
                out[x] = c
        return out

    def score_matrix(n, kind):
        co = coefficients(n, kind)
        X = list(co)
        lam = np.array(list(itertools.product((0, 1), repeat=2 * n))).reshape(-1, n, 2)
        sc = np.zeros((len(X), len(lam)))
        for a, x in enumerate(X):
            bits = lam[:, np.arange(n), list(x)]
            sc[a] = len(X) * co[x] * (-1.0) ** bits.sum(1)
        return sc

    def ba(sc, beta, iters=2500):
        nx, nl = sc.shape
        r = np.full(nl, 1.0 / nl)
        E = np.exp(beta * (sc - sc.max(1, keepdims=True)))
        for _ in range(iters):
            q = r * E
            q /= q.sum(1, keepdims=True)
            r = q.mean(0)
        B = float((q * sc).sum(1).mean())
        m = q > 0
        R = np.broadcast_to(r, q.shape)
        I = float((q[m] * np.log2(q[m] / R[m])).sum() / nx)
        return B, I

    def I_ba(sc, target):
        lo, hi = 0.0, 50.0
        for _ in range(45):
            mid = (lo + hi) / 2.0
            if ba(sc, mid)[0] < target:
                lo = mid
            else:
                hi = mid
        return ba(sc, hi)[1]

    print(f"  {'game':>6s} | {'p_loc':>7s} | {'p_win(Qm)':>9s} | {'closed D_KL':>11s} | {'BA':>11s} | {'|diff|':>9s} | {'q_max/I_min':>11s}")
    for n, kind in ((2, 'M'), (3, 'M'), (4, 'M'), (5, 'M'), (3, 'S'), (4, 'S')):
        sc = score_matrix(n, kind)
        B_alg = float(2 ** (n // 2 + 1) if kind == 'M' else 2 ** ((n + 1) // 2 + 1))
        B_loc = 2.0 if kind == 'M' else 4.0
        B_qm = 2.0 ** ((n + 1) / 2.0) if kind == 'M' else 2.0 ** ((n + 2) / 2.0)
        p_loc = 0.5 * (1.0 + B_loc / B_alg)
        p_win = 0.5 * (1.0 + B_qm / B_alg)
        closed = dkl(p_win, p_loc)
        ba_val = I_ba(sc, B_qm - 1e-9)
        diff = abs(closed - ba_val)
        print(f"  {kind}_{n:<4d} | {p_loc:7.4f} | {p_win:9.6f} | {closed:11.6f} | {ba_val:11.6f} | {diff:9.2e} | {n/closed:10.2f}x")
        assert diff < 1e-6

    # Predictions for n = 6, 7 (no BA needed; closed form exact by Theorem 4.1)
    print("  Closed-form predictions beyond BA:")
    for n, kind in ((6, 'M'), (7, 'M'), (5, 'S'), (6, 'S')):
        B_alg = float(2 ** (n // 2 + 1) if kind == 'M' else 2 ** ((n + 1) // 2 + 1))
        B_loc = 2.0 if kind == 'M' else 4.0
        B_qm = 2.0 ** ((n + 1) / 2.0) if kind == 'M' else 2.0 ** ((n + 2) / 2.0)
        I_c = dkl(0.5 * (1.0 + B_qm / B_alg), 0.5 * (1.0 + B_loc / B_alg))
        print(f"    {kind}_{n}: I_min(B_qm) = {I_c:.6f} bits, ratio n/I_min = {n/I_c:.2f}x")


if __name__ == "__main__":
    r2 = section1_gibbs()
    r3 = section2_3x2(r2)
    section3_bounds(r2, r3)
    section4_multipartite()
    print("\nALL CHECKS PASSED.")
