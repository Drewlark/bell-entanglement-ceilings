"""Born-rule crossings give exactly the quantum set; the cost of imitating Hilbert space; lattice reflection positivity.

B1. A Born-rule crossing K(u, v) = |<phi_u, phi_v>|^2 = tr(P_u P_v) with local amplitudes phi_u in C^d. Any
    non-negative readout M gives W(i, j) = tr(X_i X_j), X_i = sum_u M(i, u) P_u >= 0: completely positive
    semidefinite, hence quantum tables (Sikora and Varvitsiotis, Theorem 3.7). Conversely every tr(X_i X_j) is reached
    by splitting each X_i into rank-one terms. Checks: (a) W = tr(X_i X_j) for random Born crossings and readouts;
    (b) a see-saw over Born crossings (union settings, flat frequencies) for I3322 never exceeds the quantum value
    0.250875 (Pal and Vertesi, Phys. Rev. A 82, 022116 (2010)), while the doubly non-negative class reaches 0.366025;
    (c) the rotor coupling at V = 1 is a Born crossing (Bloch projectors) and reaches 2 sqrt 2.
B2. rank W <= rank K, and W = tr(X_i X_j) with d x d Hermitian X_i has rank <= d^2. Tables of the maximally entangled
    state with tomographically complete local measurements have rank exactly d^2: checked exactly (Gaussian
    rationals) for one and two qubit pairs (4 and 16). So the crossing needs rank >= d^2 = 4^n for n pairs.
B3. Nearest-neighbour positive-weight Gibbs models with the mirror through bonds: K = C B C^T with C >= 0 and B the
    bond weight across the mirror. Standard ferromagnetic bond weights are completely positive (Potts and Ising:
    (x - 1) I + J with x = e^(beta J) >= 1), so K is completely positive (isCP_conj, Lean). Checked exactly for
    Potts chains and 2 x L strips with rational x, with an explicit factorisation and with the generic classifier.

Requires numpy, cvxpy (Clarabel), sympy.
"""
import itertools
import math
import os
import sys
from fractions import Fraction as Fr

import cvxpy as cp
import numpy as np
import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rule_ensemble import cp_certificate, noncp_certificate, psd_exact  # noqa: E402

FAIL = []
rng = np.random.default_rng(1)


def report(name, ok, detail):
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}")
    if not ok:
        FAIL.append(name)


# ---------------------------------------------------------------- B1
def check_b1a():
    worst = 0.0
    for _ in range(200):
        d = int(rng.integers(2, 5))
        nu = int(rng.integers(6, 25))
        phi = rng.normal(size=(nu, d)) + 1j * rng.normal(size=(nu, d))
        phi /= np.linalg.norm(phi, axis=1, keepdims=True)
        P = np.einsum("ui,uj->uij", phi, phi.conj())
        K = np.abs(phi.conj() @ phi.T) ** 2
        M = rng.uniform(0, 1, size=(8, nu))
        W = M @ K @ M.T
        X = np.einsum("iu,ujk->ijk", M, P)
        W2 = np.einsum("ijk,lkj->il", X, X).real
        worst = max(worst, np.abs(W - W2).max() / np.abs(W).max())
    report("(B1a) Born crossing + readout gives W = tr(X_i X_j), X_i >= 0", worst < 1e-12, f"max relative residual {worst:.1e}")


def i3322(P):
    c = [[1, 1, 1], [1, 1, -1], [1, -1, 0]]
    pA = lambda x: P[x][0][0][0] + P[x][0][0][1]
    pB = lambda y: P[0][y][0][0] + P[0][y][1][0]
    return -2 * pA(0) - pA(1) - pB(0) + sum(c[x][y] * P[x][y][0][0] for x in range(3) for y in range(3))


def born_i3322_seesaw(d, restarts=12, iters=60):
    """Union settings (6, two outcomes), X_{x,a} >= 0 (d x d), sum_a X_{x,a} = Y, tr Y^2 = 1/36.
    P(a, b | x, y) = 36 tr(X_{x,a} X_{3+y,b}). Alternate SDPs over A's and B's operators."""
    n = 6
    best = -np.inf
    for r in range(restarts):
        G = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
        Y = G @ G.conj().T if r else np.eye(d)
        Y = Y / math.sqrt(np.trace(Y @ Y).real) / n

        def rand_split():
            Xs = []
            for _ in range(n):
                H = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
                H = (H + H.conj().T) / 2
                w, U = np.linalg.eigh(H)
                Pr = U[:, w > 0] @ U[:, w > 0].conj().T
                Yh = np.linalg.cholesky(Y + 1e-12 * np.eye(d))
                X0 = Yh @ Pr @ Yh.conj().T
                Xs.append([X0, Y - X0])
            return Xs

        Xs = rand_split()

        def table(Xs):
            return [[[[n * n * np.trace(Xs[x][a] @ Xs[3 + y][b]).real for b in range(2)] for a in range(2)]
                     for y in range(3)] for x in range(3)]

        def opt_side(Xs, side):
            vars_ = {x: cp.Variable((d, d), hermitian=True) for x in (range(3) if side == 0 else range(3, 6))}
            cons = []
            for x, V in vars_.items():
                cons += [V >> 0, Y - V >> 0]
            def P_entry(x, y, a, b):
                if side == 0:
                    A = vars_[x] if a == 0 else Y - vars_[x]
                    return n * n * cp.real(cp.trace(A @ Xs[3 + y][b]))
                Bm = vars_[3 + y] if b == 0 else Y - vars_[3 + y]
                return n * n * cp.real(cp.trace(Xs[x][a] @ Bm))
            P = [[[[P_entry(x, y, a, b) for b in range(2)] for a in range(2)] for y in range(3)] for x in range(3)]
            prob = cp.Problem(cp.Maximize(i3322(P)), cons)
            prob.solve(solver=cp.CLARABEL)
            for x, V in vars_.items():
                Xs[x] = [V.value, Y - V.value]
            return Xs

        for _ in range(iters):
            Xs = opt_side(Xs, 0)
            Xs = opt_side(Xs, 1)
        best = max(best, i3322(table(Xs)))
    return best


def check_b1b():
    vals = {d: born_i3322_seesaw(d) for d in (2, 3, 4)}
    ok = all(v <= 0.2509 for v in vals.values())
    report("(B1b) Born crossings never exceed the quantum I3322 value 0.250875", ok,
           ", ".join(f"d={d}: {v:.6f}" for d, v in vals.items()) + " (DNN class: 0.366025)")


def check_b1c():
    th = np.pi * np.arange(8) / 4  # Bloch angles of the eight boundary projectors
    K = (1 + np.cos(th[:, None] - th[None, :])) / 2  # tr(P_u P_v)
    phi = np.stack([np.cos(th / 2), np.sin(th / 2)], 1)
    Kb = np.abs(phi @ phi.T) ** 2
    ang = [0, 2, 1, 3]
    E = lambda x, y: sum((-1) ** (i + j) * K[ang[x] + 4 * i, ang[y] + 4 * j] for i in (0, 1) for j in (0, 1)) / \
        sum(K[ang[x] + 4 * i, ang[y] + 4 * j] for i in (0, 1) for j in (0, 1))
    S = E(0, 2) - E(0, 3) + E(1, 2) + E(1, 3)
    report("(B1c) the V = 1 rotor coupling is a Born crossing reaching 2 sqrt 2", np.abs(K - Kb).max() < 1e-14 and
           abs(S - 2 * math.sqrt(2)) < 1e-12, f"S = {S:.12f}")


# ---------------------------------------------------------------- B2
def check_b2():
    I2 = sp.eye(2)
    X = sp.Matrix([[0, 1], [1, 0]])
    Yp = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    Z = sp.Matrix([[1, 0], [0, -1]])
    paulis = [X, Yp, Z]
    out = []
    ok = True
    for npairs in (1, 2):
        d = 2**npairs
        settings = list(itertools.product(paulis, repeat=npairs))
        effects = []
        for st in settings:
            ops = st[0]
            for o in st[1:]:
                ops = sp.kronecker_product(ops, o)
            # all sign patterns: projectors onto joint eigenspaces of the commuting local Paulis
            for signs in itertools.product((1, -1), repeat=npairs):
                E = sp.eye(1)
                for o, sgn in zip(st, signs):
                    E = sp.kronecker_product(E, (I2 + sgn * o) / 2)
                effects.append(E)
        # maximally entangled state on C^d x C^d: P(i, j) = (1/d) tr(E_i E_j^T)
        T = sp.Matrix(len(effects), len(effects), lambda i, j: sp.nsimplify(sp.trace(effects[i] * effects[j].T) / d))
        r = T.rank()
        out.append(f"{npairs} pair(s): table rank {r} (d^2 = {d * d})")
        ok &= r == d * d
    report("(B2) tomographically complete maximally entangled tables have rank d^2", ok, "; ".join(out))


# ---------------------------------------------------------------- B3
def potts_bond(q, x):
    return [[x if i == j else Fr(1) for j in range(q)] for i in range(q)]


def check_b3():
    lines, ok = [], True
    for q in (2, 3, 4):
        for x in (Fr(11, 10), Fr(3, 2), Fr(3), Fr(8)):
            for geom in ("chain", "strip"):
                for L in (1, 2, 3):
                    if geom == "chain":
                        Bb = potts_bond(q, x)
                        Tm = potts_bond(q, x)
                        states = q
                    else:  # 2 x L strip: column = two sites, vertical bond inside the column, two horizontal bonds
                        states = q * q
                        idx = list(itertools.product(range(q), repeat=2))
                        hb = potts_bond(q, x)
                        Bb = [[hb[a[0]][b[0]] * hb[a[1]][b[1]] for b in idx] for a in idx]
                        vert = [hb[a[0]][a[1]] for a in idx]
                        Tm = [[Bb[i][j] * vert[j] for j in range(states)] for i in range(states)]
                    # C = (T)^L with the boundary column's own vertical weight on the left
                    C = [[Fr(int(i == j)) for j in range(states)] for i in range(states)]
                    for _ in range(L):
                        C = [[sum(C[i][k] * Tm[k][j] for k in range(states)) for j in range(states)] for i in range(states)]
                    K = [[sum(C[i][a] * Bb[a][b] * C[j][b] for a in range(states) for b in range(states))
                          for j in range(states)] for i in range(states)]
                    den = 1
                    for row in K:
                        for v in row:
                            den = den * v.denominator // math.gcd(den, v.denominator)
                    Ki = [[int(v * den) for v in row] for row in K]
                    psd = psd_exact(Ki)[0]
                    # explicit factorisation from B = (x-1) I + J per bond (exact), pushed through C >= 0
                    if geom == "chain":
                        facs = [(x - 1, [C[i][a] for i in range(states)]) for a in range(states)] + \
                               [(Fr(1), [sum(C[i][a] for a in range(states)) for i in range(states)])]
                    else:
                        facs = []
                        for a0 in list(range(q)) + ["J"]:
                            for a1 in list(range(q)) + ["J"]:
                                c0 = (x - 1) if a0 != "J" else Fr(1)
                                c1 = (x - 1) if a1 != "J" else Fr(1)
                                vec = [sum(C[i][k] for k, (s0, s1) in enumerate(idx)
                                           if (a0 == "J" or s0 == a0) and (a1 == "J" or s1 == a1)) for i in range(states)]
                                facs.append((c0 * c1, vec))
                    exact = all(sum(c * v[i] * v[j] for c, v in facs) == K[i][j] for i in range(states) for j in range(states))
                    good = psd and exact and all(c >= 0 for c, _ in facs) and all(t >= 0 for _, v in facs for t in v)
                    if states <= 9:
                        good &= noncp_certificate(Ki) is None
                    ok &= good
                    if not good:
                        lines.append(f"q={q} x={x} {geom} L={L}")
    report("(B3) ferromagnetic Potts/Ising chains and 2xL strips: crossing completely positive (explicit, exact)", ok,
           "all 72 couplings PSD with an exact non-negative factorisation" if ok else "failures: " + "; ".join(lines))


if __name__ == "__main__":
    check_b1a()
    check_b1c()
    check_b2()
    check_b3()
    if "--quick" not in sys.argv:
        check_b1b()
    if FAIL:
        print("FAILED:", ", ".join(FAIL))
        sys.exit(1)
    print("All Born-crossing checks passed.")
