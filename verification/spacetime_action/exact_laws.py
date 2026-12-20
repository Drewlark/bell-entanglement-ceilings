"""Exact mirror laws (all weights 0 or 1, counting measure) whose coarse-grained coupling is positive semidefinite but
not completely positive, with exactly flat setting frequencies and CHSH values above 2.

Construction. Take a symmetric non-negative integer matrix N on the lab readings i = (x, a) with equal block sums
(flat Z). Give every counted pair its own boundary state: N[i, j] states u = (i, j, k) on each side of the mirror.
The lab reads u as i (C, a 0/1 matrix), and the crossing B is the permutation (i, j, k) <-> (j, i, k), also 0/1.
Every history has weight 0 or 1 and is counted once, and C B C^T = N. B is a permutation with 2-cycles, so it has
eigenvalue -1: the law is not reflection positive in its own weights. The coarse-grained table can still be.

Tables used: N = m (J + E (x) [[1,-1],[-1,1]]) on four common settings, with E a rational correlation matrix in
(1/m)Z, unit diagonal, positive semidefinite. Then N is doubly non-negative with block sums 4m, the CHSH value is
S = E02 - E03 + E12 + E13 (canonical angles), and S > 2 with flat Z makes N not completely positive (all-pairs lemma).

Checks, all in exact rational arithmetic where it matters:
(a) the law from the Pythagorean triple (20, 21, 29): u_2 = (20, 21)/29, u_3 = (-20, 21)/29, S = 82/29 = 2.8276;
(b) a search over E in (1/m)Z for m <= 10: the largest S per source size (64 m boundary states);
(c) the family E02 = -E03 = E12 = E13 = p/q with p/q the best approximations to 1/sqrt 2 from below: S = 4p/q,
    which approaches 2 sqrt 2 as the source grows, with gap about sqrt 2 / q^2. A finite exact law has rational S,
    so it never equals 2 sqrt 2; with a positive semidefinite coarse table it also never exceeds it
    (reflection_positive_chsh_le with M = identity, K = N).

numpy only. Runtime: about 30 s.
"""
import itertools
import math
from fractions import Fraction as Fr

import numpy as np

SIG = [[1, -1], [-1, 1]]


def table_from_E(E, m):
    """Integer count matrix N[(x,a),(y,b)] = m (1 + a b E[x][y]) (a, b = +-1 as indices 0, 1)."""
    n = len(E)
    N = [[None] * (2 * n) for _ in range(2 * n)]
    for x, y in itertools.product(range(n), repeat=2):
        for ia, a in enumerate((1, -1)):
            for ib, b in enumerate((1, -1)):
                v = m * (1 + a * b * E[x][y])
                assert v.denominator == 1 and v >= 0
                N[2 * x + ia][2 * y + ib] = int(v)
    return N


def build_law(N):
    """Boundary states, reading map C (as a list), crossing permutation pi; returns C B C^T and checks."""
    k = len(N)
    states = [(i, j, r) for i in range(k) for j in range(k) for r in range(N[i][j])]
    index = {u: t for t, u in enumerate(states)}
    read = [u[0] for u in states]
    pi = [index[(u[1], u[0], u[2])] for u in states]
    assert all(pi[pi[t]] == t for t in range(len(states)))  # an involution, hence a symmetric 0/1 matrix
    W = [[0] * k for _ in range(k)]
    for t in range(len(states)):
        W[read[t]][read[pi[t]]] += 1
    has_two_cycle = any(pi[t] != t for t in range(len(states)))
    return W, len(states), has_two_cycle


def chsh(N):
    def E(x, y):
        blk = [[N[2 * x + ia][2 * y + ib] for ib in range(2)] for ia in range(2)]
        return Fr(blk[0][0] + blk[1][1] - blk[0][1] - blk[1][0], sum(map(sum, blk)))
    return E(0, 2) - E(0, 3) + E(1, 2) + E(1, 3)


def check_flat(N):
    sums = {sum(N[2 * x + ia][2 * y + ib] for ia in range(2) for ib in range(2))
            for x in range(4) for y in range(4)}
    return len(sums) == 1


def gram_E(vectors):
    return [[sum(Fr(p) * Fr(q) for p, q in zip(u, v)) for v in vectors] for u in vectors]


def main():
    # (a) the Pythagorean law
    u = [(Fr(1), Fr(0)), (Fr(0), Fr(1)), (Fr(20, 29), Fr(21, 29)), (Fr(-20, 29), Fr(21, 29))]
    E = gram_E(u)
    m = 841
    N = table_from_E(E, m)
    W, nstates, twocyc = build_law(N)
    assert W == N and check_flat(N) and twocyc
    S = chsh(N)
    # positive semidefinite exactly: N = m (1 1^T + sum_c g_c g_c^T), g_c(x, a) = a u_x[c]
    recon = [[m + sum(m * (1 if ia == 0 else -1) * (1 if ib == 0 else -1) * u[x][c] * u[y][c] for c in range(2))
              for y in range(4) for ib in range(2)] for x in range(4) for ia in range(2)]
    assert recon == [[Fr(v) for v in row] for row in N]
    print(f"(a) Pythagorean exact law: {nstates} boundary states per side, all weights 0/1, counting measure")
    print(f"    C B C^T reproduces the table exactly; flat Z: {check_flat(N)}; crossing has 2-cycles (eigenvalue -1)")
    print(f"    S = {S} = {float(S):.6f}  (2 sqrt 2 = {2 * math.sqrt(2):.6f}); coarse table PSD (explicit Gram), "
          f"not CP (S > 2 with flat Z)")
    assert S == Fr(82, 29)

    # (b) search: largest S over E in (1/m)Z, unit diagonal, PSD
    print("(b) search over rational correlation matrices E in (1/m)Z, unit diagonal (64 m boundary states):")
    for m in range(2, 11):
        g = np.arange(-m, m + 1) / m
        pos = np.arange(0, m + 1) / m
        best, arg = -9.0, None
        for e01, e23 in itertools.product(g, g):
            grid = np.array(list(itertools.product(pos, pos, pos, pos)))  # e02, -e03, e12, e13 >= 0 (CHSH signs)
            Es = np.zeros((len(grid), 4, 4))
            Es[:, range(4), range(4)] = 1
            Es[:, 0, 1] = Es[:, 1, 0] = e01
            Es[:, 2, 3] = Es[:, 3, 2] = e23
            Es[:, 0, 2] = Es[:, 2, 0] = grid[:, 0]
            Es[:, 0, 3] = Es[:, 3, 0] = -grid[:, 1]
            Es[:, 1, 2] = Es[:, 2, 1] = grid[:, 2]
            Es[:, 1, 3] = Es[:, 3, 1] = grid[:, 3]
            ok = np.linalg.eigvalsh(Es).min(axis=1) > -1e-12
            if ok.any():
                s = grid[ok].sum(axis=1)
                if s.max() > best + 1e-12:
                    best, arg = s.max(), (e01, e23, grid[ok][s.argmax()])
        print(f"    m = {m:>2} ({64 * m:>4} states): largest S = {best:.6f}")
    # (c) the approach to 2 sqrt 2
    print("(c) S = 4p/q with p/q -> 1/sqrt 2 from below (E01 = E23 = 0); exact construction and gap:")
    for p, q in ((2, 3), (12, 17), (70, 99), (408, 577), (2378, 3363)):
        assert 2 * p * p < q * q
        c = Fr(p, q)
        E = [[Fr(1), Fr(0), c, -c], [Fr(0), Fr(1), c, c], [c, c, Fr(1), Fr(0)], [-c, c, Fr(0), Fr(1)]]
        N = table_from_E(E, q)
        assert check_flat(N) and chsh(N) == 4 * c
        if q <= 99:
            W, nst, _ = build_law(N)
            assert W == N
        gap = 2 * math.sqrt(2) - 4 * p / q
        print(f"    q = {q:>5} ({64 * q:>6} states): S = {4 * p}/{q} = {4 * p / q:.9f}; 2 sqrt 2 - S = {gap:.2e}"
              f" (sqrt 2 / q^2 = {math.sqrt(2) / q ** 2:.2e})")
    print("OK")


if __name__ == "__main__":
    main()
