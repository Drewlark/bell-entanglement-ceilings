"""Least normaliser variation of the symmetric positive class on a common-angle Bell test (all pairs logged).

Class. One weight M(x, a, s) >= 0 for both labs; W(x,a; y,b) = sum_s M(x,a,s) M(y,b,s) is completely positive, and
reproducing a table means W(x,a; y,b) = Z(x,y) P(a,b|x,y) for every pair of settings, equal ones included.

Target. A maximally entangled pair with visibility V = 1, P(a,b|x,y) = (1 + a b cos(theta_x - theta_y))/4 (Bloch
angles), both labs drawing from the same N angles. Perfect correlation at equal angles forces sum_s M(x,+,s) M(x,-,s) = 0,
so each latent state answers deterministically. Grouping latent states by their assignment lambda in {+-1}^N gives
    W = sum_lambda E_lambda(G_lambda),   E_lambda(G)(x,a; y,b) = G(x,y) [a = lambda_x][b = lambda_y],
with each G_lambda (the Gram matrix of the weights f_x(s) within the group) completely positive.

* N = 4: a 4x4 matrix is completely positive iff it is PSD and entrywise non-negative (Maxfield and Minc), so the SDP
  below is exact: it gives the least dZ = 1 - Z_min/Z_max over all 16 pairs.
* N = 8: PSD + non-negative is an outer approximation of the completely positive cone, so the SDP gives a certified
  lower bound on the least dZ.
* Sanity check: the plain 8x8 relaxation (W PSD and non-negative, without the determinism structure) gives dZ = 0,
  because the quantum table with flat Z is itself a Gram matrix of non-negative entries.

* Any visibility: each latent state's response is a product of two independent deterministic assignments, one per
  lab's draw, so W = sum_{lambda, mu} E_{lambda mu}(G_{lambda mu}) with G_{lambda mu} completely positive. Dropping the
  coupling between lambda and mu is an outer relaxation: a certified lower bound for every V, exact at V = 1.

Requires cvxpy with the Clarabel solver (solver tolerance about 1e-8). Runtime: about 10 s. Pre-registered
before running: a positive least dZ at S = 2 sqrt 2 on four angles (confirmed: 9.17%, exact).
"""
import itertools
import math

import cvxpy as cp
import numpy as np


def table(thetas, V=1.0):
    n = len(thetas)
    P = np.zeros((n, n, 2, 2))
    for x, y in itertools.product(range(n), repeat=2):
        c = V * math.cos(thetas[x] - thetas[y])
        for ia, a in enumerate((1, -1)):
            for ib, b in enumerate((1, -1)):
                P[x, y, ia, ib] = (1 + a * b * c) / 4
    return P


def least_dz_deterministic(thetas, solver="CLARABEL"):
    """max t s.t. t <= Z <= 1 and Z∘P = sum_lambda E_lambda(G_lambda), G_lambda PSD and non-negative."""
    n = len(thetas)
    P = table(thetas, 1.0)
    lambdas = list(itertools.product((0, 1), repeat=n))  # outcome index per setting: 0 -> +1, 1 -> -1
    G = [cp.Variable((n, n), symmetric=True) for _ in lambdas]
    Z = cp.Variable((n, n), symmetric=True)
    t = cp.Variable()
    cons = []
    for g in G:
        cons += [g >> 0, g >= 0]
    for x, y in itertools.product(range(n), repeat=2):
        if y < x:
            continue
        for ia, ib in itertools.product((0, 1), repeat=2):
            terms = [g[x, y] for g, lam in zip(G, lambdas) if lam[x] == ia and lam[y] == ib]
            lhs = cp.sum(cp.hstack(terms)) if terms else 0
            cons.append(lhs == Z[x, y] * P[x, y, ia, ib])
        cons += [Z[x, y] <= 1, Z[x, y] >= t]
    prob = cp.Problem(cp.Maximize(t), cons)
    prob.solve(solver=solver)
    assert prob.status == "optimal", prob.status
    return 1 - float(t.value), Z.value


def least_dz_plain(thetas, V=1.0, solver="CLARABEL"):
    """Plain relaxation: W (2n x 2n) PSD and non-negative with W = Z∘P."""
    n = len(thetas)
    P = table(thetas, V)
    W = cp.Variable((2 * n, 2 * n), symmetric=True)
    Z = cp.Variable((n, n), symmetric=True)
    t = cp.Variable()
    cons = [W >> 0, W >= 0]
    for x, y in itertools.product(range(n), repeat=2):
        if y < x:
            continue
        for ia, ib in itertools.product((0, 1), repeat=2):
            cons.append(W[2 * x + ia, 2 * y + ib] == Z[x, y] * P[x, y, ia, ib])
        cons += [Z[x, y] <= 1, Z[x, y] >= t]
    prob = cp.Problem(cp.Maximize(t), cons)
    prob.solve(solver=solver)
    assert prob.status == "optimal", prob.status
    return 1 - float(t.value)


def least_dz_pairs(thetas, V, solver="CLARABEL"):
    """Certified lower bound at any visibility: each latent state's response is a product of two independent
    deterministic assignments (lambda for one lab's draw, mu for the other's), so
    W = sum_{lambda, mu} E_{lambda mu}(G_{lambda mu}) with G_{lambda mu} = G_{mu lambda} completely positive.
    Dropping the product coupling between lambda and mu is an outer relaxation; it is exact at V = 1."""
    n = len(thetas)
    P = table(thetas, V)
    lambdas = list(itertools.product((0, 1), repeat=n))
    pairs = [(i, j) for i in range(len(lambdas)) for j in range(i, len(lambdas))]
    G = {pq: cp.Variable((n, n), symmetric=True) for pq in pairs}
    Z = cp.Variable((n, n), symmetric=True)
    t = cp.Variable()
    cons = []
    for g in G.values():
        cons += [g >> 0, g >= 0]
    for x, y in itertools.product(range(n), repeat=2):
        for ia, ib in itertools.product((0, 1), repeat=2):
            terms = []
            for (i, j), g in G.items():
                lam, mu = lambdas[i], lambdas[j]
                if lam[x] == ia and mu[y] == ib:
                    terms.append(g[x, y])
                if i != j and mu[x] == ia and lam[y] == ib:
                    terms.append(g[x, y])
            lhs = cp.sum(cp.hstack(terms)) if terms else 0
            cons.append(lhs == Z[x, y] * P[x, y, ia, ib])
        if x <= y:
            cons += [Z[x, y] <= 1, Z[x, y] >= t]
    prob = cp.Problem(cp.Maximize(t), cons)
    prob.solve(solver=solver)
    assert prob.status == "optimal", prob.status
    return 1 - float(t.value)


def chsh_of(thetas):
    """Largest CHSH value over choices of two settings per side from the set, for the V = 1 table."""
    n = len(thetas)
    E = np.array([[math.cos(thetas[x] - thetas[y]) for y in range(n)] for x in range(n)])
    best = -9.0
    for x0, x1, y0, y1 in itertools.product(range(n), repeat=4):
        for sgn in itertools.product((1, -1), repeat=4):
            if np.prod(sgn) != -1:
                continue
            best = max(best, sgn[0] * E[x0, y0] + sgn[1] * E[x0, y1] + sgn[2] * E[x1, y0] + sgn[3] * E[x1, y1])
    return best


def main():
    canon = [0.0, math.pi / 2, math.pi / 4, 3 * math.pi / 4]
    print(f"Four canonical Bloch angles; best CHSH value on the set: {chsh_of(canon):.6f}")
    d_plain = least_dz_plain(canon)
    print(f"  plain PSD + non-negative relaxation (no determinism): least dZ = {d_plain:.2e}")
    d4, Z4 = least_dz_deterministic(canon)
    print(f"  exact (deterministic groups, CP = DNN for 4x4):       least dZ = {d4:.6f}")
    print("  optimal Z (rows/cols: 0, pi/2, pi/4, 3pi/4):")
    print(np.array2string(Z4 / Z4.max(), precision=4, suppress_small=True))
    eight = [k * math.pi / 8 for k in range(8)]
    print(f"\nEight Bloch angles k pi/8; best CHSH value on the set: {chsh_of(eight):.6f}")
    d8, _ = least_dz_deterministic(eight)
    print(f"  certified lower bound (DNN outer approximation of CP for 8x8 blocks): least dZ >= {d8:.6f}")
    print("\nVisibility sweep, four canonical angles (certified lower bound; exact at V = 1):")
    print(f"{'V':>8}{'S = 2 sqrt2 V':>15}{'least dZ >=':>14}")
    for V in (1.0, 0.99, 0.97, 0.95, 0.9, 0.85, 0.8, 0.75, 1 / math.sqrt(2)):
        print(f"{V:>8.4f}{2 * math.sqrt(2) * V:>15.4f}{max(least_dz_pairs(canon, V), 0.0):>14.6f}")


if __name__ == "__main__":
    main()
