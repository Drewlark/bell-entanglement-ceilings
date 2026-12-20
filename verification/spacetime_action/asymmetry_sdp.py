"""How much asymmetry between the two labs' weights does an escape from the common-angle prediction need?

Near-symmetric laws. W(x,a; y,b) = sum_s M_A(x,a,s) M_B(y,b,s) with (1 - eta) M_A <= M_B <= (1 + eta) M_A entrywise:
for every latent state, setting and outcome, the weight at lab B is within a factor 1 +- eta of the weight at lab A.
eta = 0 is the symmetric positive class of the headline prediction.

(a) Lower bounds (lifted relaxation). Write m = M_A(., s) and M_B(., s) = m + eta d with |d| <= m entrywise.
    * V = 1: perfect correlation at equal angles forces each latent state to answer deterministically at both labs,
      with the same assignment lambda (lab B's support lies inside lab A's). Grouping by lambda, each block
      C_lambda = sum_s v_s v_s^T with v_s = [f_s; d_s] in the cone {f >= 0, f + d >= 0, f - d >= 0} is relaxed to
      C_lambda PSD and L C_lambda L^T >= 0 entrywise, where L v lists the cone's defining inequalities.
    * V < 1: as in allpairs_sdp.py, each latent state's response is a product of independent per-setting draws; the
      blocks run over ordered pairs (lambda, mu) of the two labs' assignments, v = [f; d^mu] with |d^mu| <= f, and the
      f-f parts of (lambda, mu) and (mu, lambda) agree. Same PSD + L C L^T >= 0 relaxation.
    W = Z∘P with Z free (not necessarily symmetric). Outputs: the least spread 1 - Z_min/Z_max over the 16 ordered
    cells, and the least independence statistic E = f_eq - sum_i p_A(i) p_B(i) given marginals within eps = 0.1% of
    1/4 (E >= trace(Z)/16 - 1/4 - 4 eps^2, Z summing to 16). Both reduce to the certified symmetric values at eta = 0.

(b) Upper bounds (explicit laws). A local search over M_A >= 0 and |D| <= 1, M_B = M_A∘(1 + eta D), for a law with
    exactly flat Z; then, with M_A fixed, a linear program for the least eta reaching the table exactly. Such a law
    has no setting signature at all (spread 0, E = 0).

Numerical (solver tolerance about 1e-8); the lower bounds are not certified in exact arithmetic. Requires cvxpy with
Clarabel, and scipy. Runtime: about 3 min. Pre-registered guess: the signature vanishes at about 1% asymmetry for
S = 2.4; the lifted bound shows it survives to about 20%.
"""
import itertools
import math

import cvxpy as cp
import numpy as np
from scipy.optimize import linprog, minimize

from allpairs_sdp import table

CANON = [0.0, math.pi / 2, math.pi / 4, 3 * math.pi / 4]
N = 4
LAMBDAS = list(itertools.product((0, 1), repeat=N))
LIFT = np.block([[np.eye(N), np.zeros((N, N))], [np.eye(N), np.eye(N)], [np.eye(N), -np.eye(N)]])


def _finish(cons, Z, objective, eps):
    if objective == "spread":
        t = cp.Variable()
        prob = cp.Problem(cp.Maximize(t), cons + [Z <= 1, Z >= t])
    else:
        rows, cols = cp.sum(Z, axis=1), cp.sum(Z, axis=0)
        cons = cons + [cp.sum(Z) == N * N, rows <= N + N * N * eps, rows >= N - N * N * eps,
                       cols <= N + N * N * eps, cols >= N - N * N * eps]
        prob = cp.Problem(cp.Minimize(cp.trace(Z)), cons)
    prob.solve(solver="CLARABEL")
    assert prob.status == "optimal", prob.status
    if objective == "spread":
        return max(1 - float(t.value), 0.0)
    return float(prob.value) / (N * N) - 0.25 - 4 * eps * eps


def lower_bound(V, eta, objective="spread", eps=0.001):
    P = table(CANON, V)
    Z = cp.Variable((N, N))
    cons = []
    if V == 1.0:
        blocks = {(i, i): cp.Variable((2 * N, 2 * N), symmetric=True) for i in range(len(LAMBDAS))}
    else:
        blocks = {(i, j): cp.Variable((2 * N, 2 * N), symmetric=True)
                  for i in range(len(LAMBDAS)) for j in range(len(LAMBDAS))}
        for i, j in blocks:
            if i < j:
                cons.append(blocks[(i, j)][:N, :N] == blocks[(j, i)][:N, :N])
    for g in blocks.values():
        cons += [g >> 0, LIFT @ g @ LIFT.T >= 0]
    for x, y, ia, ib in itertools.product(range(N), range(N), (0, 1), (0, 1)):
        terms = [g[x, y] + eta * g[x, N + y] for (i, j), g in blocks.items()
                 if LAMBDAS[i][x] == ia and LAMBDAS[j][y] == ib]
        lhs = cp.sum(cp.hstack(terms)) if terms else 0
        cons.append(lhs == Z[x, y] * P[x, y, ia, ib])
    return _finish(cons, Z, objective, eps)


def threshold(V, objective, lo, hi, tol=2e-3):
    while hi - lo > tol:
        mid = (lo + hi) / 2
        if lower_bound(V, mid, objective) > 1e-6:
            lo = mid
        else:
            hi = mid
    return lo


def flat_target(V):
    P = table(CANON, V)
    Wt = np.zeros((2 * N, 2 * N))
    for x, y, ia, ib in itertools.product(range(N), range(N), (0, 1), (0, 1)):
        Wt[2 * x + ia, 2 * y + ib] = P[x, y, ia, ib] / N ** 2
    return Wt


def det_mask(per=4):
    """V = 1 structure: each column answers one outcome per setting (an assignment lambda)."""
    cols = []
    for lam in LAMBDAS:
        for _ in range(per):
            m = np.zeros(2 * N)
            for x in range(N):
                m[2 * x + lam[x]] = 1
            cols.append(m)
    return np.array(cols).T


def explicit_escape(V, eta, K, mask, seed=1, restarts=120):
    """Local search for an exactly flat-Z law at asymmetry eta, then an LP for the least eta with M_A fixed."""
    Wt = flat_target(V)
    rng = np.random.default_rng(seed)
    nA = 2 * N * K

    def f(z):
        MA = z[:nA].reshape(2 * N, K) * mask
        D = z[nA:2 * nA].reshape(2 * N, K)
        Q = 1 + eta * D
        MB = MA * Q
        R = MA @ MB.T - z[-1] * Wt
        gA = (2 * R @ MB + 2 * (R.T @ MA) * Q) * mask
        gD = 2 * (R.T @ MA) * MA * eta
        return (R * R).sum(), np.concatenate([gA.ravel(), gD.ravel(), [-2 * (R * Wt).sum()]])

    for _ in range(restarts):
        z0 = np.concatenate([rng.random(nA) * 0.1, rng.uniform(-1, 1, nA), [1.0]])
        res = minimize(f, z0, jac=True, method="L-BFGS-B",
                       bounds=[(0, None)] * nA + [(-1, 1)] * nA + [(1e-3, None)],
                       options={"maxiter": 50000, "ftol": 1e-32, "gtol": 1e-16})
        if math.sqrt(res.fun) / (res.x[-1] * np.linalg.norm(Wt)) < 1e-9:
            break
    else:
        return None
    MA = res.x[:nA].reshape(2 * N, K) * mask
    nv = 2 * N * K + 2
    A_eq, b_eq = [], []
    for i, j in itertools.product(range(2 * N), repeat=2):
        row = np.zeros(nv)
        prod = MA[i] * MA[j]
        row[j * K:(j + 1) * K] = prod
        row[-2] = -Wt[i, j]
        A_eq.append(row)
        b_eq.append(-prod.sum())
    A_ub = []
    for v in range(2 * N * K):
        for sgn in (1, -1):
            row = np.zeros(nv)
            row[v], row[-1] = sgn, -1
            A_ub.append(row)
    cost = np.zeros(nv)
    cost[-1] = 1
    lp = linprog(cost, A_ub=np.array(A_ub), b_ub=np.zeros(len(A_ub)), A_eq=np.array(A_eq), b_eq=np.array(b_eq),
                 bounds=[(-1, 1)] * (2 * N * K) + [(0, None), (0, None)], method="highs")
    assert lp.status == 0, lp.message
    D = lp.x[:2 * N * K].reshape(2 * N, K)
    MB = MA * (1 + D)
    W = MA @ MB.T
    Z = W.reshape(N, 2, N, 2).sum(axis=(1, 3))
    assert (MA >= 0).all() and (MB >= -1e-12).all()
    ratio = np.abs(D[MA > 0]).max()
    return ratio, np.abs(W / W.sum() - Wt).max(), 1 - Z.min() / Z.max()


def main():
    print("(a) Lower bounds over near-symmetric laws (lifted relaxation)")
    for V, etas in ((1.0, (0.0, 0.01, 0.05, 0.1, 0.2, 0.3)), (0.85, (0.0, 0.01, 0.05, 0.1, 0.15))):
        print(f"V = {V}, S = {2 * math.sqrt(2) * V:.4f}")
        print(f"{'eta':>8}{'least spread >=':>17}{'least E (eps 0.1%) >=':>24}")
        for eta in etas:
            print(f"{eta:>8.3f}{lower_bound(V, eta):>17.6f}{lower_bound(V, eta, 'E'):>+24.6f}")
    print("\nAsymmetry at which the lower bound reaches zero:")
    for V, lo, hi in ((1.0, 0.3, 0.5), (0.85, 0.1, 0.3)):
        print(f"  V = {V}: spread at eta = {threshold(V, 'spread', lo, hi):.3f}, E at eta = {threshold(V, 'E', lo, hi):.3f}")
    print("\n(b) Explicit laws with exactly flat Z (no setting signature):")
    for V, eta, K, mask in ((1.0, 0.6, 64, det_mask(4)), (0.85, 0.35, 64, np.ones((2 * N, 64)))):
        out = explicit_escape(V, eta, K, mask)
        assert out is not None
        r, err, spread = out
        print(f"  V = {V}: largest weight ratio |M_B/M_A - 1| = {r:.4f}; table error {err:.1e}; spread {spread:.1e}")
        assert err < 1e-6
    print("OK")


if __name__ == "__main__":
    main()
