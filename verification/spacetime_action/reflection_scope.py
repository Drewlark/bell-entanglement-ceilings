"""Which mirror-symmetric local laws fall in the symmetric positive class of the common-angle prediction?

Setting. A local all-at-once law with positive weights (a Markov random field), invariant under a reflection theta
that swaps the two labs; lab B's apparatus is the mirror image of lab A's. W(i, j) is the weight of lab A reading
i = (x, a) and lab B reading j = (y, b).

1. Site reflection (the mirror plane P is a set of sites, fixed pointwise, and no factor touches both sides). With
   the factors split as Phi_L(sigma_L, sigma_P) Phi_P(sigma_P) Phi_L(theta sigma_R, sigma_P),
       W(i, j) = sum_{s in configs of P} m_i(s) m_j(s),   m_i(s) = sqrt(Phi_P(s)) sum_{sigma_L: reads i} Phi_L(sigma_L, s),
   which is the symmetric positive class with the latent state s = the configuration on the mirror plane
   (site reflection positivity; Froehlich, Israel, Lieb and Simon, Commun. Math. Phys. 62, 1 (1978)).
   Checked below on random laws.

2. Bond reflection (the mirror plane cuts bonds; no site is fixed). With a crossing factor K(u, v) = K(v, u) >= 0
   between the boundary sites,  W = sum_{u, v} A(u) K(u, v) A(v)^T.  If K is completely positive the law is again in
   the class. If K is not positive semidefinite, reflection positivity fails, and the class is lost entirely: with K
   the permutation matrix of an involution pi on the boundary states, every symmetric non-negative W is reachable.
   Below, an explicit bond-reflection law reproduces the four-angle V = 1 table (S = 2 sqrt 2) with exactly flat
   setting-pair frequencies, so no setting log can see it.

numpy only. Runtime: under 1 s. Plan and verdicts: PLAN_symmetry_scope.md (project workspace).
"""
import itertools
import math

import numpy as np


def quantum_table(thetas, V=1.0):
    """W(i, j) for i = (x, a), j = (y, b) with flat Z: W = P(a, b | x, y) / n^2."""
    n = len(thetas)
    W = np.zeros((2 * n, 2 * n))
    for x, y in itertools.product(range(n), repeat=2):
        c = V * math.cos(thetas[x] - thetas[y])
        for ia, a in enumerate((1, -1)):
            for ib, b in enumerate((1, -1)):
                W[2 * x + ia, 2 * y + ib] = (1 + a * b * c) / 4 / n ** 2
    return W


def chsh(W, n):
    """Best CHSH value over two settings per side, from the conditional table P = W / Z."""
    Z = W.reshape(n, 2, n, 2).sum(axis=(1, 3))
    P = W.reshape(n, 2, n, 2) / Z[:, None, :, None]
    E = P[:, 0, :, 0] + P[:, 1, :, 1] - P[:, 0, :, 1] - P[:, 1, :, 0]
    best = -9.0
    for x0, x1, y0, y1 in itertools.product(range(n), repeat=4):
        for sg in itertools.product((1, -1), repeat=4):
            if np.prod(sg) == -1:
                best = max(best, sg[0] * E[x0, y0] + sg[1] * E[x0, y1] + sg[2] * E[x1, y0] + sg[3] * E[x1, y1])
    return best, Z


def site_reflection_check(rng, trials=200):
    """Random site-reflection-symmetric laws: brute-force W equals the class form sum_s m(s) m(s)^T."""
    worst = 0.0
    for _ in range(trials):
        nL, nP, nread = rng.integers(2, 7), rng.integers(1, 6), 8
        PhiL = rng.random((nL, nP)) * (rng.random((nL, nP)) < 0.7)
        PhiP = rng.random(nP)
        read = rng.integers(0, nread, nL)  # lab reading of each left configuration; the mirror reads the same
        W = np.zeros((nread, nread))
        for l, p, r in itertools.product(range(nL), range(nP), range(nL)):  # sigma_R = theta(r)
            W[read[l], read[r]] += PhiL[l, p] * PhiP[p] * PhiL[r, p]
        m = np.zeros((nread, nP))
        for l, p in itertools.product(range(nL), range(nP)):
            m[read[l], p] += PhiL[l, p]
        m *= np.sqrt(PhiP)[None, :]
        worst = max(worst, np.abs(W - m @ m.T).max() / max(W.max(), 1e-300))
    return worst


def bond_reflection_law(Wt):
    """Bond-reflection law reproducing a symmetric non-negative target Wt exactly.
    Boundary states u = (i, j) with Wt[i, j] > 0; pi(i, j) = (j, i); K = permutation matrix of pi;
    lab-boundary factor A(u)[l] = [l = i] sqrt(Wt[i, j]), the same function on both sides."""
    k = Wt.shape[0]
    states = [(i, j) for i in range(k) for j in range(k) if Wt[i, j] > 0]
    index = {u: t for t, u in enumerate(states)}
    A = np.zeros((k, len(states)))
    for t, (i, j) in enumerate(states):
        A[i, t] = math.sqrt(Wt[i, j])
    K = np.zeros((len(states), len(states)))
    for t, (i, j) in enumerate(states):
        K[t, index[(j, i)]] = 1.0
    return A, K


def main():
    rng = np.random.default_rng(7)
    err = site_reflection_check(rng)
    print(f"Site reflection: 200 random mirror-symmetric laws, W = sum_s m(s) m(s)^T to relative error {err:.1e}")
    assert err < 1e-12

    canon = [0.0, math.pi / 2, math.pi / 4, 3 * math.pi / 4]
    n = len(canon)
    Wt = quantum_table(canon)
    A, K = bond_reflection_law(Wt)
    assert np.allclose(K, K.T) and (K >= 0).all() and (A >= 0).all()
    W = A @ K @ A.T
    S, Z = chsh(W, n)
    eig = np.linalg.eigvalsh(K)
    print(f"Bond reflection with a swap across the cut ({K.shape[0]} boundary states):")
    print(f"  reproduces the target table to {np.abs(W - Wt).max():.1e}; CHSH = {S:.6f} (2 sqrt 2 = {2 * math.sqrt(2):.6f})")
    print(f"  setting-pair frequencies: spread (max - min)/max = {1 - Z.min() / Z.max():.1e}, "
          f"equal-angle excess E = {np.trace(Z) / Z.sum() - (Z.sum(1) / Z.sum()) @ (Z.sum(0) / Z.sum()):+.1e}")
    print(f"  crossing kernel eigenvalues: min {eig.min():+.0f}, max {eig.max():+.0f} (not PSD: reflection positivity fails)")
    assert abs(S - 2 * math.sqrt(2)) < 1e-9 and 1 - Z.min() / Z.max() < 1e-12 and eig.min() < -0.5
    print("OK")


if __name__ == "__main__":
    main()
