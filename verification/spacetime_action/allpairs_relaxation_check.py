"""Validity check for the V < 1 relaxation in allpairs_sdp.py / allpairs_certificate.py.

Every law in the symmetric positive class must be a feasible point of the relaxation. For random laws (non-negative
weights M(x, a, s), four settings) this script builds the decomposition the relaxation assumes,
    p_x(a | s) = M(x, a, s) / f_x(s),  q_s(lambda) = prod_z p_z(lambda_z | s),
    G_{lambda mu} = sum_s q_s(lambda) q_s(mu) f_s f_s^T,
and checks that (i) every block G_{lambda mu} is symmetric, PSD and non-negative, with G_{lambda mu} = G_{mu lambda},
and (ii) sum over ordered (lambda, mu) of E_{lambda mu}(G_{lambda mu}) reproduces W(x,a; y,b) = sum_s M(x,a,s) M(y,b,s)
on every pair of settings, equal ones included. The weight q_s(lambda) is one number per latent state and full
assignment, so the mixed blocks are weighted Gram matrices of the same vectors f_s, not cross-Gram matrices.
Runtime: a few seconds.
"""
import itertools

import numpy as np

rng = np.random.default_rng(7)
n = 4
LAMBDAS = list(itertools.product((0, 1), repeat=n))
worst_eig, worst_neg, worst_sym, worst_rec = 0.0, 0.0, 0.0, 0.0
for trial in range(300):
    q = int(rng.integers(2, 40))
    M = rng.exponential(size=(n, 2, q)) ** rng.uniform(0.5, 3)
    M *= rng.random((n, 2, q)) < rng.uniform(0.4, 1.0)
    M += 1e-15
    f = M.sum(axis=1)                       # n x q
    p = M / f[:, None, :]                   # n x 2 x q
    W = np.einsum("xas,ybs->xayb", M, M)
    qs = np.array([[np.prod([p[z, lam[z], s] for z in range(n)]) for s in range(q)] for lam in LAMBDAS])
    rec = np.zeros_like(W)
    for i, lam in enumerate(LAMBDAS):
        for j, mu in enumerate(LAMBDAS):
            G = np.einsum("s,xs,ys->xy", qs[i] * qs[j], f, f)
            Gt = np.einsum("s,xs,ys->xy", qs[j] * qs[i], f, f)
            scale = max(np.abs(G).max(), 1e-300)
            worst_sym = max(worst_sym, np.abs(G - G.T).max() / scale, np.abs(G - Gt).max() / scale)
            worst_eig = min(worst_eig, np.linalg.eigvalsh((G + G.T) / 2).min() / max(G.max(), 1e-300))
            worst_neg = min(worst_neg, G.min())
            for x, y in itertools.product(range(n), repeat=2):
                rec[x, lam[x], y, mu[y]] += G[x, y]
    worst_rec = max(worst_rec, np.abs(rec - W).max() / W.max())
print(f"300 random laws: max relative asymmetry {worst_sym:.1e}, min relative eigenvalue {worst_eig:.1e}, "
      f"min entry {worst_neg:.1e}, max relative reconstruction error {worst_rec:.1e}")
assert worst_sym < 1e-12 and worst_eig > -1e-12 and worst_neg >= 0 and worst_rec < 1e-12
print("OK: every law is a feasible point of the relaxation")
