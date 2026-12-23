#!/usr/bin/env python3
"""
Which symmetry class of random matrices reaches Tsirelson's value?  Companion to lean/BellCeilings/DysonClasses.lean.

Two eigen-angles from Dyson's circular ensembles have density |sin(D/2)|^beta: beta = 1 (time-reversal symmetric, real),
2 (unitary, complex), 4 (self-dual, quaternion).  After relabelling one lab the coupling is K(D) = |cos(D/2)|^beta.

  DC1. Fourier coefficients of K, and K is positive semidefinite iff beta is an even integer.
  DC2. Matrices of the three classes reproduce the densities (equilibrium, and forward-only random kicks from the identity).
  DC3. Sharp antipodal readout: S and setting frequencies.
  DC4. Readouts whose settings carry no information about the distant angle (condition N): lower bounds on the best S from an optimiser
       for beta = 2, 4.  Upper bounds are the Lean theorems, not this script.
  DC5. beta = 1 with flat frequencies only (not condition N): a table above 2 exists, and it signals.

Dependencies: numpy, scipy.  About 30 s.
"""
from math import gamma, pi, sqrt
import numpy as np
from scipy.optimize import minimize

SGN = np.array([[1, 1], [1, -1]])                    # E(a0,b0) + E(a0,b1) + E(a1,b0) - E(a1,b1)


def coef(beta, k):
    """k-th harmonic of |cos(D/2)|^beta relative to its mean"""
    b = beta / 2; z = 1 + b - k
    return 0.0 if z <= 0 and abs(z - round(z)) < 1e-12 else gamma(1 + b) ** 2 / (gamma(1 + b + k) * gamma(z))


def dc1():
    x = (np.arange(200000) + .5) * 2 * pi / 200000
    for beta in (.5, 1, 1.5, 2, 3, 4, 5, 6):
        K = abs(np.cos(x / 2)) ** beta
        assert max(abs((K * np.cos(k * x)).mean() / K.mean() - coef(beta, k)) for k in range(1, 9)) < 1e-7
    for beta in np.round(np.arange(.1, 8.01, .1), 1):
        c = [coef(beta, k) for k in range(1, 60)]; even = abs(beta / 2 - round(beta / 2)) < 1e-9
        assert (min(c) >= 0) == even and (0.0 in c) == even
    print("DC1: harmonics match; over beta = 0.1, 0.2, ..., 8.0 the kernel is PSD, and has a vanishing harmonic, only for beta = 2, 4, 6, 8")
    for beta in (1, 2, 4):
        print(f"     beta {beta}: harmonics 1-5 =", " ".join(f"{coef(beta, k):+.4f}" for k in range(1, 6)))


def haar(n, d, g):
    q, r = np.linalg.qr(g.normal(size=(n, d, d)) + 1j * g.normal(size=(n, d, d))); e = np.einsum("nii->ni", r)
    return q * (e / abs(e))[:, None, :]


J = np.kron(np.eye(2), np.array([[0, 1], [-1, 0]])).astype(complex)
CLASS = {1: lambda S, V: V.transpose(0, 2, 1) @ S @ V, 2: lambda S, V: S @ V, 4: lambda S, V: J @ V.transpose(0, 2, 1) @ J.T @ S @ V}


def eigen_difference(S, beta):
    w = np.angle(np.linalg.eigvals(S))
    if beta < 4:
        return w[:, 0] - w[:, 1]
    p = np.exp(1j * w); d = abs(p[:, :1] - p[:, 1:]); assert d.min(1).max() < 1e-10      # Kramers pairs
    return w[:, 0] - w[np.arange(len(w)), np.array([2, 1, 1])[d.argmin(1)]]


def dc2():
    g = np.random.default_rng(1)
    for beta in (1, 2, 4):
        d = 4 if beta == 4 else 2; eq = eigen_difference(CLASS[beta](np.eye(d), haar(100_000, d, g)), beta)
        S = np.tile(np.eye(d, dtype=complex), (10_000, 1, 1))
        for _ in range(150):
            H = g.normal(size=S.shape) + 1j * g.normal(size=S.shape); H = (H + H.conj().transpose(0, 2, 1)) / 2
            A = np.eye(d) + .1j * H; S = CLASS[beta](S, np.linalg.solve(A.conj().transpose(0, 2, 1), A))      # Cayley step, exactly unitary
        for name, D in (("equilibrium", eq), ("forward-only", eigen_difference(S, beta))):
            z = [(np.cos(k * D).mean() - (-1) ** k * coef(beta, k)) * len(D) ** .5 / np.cos(k * D).std() for k in (1, 2)]
            print(f"DC2: beta {beta} {name:12s} <cos D> = {np.cos(D).mean():+.4f} (exact {-coef(beta, 1):+.4f}), <cos 2D> = {np.cos(2 * D).mean():+.4f} (exact {coef(beta, 2):+.4f})")
            assert max(map(abs, z)) < 5


def dc3():
    w = lambda beta, D: (abs(np.cos(D / 2)) ** beta, abs(np.sin(D / 2)) ** beta)
    for beta, s, z in ((1, 1.6568542, .7653669), (2, 2 * sqrt(2), 1), (4, 3.7712362, 4 / 3)):
        E = lambda D: (w(beta, D)[0] - w(beta, D)[1]) / sum(w(beta, D)); S = 3 * E(pi / 4) - E(3 * pi / 4); Z = sum(w(beta, 0.)) / sum(w(beta, pi / 4))
        print(f"DC3: beta {beta}, sharp readout: S = {S:.4f}, equal settings {Z:.4f} times as frequent as settings 45 degrees apart"); assert abs(S - s) < 1e-6 and abs(Z - z) < 1e-6


def kernel(beta, n):
    x = 2 * pi * np.arange(n) / n; K = abs(np.cos((x[:, None] - x[None]) / 2)) ** beta; return x, K / (K.sum() / n)


def lobes(g, x):
    k = g.choice([1, 3, 10, 40]); v = np.array([[np.exp(k * (np.cos(x - q - o * pi) - 1)) for o in (0, 1)] for q in g.random(4) * 2 * pi])
    v = v * (1 + .3 * g.random(v.shape)) + .01 * g.random(v.shape); return v / v.sum((1, 2), keepdims=True)


def best(beta, n, starts, condition_n):
    """settings 0, 1 | 2, 3; largest S found, with the table's flatness and signalling"""
    x, K = kernel(beta, n); top = (0,)
    def S(v):
        f = v.reshape(4, 2, n); D = f[:, 0] - f[:, 1]; G = np.zeros((4, n)); G[:2] = SGN @ D[2:] @ K; G[2:] = SGN.T @ D[:2] @ K
        return -(D[:2] * G[:2]).sum(), -np.stack([G, -G], 1).ravel()
    W = lambda v: v.reshape(4, 2, n).sum(1); P = [(s, t) for s in range(4) for t in range(s, 4)]
    if condition_n:                                   # K F_s the same for all s: equal harmonics up to beta/2, linear in the weights
        H = np.vstack([np.ones(n)] + [h for k in range(1, beta // 2 + 1) for h in (np.cos(k * x), np.sin(k * x))]); A = np.zeros((3, len(H), 4, 2, n))
        for s in range(3):
            A[s, :, 0], A[s, :, s + 1] = H[:, None], -H[:, None]
        A = A.reshape(3 * len(H), -1); con = lambda v: np.append(A @ v, W(v)[0] @ K @ W(v)[0] - 1)
        def jac(v):
            q = np.zeros((4, 2, n)); q[0] = 2 * K @ W(v)[0]; return np.vstack([A, q.ravel()])
    else:
        con = lambda v: np.array([W(v)[s] @ K @ W(v)[t] - 1 for s, t in P])
        def jac(v):
            F = W(v) @ K; out = []
            for s, t in P:
                G = np.zeros((4, n)); G[s] += F[t]; G[t] += F[s]; out.append(np.stack([G, G], 1).ravel())
            return np.array(out)
    for seed in range(starts):
        r = minimize(S, lobes(np.random.default_rng(seed), x).ravel(), jac=True, bounds=[(0, None)] * (8 * n), constraints=dict(type="eq", fun=con, jac=jac), method="SLSQP", options=dict(maxiter=400, ftol=1e-11))
        v = np.maximum(r.x, 0); F = W(v); G = v.reshape(4, 2, n)[:, 0] - v.reshape(4, 2, n)[:, 1]
        flat = abs(F @ K @ F.T - 1).max(); M = G @ K @ F.T; blind = np.ptp(F @ K, axis=0).max()
        if flat < 1e-6 and -S(v)[0] > top[0]:
            top = (-S(v)[0], flat, np.ptp(M, axis=1).max(), blind)
    return top


def dc4_dc5():
    for beta, floor in ((2, 2 * sqrt(2) - 1e-5), (4, 2.05)):
        s, flat, sig, blind = best(beta, 16, 24, True); assert floor < s < 2 * sqrt(2) + 1e-5 and sig < 1e-5
        print(f"DC4: beta {beta}, condition N, 16 angles: S = {s:.4f} found (flat to {flat:.0e}, signalling {sig:.0e}, distant angle's distribution varies by {blind:.0e})")
    s, flat, sig, blind = best(1, 16, 12, False); assert s > 2.5 and sig > .1 and blind > .01
    print(f"DC5: beta 1, flat frequencies only: S = {s:.4f} found (flat to {flat:.0e}), but an outcome mean changes by {sig:.2f} with the distant setting; condition N violated by {blind:.2f}")


if __name__ == "__main__":
    dc1(); dc2(); dc3(); dc4_dc5(); print("all checks passed")
