#!/usr/bin/env python3
"""Numerical companion to lean/BellCeilings/ChainCosine.lean (nothing here is a proof; the theorems are in Lean).

  1  the fan identity behind the chain bound, on random vectors
  2  the stability bound |E(i,j) - cos((i-j) pi/N)| <= sqrt(7 N eps), N = 2n, on random chains near the maximum
  3  how sharp it is: m equal arcs psi/m and N - m equal arcs (pi - psi)/(N - m), checked to be an actual law
  4  the trained chains of wwt_t2_chained.py (stage free) against the same bound
"""
import json
import math
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
rng = np.random.default_rng(20261221)


def chain(u):
    N = len(u)
    return sum(u[j] @ u[j + 1] for j in range(N - 1)) - u[N - 1] @ u[0]


# 1
worst = 0.0
for N in (4, 6, 8, 14, 32):
    t = math.pi / N
    for _ in range(100):
        u = rng.normal(size=(N, 5))
        lhs = math.cos(t) * (u ** 2).sum() - chain(u)
        rhs = sum(((math.sin(t) * u[0] - math.sin((j + 1) * t) * u[j] + math.sin(j * t) * u[j + 1]) ** 2).sum()
                  / (2 * math.sin(j * t) * math.sin((j + 1) * t)) for j in range(1, N - 1))
        worst = max(worst, abs(lhs - rhs) / abs(lhs))
assert worst < 1e-9
print(f"1. fan identity: largest relative error {worst:.1e}")

# 2
top = 0.0
for N in (4, 6, 8, 12, 24):
    i = np.arange(N)
    C = np.cos((i[:, None] - i[None, :]) * math.pi / N)
    for size in 10.0 ** np.arange(-4, 0.5, 0.5):
        for _ in range(200):
            u = np.zeros((N, 6))
            u[:, 0], u[:, 1] = np.cos(i * math.pi / N), np.sin(i * math.pi / N)
            u += size * rng.normal(size=u.shape)
            u /= np.maximum(1.0, np.linalg.norm(u, axis=1))[:, None]
            eps = N * math.cos(math.pi / N) - chain(u)
            assert eps > -1e-12
            if eps > 1e-10:
                top = max(top, np.abs(u @ u.T - C).max() / math.sqrt(N * eps))
assert top < math.sqrt(7)
print(f"2. random chains: largest |E - cos| / sqrt(N eps) = {top:.3f}, bound sqrt(7) = {math.sqrt(7):.3f}")

# 3
for N in (4, 8, 16, 64):
    best = small = 0.0
    for m in range(1, N):
        for psi in np.linspace(0, math.pi, 721):
            eps = N * math.cos(math.pi / N) - m * math.cos(psi / m) - (N - m) * math.cos((math.pi - psi) / (N - m))
            assert eps > -1e-12
            if eps > 1e-9:
                q = abs(math.cos(psi) - math.cos(m * math.pi / N)) / math.sqrt(N * eps)
                best = max(best, q)
                small = max(small, q) if eps < 1e-3 else small
    m, psi = N // 2, math.pi / 2 + 0.05
    ang = np.concatenate([np.arange(m) * psi / m, psi + np.arange(N - m) * (math.pi - psi) / (N - m)])
    E = np.cos(ang[:, None] - ang[None, :])
    s = np.array([1.0, -1.0])
    W = np.kron(np.ones((N, N)), np.ones((2, 2))) + np.kron(E, np.outer(s, s))   # W[(x,a),(y,b)] = 1 + a b E(x,y)
    assert W.min() > -1e-12 and np.linalg.eigvalsh(W).min() > -1e-9
    assert 0.5 <= best < math.sqrt(7)
    print(f"3. N = {N}: unequal arcs reach |E - cos| = {best:.3f} sqrt(N eps) ({small:.3f} for eps < 1e-3), so the order sqrt(eps) is right")

# 4
free = json.load(open(os.path.join(HERE, "wwt_t2_results", "free.json")))
r = max(e / math.sqrt(14 * int(n) * max(g, 1e-15)) for n, v in free.items() for g, e in zip(v["gap"], v["heldout_pair_err"]))
assert r <= 1
print(f"4. trained chains (80): held-out-pair error is at most {r:.2f} of the bound sqrt(14 n eps)")
