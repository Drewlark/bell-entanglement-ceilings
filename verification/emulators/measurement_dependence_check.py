"""Tightness of the measurement-dependence CHSH bounds (lean/BellCeilings/MeasurementDependence.lean).

For random joint laws P(w, x, y), the best local deterministic strategy at each hidden value w attains
  S = 4 - 8 sum_w min_{x,y} P(w, x, y)                                   (chsh_le_min_pair)
and, for the structured laws,
  y uniform, independent of (w, x):  S = 2 + 2 sum_w |P(w, x=0) - P(w, x=1)|          (chsh_le_one_sided)
  P = p(w) u_w(x) v_w(y):            S = 2 + 2 sum_w p(w)(|bu| + |bv| - |bu||bv|)     (chsh_le_product)
S is computed for uniform-settings CHSH as 4 sum P(w,z) sign(z) a_x b_y. Runtime: about a second.
"""
import itertools
import numpy as np

rng = np.random.default_rng(0)
PAIRS = [(0, 0), (0, 1), (1, 0), (1, 1)]
SIGN = {z: (-1 if z == (1, 1) else 1) for z in PAIRS}
STRATS = list(itertools.product([1, -1], repeat=4))  # (a0, a1, b0, b1)


def best_S(P):  # P: array (W, 4) over PAIRS
    tot = 0.0
    for row in P:
        tot += max(sum(row[k] * SIGN[z] * s[z[0]] * s[2 + z[1]] for k, z in enumerate(PAIRS)) for s in STRATS)
    return 4 * tot


worst = [0.0, 0.0, 0.0]
for trial in range(300):
    W = rng.integers(1, 6)
    P = rng.random((W, 4)); P /= P.sum()
    worst[0] = max(worst[0], abs(best_S(P) - (4 - 8 * P.min(axis=1).sum())))
    # one-sided: y uniform and independent of (w, x)
    U = rng.random((W, 2)); U /= U.sum()
    P1 = np.stack([U[:, 0] / 2, U[:, 0] / 2, U[:, 1] / 2, U[:, 1] / 2], axis=1)
    worst[1] = max(worst[1], abs(best_S(P1) - (2 + 2 * np.abs(U[:, 0] - U[:, 1]).sum())))
    # product: p(w) u_w(x) v_w(y)
    p = rng.random(W); p /= p.sum()
    u = rng.random(W); v = rng.random(W)
    P2 = np.stack([p * u * v, p * u * (1 - v), p * (1 - u) * v, p * (1 - u) * (1 - v)], axis=1)
    bu, bv = np.abs(2 * u - 1), np.abs(2 * v - 1)
    worst[2] = max(worst[2], abs(best_S(P2) - (2 + 2 * (p * (bu + bv - bu * bv)).sum())))
print("max deviation from the bound (rarest pair, one-sided, product):", ["%.1e" % d for d in worst])
assert max(worst) < 1e-12
print("OK: all three bounds are attained")
