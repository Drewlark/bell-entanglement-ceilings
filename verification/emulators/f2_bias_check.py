"""Exact check of F2.1(3) (notes/PROOF_feasibility.md): E_w |E[(-1)^h | Wz = w]| for bent h on K bits and r linear reads.

Checks, for K = 4..12 and every r <= K/2, over structured and 200 random W per (K, r): the bias never exceeds the
Parseval bound 2^{-(K-r)/2}, and reading r/2 complete pairs attains it. Runtime: about a second.
"""
import itertools, numpy as np
rng = np.random.default_rng(1)

def bent_signs(K):
    Z = np.array(list(itertools.product([0, 1], repeat=K)), dtype=np.int64)
    h = np.zeros(len(Z), dtype=np.int64)
    for i in range(K // 2):
        h ^= Z[:, 2 * i] & Z[:, 2 * i + 1]
    return Z, 1 - 2 * h

def avg_abs_bias(Z, s, W):
    if W.shape[0] == 0:
        return abs(s.mean())
    keys = (Z @ W.T) % 2
    code = keys @ (1 << np.arange(W.shape[0]))
    tot = 0.0
    for c in np.unique(code):
        m = code == c
        tot += m.mean() * abs(s[m].mean())
    return tot

rows = []
for K in (4, 6, 8, 10, 12):
    Z, s = bent_signs(K); k = K // 2
    for r in range(0, k + 1):
        res = {}
        if r % 2 == 0:
            W = np.zeros((r, K), dtype=np.int64)  # read complete pairs: pair j = columns (2j, 2j+1)
            for j in range(r // 2):
                W[2 * j, 2 * j] = 1; W[2 * j + 1, 2 * j + 1] = 1
            res["pairs"] = avg_abs_bias(Z, s, W)
        W = np.zeros((r, K), dtype=np.int64)
        for j in range(r):
            W[j, 2 * j] = 1
        res["one_per_pair"] = avg_abs_bias(Z, s, W)
        # reading one coordinate of each of r pairs is the coisotropic case for this symplectic form
        best_rand = 0.0
        for _ in range(200):
            W = rng.integers(0, 2, size=(r, K))
            best_rand = max(best_rand, avg_abs_bias(Z, s, W))
        res["random_max"] = best_rand
        found = max(res.values())
        parseval = 2.0 ** (-(K - r) / 2); neon = 2.0 ** (-(K / 2 - r))
        rows.append((K, r, found, parseval, neon, res))
        print(f"K={K:2d} r={r}  max found={found:.6f}  Parseval 2^-(K-r)/2={parseval:.6f}  F2.1(3) 2^-(K/2-r)={neon:.6f}  "
              + "  ".join(f"{a}={b:.6f}" for a, b in res.items()))
print("Parseval bound ever exceeded:", any(f > p + 1e-12 for _, _, f, p, _, _ in rows))
print("F2.1(3) bound ever exceeded:", any(f > n + 1e-12 for _, _, f, _, n, _ in rows))
print("complete pairs attain Parseval:", all(abs(res['pairs'] - p) < 1e-12 for K, r, f, p, n, res in rows if 'pairs' in res))
assert not any(f > p + 1e-12 for _, _, f, p, _, _ in rows)
print("OK")
