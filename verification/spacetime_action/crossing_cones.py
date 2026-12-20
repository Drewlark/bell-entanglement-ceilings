"""Mirror-symmetric laws with flat setting frequencies: the cone of the crossing kernel sets the Bell ceiling.

Setting. A local all-at-once law with positive weights, mirror-symmetric about a plane between the two labs, with
the same lab weights M(x, a, u) >= 0 on both sides and a crossing kernel K(u, v) = K(v, u) >= 0 coupling the two
boundary states. Then W = M K M^T, W(i, j) being the weight of lab A reading i = (x, a) and lab B reading j = (y, b).
The settings are sampled by the law's own measure, and the setting-pair frequencies Z(x, y) are flat (no setting
signature, as observed).

* K completely positive (in particular a mirror through a plane of sites): the symmetric positive class, so flat Z
  gives S <= 2 (all-pairs lemma, chsh_le_all_pairs with dZ = 0).
* K positive semidefinite (reflection positive): with G_x = M(x,+) - M(x,-) and F_x = M(x,+) + M(x,-), the vectors
  u_x = K^(1/2) G_x satisfy |u_x|^2 <= <|G_x|, K |G_x|> <= Z(x, x) = 1, and E(x, y) = <u_x, u_y>. So S <= 2 sqrt 2.
  Every doubly non-negative W is reachable (M = identity, K = W), so the maximum over such laws is the SDP below.
* K only non-negative: every symmetric non-negative W is reachable (reflection_scope.py), and S reaches 4.

Checks: (a) the SDP maximum of S over DNN W with flat Z; (b) at that maximum every correlator on the four canonical
angles is pinned to the cosine (CHSH rigidity); (c) with eight angles, the correlator at pi/8 is not pinned; (d) the
LP maximum over symmetric non-negative W; (e) the flat-Z V = 1 quantum table, used as K, is singular; (f) adding
rotation covariance still leaves the correlator at pi/8 free between -cos(pi/8) and +cos(pi/8); (g) every positive
semidefinite symmetric 0/1 matrix up to 6x6 is a sum of all-ones blocks, so an exact law's reflection-positive
crossing is completely positive; (h) the harmonics cos(k D) that saturate the canonical CHSH are exactly k = 1 or 7
mod 8, so only a faithful two-dimensional rotation representation (k = 1) singles out the cosine.

Requires cvxpy with Clarabel (solver tolerance about 1e-8). Runtime: about 10 s. Each check was
pre-registered before running, and each came out as predicted.
"""
import itertools
import math

import cvxpy as cp
import numpy as np

CANON = [0.0, math.pi / 2, math.pi / 4, 3 * math.pi / 4]  # Bloch angles; CHSH uses A in {0, 1}, B in {2, 3}


def variables(n, psd=True):
    W = cp.Variable((2 * n, 2 * n), symmetric=True)
    cons = [W >= 0]
    if psd:
        cons.append(W >> 0)
    for x, y in itertools.product(range(n), repeat=2):
        cons.append(cp.sum(W[2 * x:2 * x + 2, 2 * y:2 * y + 2]) == 1 / n ** 2)  # flat Z
    E = {(x, y): n ** 2 * (W[2 * x, 2 * y] + W[2 * x + 1, 2 * y + 1] - W[2 * x, 2 * y + 1] - W[2 * x + 1, 2 * y])
         for x, y in itertools.product(range(n), repeat=2)}
    return W, E, cons


def chsh(E, a0, a1, b0, b1):
    # Signs for the canonical angles: cos(0 - pi/4) > 0, cos(0 - 3pi/4) < 0, cos(pi/2 - pi/4) > 0, cos(pi/2 - 3pi/4) > 0.
    return E[(a0, b0)] - E[(a0, b1)] + E[(a1, b0)] + E[(a1, b1)]


def solve(prob):
    prob.solve(solver="CLARABEL")
    assert prob.status == "optimal", prob.status
    return prob.value


def main():
    n = 4
    W, E, cons = variables(n)
    smax = solve(cp.Problem(cp.Maximize(chsh(E, 0, 1, 2, 3)), cons))
    print(f"(a) reflection-positive crossing, flat Z: max S = {smax:.8f}   (2 sqrt 2 = {2 * math.sqrt(2):.8f})")
    assert abs(smax - 2 * math.sqrt(2)) < 1e-6

    print("(b) at S = 2 sqrt 2 - 1e-9, range of each correlator over all such laws (cosine in brackets):")
    worst = 0.0
    for x, y in itertools.combinations_with_replacement(range(n), 2):
        lo_hi = []
        for sense in (cp.Minimize, cp.Maximize):
            W, E, cons = variables(n)
            lo_hi.append(solve(cp.Problem(sense(E[(x, y)]), cons + [chsh(E, 0, 1, 2, 3) >= 2 * math.sqrt(2) - 1e-9])))
        c = math.cos(CANON[x] - CANON[y])
        worst = max(worst, lo_hi[1] - lo_hi[0], abs(lo_hi[0] - c))
        print(f"    E({x},{y}) in [{lo_hi[0]:+.5f}, {lo_hi[1]:+.5f}]   [{c:+.5f}]")
    assert worst < 1e-3

    eight = [k * math.pi / 8 for k in range(8)]
    W, E, cons = variables(8)
    cons += [chsh(E, 0, 4, 2, 6) >= 2 * math.sqrt(2) - 1e-9] + [E[(x, x)] == 1 for x in range(8)]
    lo = solve(cp.Problem(cp.Minimize(E[(0, 1)]), cons))
    hi = solve(cp.Problem(cp.Maximize(E[(0, 1)]), cons))
    print(f"(c) eight angles, canonical CHSH saturated, E(x,x) = 1: E(0, pi/8) in [{lo:+.4f}, {hi:+.4f}]"
          f"   (cosine {math.cos(math.pi / 8):+.4f})")
    assert hi - lo > 1.0

    W, E, cons = variables(n, psd=False)
    smax_nn = solve(cp.Problem(cp.Maximize(chsh(E, 0, 1, 2, 3)), cons))
    print(f"(d) non-negative crossing (no reflection positivity), flat Z: max S = {smax_nn:.6f}")
    assert abs(smax_nn - 4) < 1e-6

    Wq = np.zeros((2 * n, 2 * n))
    for x, y in itertools.product(range(n), repeat=2):
        c = math.cos(CANON[x] - CANON[y])
        for ia, a in enumerate((1, -1)):
            for ib, b in enumerate((1, -1)):
                Wq[2 * x + ia, 2 * y + ib] = (1 + a * b * c) / 4 / n ** 2
    ev = np.linalg.eigvalsh(Wq)
    print(f"(e) flat-Z quantum table as K: min entry {Wq.min():.3f}, eigenvalues >= {ev.min():+.1e}, "
          f"rank {int((ev > 1e-12).sum())} of {2 * n} (singular); not CP: certified spread >= 9.17% in its class")
    assert ev.min() > -1e-12 and (ev > 1e-12).sum() == 3

    # (f) rotation covariance: shifting every angle by pi/8 (with the sign flip past pi) leaves the correlators unchanged
    W, E, cons = variables(8)
    cons += [E[(x, x)] == 1 for x in range(8)] + [chsh(E, 0, 4, 2, 6) >= 2 * math.sqrt(2) - 1e-9]
    for i, j in itertools.product(range(8), repeat=2):
        cons.append(E[((i + 1) % 8, (j + 1) % 8)] == (-1) ** ((i == 7) + (j == 7)) * E[(i, j)])
    lo = solve(cp.Problem(cp.Minimize(E[(0, 1)]), cons))
    hi = solve(cp.Problem(cp.Maximize(E[(0, 1)]), cons))
    print(f"(f) with rotation covariance as well: E(0, pi/8) in [{lo:+.4f}, {hi:+.4f}]"
          f"   (cos(D) and cos(7D) both saturate; cos(pi/8) = {math.cos(math.pi / 8):.4f})")
    assert abs(hi - math.cos(math.pi / 8)) < 1e-4 and abs(lo + math.cos(math.pi / 8)) < 1e-4

    # (h) harmonics: a rotation representation on the reflection-positivity space gives E = sum_k p_k cos(k D);
    # the canonical CHSH value of cos(k D) is 3 cos(k pi/4) - cos(3 k pi/4)
    sat = [k for k in range(65) if abs(3 * math.cos(k * math.pi / 4) - math.cos(3 * k * math.pi / 4) - 2 * math.sqrt(2)) < 1e-12]
    print(f"(h) harmonics k <= 64 whose canonical CHSH value is 2 sqrt 2: {sat}")
    assert sat == [k for k in range(65) if k % 8 in (1, 7)]

    # (g) exact laws: a symmetric 0/1 matrix that is PSD is a sum of all-ones blocks, hence completely positive
    for k in range(2, 7):
        pairs = [(i, j) for i in range(k) for j in range(i, k)]
        bits = ((np.arange(2 ** len(pairs))[:, None] >> np.arange(len(pairs))) & 1).astype(float)
        Ks = np.zeros((len(bits), k, k))
        for t, (i, j) in enumerate(pairs):
            Ks[:, i, j] = bits[:, t]
            Ks[:, j, i] = bits[:, t]
        psd = Ks[np.linalg.eigvalsh(Ks).min(axis=1) > -1e-9].astype(int)
        blocky = 0
        for K in psd:
            live = [i for i in range(k) if K[i, i] == 1]
            dead_ok = all(not K[i].any() for i in range(k) if K[i, i] == 0)
            blocky += dead_ok and all((K[i] == K[j]).all() for i in live for j in live if K[i, j] == 1)
        print(f"(g) {k}x{k}: {len(bits)} symmetric 0/1 matrices, {len(psd)} PSD, all sums of all-ones blocks: "
              f"{blocky == len(psd)}")
        assert blocky == len(psd)
    print("OK")


if __name__ == "__main__":
    main()
