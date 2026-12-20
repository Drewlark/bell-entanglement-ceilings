"""Certified all-pairs normaliser bound for CHSH in the symmetric positive class: numerical check.

Class. One weight M(x, a, s) >= 0 for both labs (settings x in X, outcomes a = +-1, latent s), f_x = sum_a M(x, a, .),
Z(u, v) = <f_u, f_v>, P(s | u, v) = f_u f_v / Z(u, v), E_u = (M(u, +) - M(u, -)) / f_u, so that
E(u, v) = <D_u, D_v> / Z(u, v) with D_u = M(u, +) - M(u, -).

Lemma (notes/NOTE_bell_experiments.md, Section 3). If Z(u, v) lies in [(1 - dZ) Zmax, Zmax] for all u, v in X, including
u = v, then for any x0, x1, y0, y1 in X, S = E00 + E01 + E10 - E11 <= 2 + 4 delta(dZ), with
delta(dZ) = (sqrt(2 dZ) + dZ) / (1 - dZ). At S = 2 sqrt 2 this certifies dZ >= 0.0173.

Checks (pre-registered: no random model exceeds the bound, and the frontier stays below it; both confirmed):
  (a) random models: the largest CHSH value over all setting choices never exceeds 2 + 4 delta(dZ);
  (b) optimiser frontier: the largest S found at each cap on dZ, compared with the certified bound, and the smallest dZ
      found that reaches 2 sqrt 2.
Runtime: about a minute on a laptop CPU.
"""
import itertools
import math

import numpy as np
import torch

torch.set_default_dtype(torch.float64)
TSIRELSON = 2 * math.sqrt(2)


def delta(dz):
    return (math.sqrt(2 * dz) + dz) / (1 - dz)


def certified_dz(S):
    """Smallest dZ allowed by S <= 2 + 4 delta(dZ)."""
    lo, hi = 0.0, 0.5
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if 2 + 4 * delta(mid) < S:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


CHOICES = list(itertools.product(range(4), repeat=4))


def stats_np(M):
    f = M.sum(axis=1)
    Z = f @ f.T
    D = M[:, 0] - M[:, 1]
    E = (D @ D.T) / Z
    dz = 1 - Z.min() / Z.max()
    S = max(E[a, c] + E[a, d] + E[b, c] - E[b, d] for a, b, c, d in CHOICES)
    return dz, S


def random_check(n=2000, seed=0):
    rng = np.random.default_rng(seed)
    worst = -np.inf
    for _ in range(n):
        q = int(rng.integers(4, 65))
        M = rng.exponential(size=(4, 2, q)) ** rng.uniform(0.5, 4)
        M *= rng.random((4, 2, q)) < rng.uniform(0.3, 1.0)  # sparsity
        M += 1e-12
        dz, S = stats_np(M)
        if dz >= 0.999:
            continue
        worst = max(worst, S - (2 + 4 * delta(dz)))
    return worst


def stats_t(M):
    f = M.sum(dim=1)
    Z = f @ f.T
    D = M[:, 0] - M[:, 1]
    E = (D @ D.T) / Z
    dz = 1 - Z.min() / Z.max()
    S = E[0, 2] + E[0, 3] + E[1, 2] - E[1, 3]  # Alice settings 0, 1; Bob settings 2, 3; all 16 pairs enter dz
    return dz, S


def frontier_points(q=48, restarts=4, steps=3000, seed=1,
                    lams=(0.0, 0.3, 1.0, 2.0, 4.0, 8.0, 15.0, 30.0, 60.0, 120.0)):
    """Points (dZ, S) from maximising S - lam * dZ, started from mixtures of deterministic local strategies
    (each latent state answers +-1 deterministically: S <= 2, flat Z)."""
    g = torch.Generator().manual_seed(seed)
    pts = []
    for lam in lams:
        for _ in range(restarts):
            signs = (torch.randint(0, 2, (4, q), generator=g) * 2 - 1).double()
            base = torch.stack([3.0 * signs, -3.0 * signs], dim=1)  # strong preference for one outcome
            u = (base + 0.3 * torch.randn(4, 2, q, generator=g)).requires_grad_(True)
            opt = torch.optim.Adam([u], lr=0.05)
            for _t in range(steps):
                M = torch.exp(u)
                dz, S = stats_t(M)
                loss = -S + lam * dz
                opt.zero_grad()
                loss.backward()
                opt.step()
            with torch.no_grad():
                dz, S = stats_t(torch.exp(u))
            pts.append((float(dz), float(S)))
    return pts


def main():
    print(f"Certified: S = 2 sqrt 2 needs dZ_all >= {certified_dz(TSIRELSON):.5f}")
    for S in (2.0747, 2.2, 2.4, 2.6):
        print(f"           S = {S}: dZ_all >= {certified_dz(S):.3e}")

    w = random_check()
    print(f"\n(a) random models: max over 2000 of [S_max - (2 + 4 delta(dZ))] = {w:.3e}  "
          f"({'no violation' if w <= 1e-12 else 'VIOLATION'})")
    assert w <= 1e-12

    print("\n(b) optimiser frontier (largest S found with dZ_all <= cap) against the certified bound:")
    pts = frontier_points()
    worst = max(S - (2 + 4 * delta(dz)) for dz, S in pts if dz < 0.999)
    print(f"    {len(pts)} optimiser points; max [S - (2 + 4 delta(dZ))] = {worst:.3e}")
    assert worst <= 1e-9, "optimiser beat the certified bound"
    print(f"{'cap':>8}{'S found':>10}{'2 + 4 delta(cap)':>18}")
    for cap in (0.005, 0.01, 0.0173, 0.025, 0.035, 0.05, 0.07, 0.1, 0.15, 0.25):
        best = max([S for dz, S in pts if dz <= cap], default=float("nan"))
        print(f"{cap:>8.4f}{best:>10.4f}{2 + 4 * delta(cap):>18.4f}")
    reach = min([dz for dz, S in pts if S >= TSIRELSON - 1e-4], default=None)
    print(f"\nSmallest dZ_all found reaching 2 sqrt 2: "
          f"{'none found' if reach is None else round(reach, 4)} (certified lower bound {certified_dz(TSIRELSON):.4f})")
    print("OK")


if __name__ == "__main__":
    main()
