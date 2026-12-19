"""Maximum CHSH value when each side sees a noisy copy of the other side's setting.

Local deterministic strategies a(x, yhat), b(y, xhat); P(yhat = y) = (1 + eA)/2 and P(xhat = x) = (1 + eB)/2,
independent noise; settings uniform and independent. Shared randomness mixes deterministic strategies, so the
maximum over them is the maximum over all local models of this class.

Checks, over a 21 x 21 grid of (eA, eB) in [0, 1]^2:
  max S = 2 + 2 max(eA, eB)               (the better-predicted side sets the bound; proved in Lean,
                                           two_sided_noisy_access_le)
  max S <= 2 + 2 eA + 2 eB + 2 eA eB      (the looser two-sided form)
and, for erasure channels with the same average bias (the receiver knows when the copy is lost), over an 11 x 11 grid:
  max S = max(2 + 2eA, 2 + 2eB, 2 + 2eA + 2eB - 4 eA eB).
Used for PROOF_feasibility.md, Theorem F2.2(3). Runtime: a few seconds.
"""
import itertools
import numpy as np

STRATS = list(itertools.product([1, -1], repeat=4))  # value at (own setting, seen bit): 00, 01, 10, 11


def max_chsh(eA, eB):
    best = -9.0
    for a in STRATS:
        for b in STRATS:
            tot = 0.0
            for x in (0, 1):
                for y in (0, 1):
                    sgn = -1 if (x == 1 and y == 1) else 1
                    E = 0.0
                    for yh in (0, 1):
                        pA = (1 + eA) / 2 if yh == y else (1 - eA) / 2
                        for xh in (0, 1):
                            pB = (1 + eB) / 2 if xh == x else (1 - eB) / 2
                            E += pA * pB * a[2 * x + yh] * b[2 * y + xh]
                    tot += sgn * E
            best = max(best, tot)
    return best


if __name__ == "__main__":
    grid = np.linspace(0, 1, 21)
    dev_max = 0.0
    over_loose = 0.0
    for eA in grid:
        for eB in grid:
            s = max_chsh(eA, eB)
            dev_max = max(dev_max, abs(s - (2 + 2 * max(eA, eB))))
            over_loose = max(over_loose, s - (2 + 2 * eA + 2 * eB + 2 * eA * eB))
    print(f"max |S_max - (2 + 2 max(eA, eB))| = {dev_max:.2e}")
    print(f"max (S_max - loose bound)          = {over_loose:.2e}")
    assert dev_max < 1e-12 and over_loose < 1e-12
    S6 = list(itertools.product([1, -1], repeat=6))  # erasure: seen bit in {0, 1, blank}
    def max_erasure(eA, eB):
        best = -9.0
        for a in S6:
            for b in S6:
                t = 0.0
                for x in (0, 1):
                    for y in (0, 1):
                        sg = -1 if x == y == 1 else 1
                        E = 0.0
                        for yh, pA in ((y, eA), (2, 1 - eA)):
                            for xh, pB in ((x, eB), (2, 1 - eB)):
                                E += pA * pB * a[3 * x + yh] * b[3 * y + xh]
                        t += sg * E
                best = max(best, t)
        return best
    dev_er = 0.0
    for eA in np.linspace(0, 1, 11):
        for eB in np.linspace(0, 1, 11):
            f = max(2 + 2 * eA, 2 + 2 * eB, 2 + 2 * eA + 2 * eB - 4 * eA * eB)
            dev_er = max(dev_er, abs(max_erasure(eA, eB) - f))
    print(f"erasure: max |S_max - formula| = {dev_er:.2e}")
    assert dev_er < 1e-12
    print("OK")
