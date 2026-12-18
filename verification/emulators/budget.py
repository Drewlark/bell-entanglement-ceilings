"""Correlation budget of a local deterministic emulator of CHSH (notes/NOTE_emulators.md, class B; PROOF_feasibility.md F1.4).

Any local hidden-variable model of a CHSH trial coarse-grains to the 16 local deterministic strategies
lambda = (a0, a1, b0, b1) without raising I(XY; Lambda). Settings are uniform overall but may depend on lambda.
For a target table P(ab|xy) we minimise I(XY; Lambda) over the distribution of lambda and the conditional
p(xy|lambda) by alternating minimisation (Blahut–Arimoto type), and certify the result from below with a
Frank–Wolfe gap. For the symmetric table with CHSH value S (uniform marginals, |E_xy| = S/4) the minimum is compared
with the closed form I_min(S) = 2 - h(q) - q log2 3, q = (4 + S)/8.

Then a deterministic emulator is built from the optimal model: one Philox stream draws lambda, then the settings
given lambda; outcomes are read from lambda. With dependent settings it reproduces S; with settings drawn from an
independent stream it gives S = 2 (Bell's theorem).

Usage: python3 budget.py [--trials 1000000]"""
import argparse, itertools
import numpy as np

LAM = list(itertools.product((0, 1), repeat=4))                     # (a0, a1, b0, b1), bit 0 = outcome +1
XY = [(0, 0), (0, 1), (1, 0), (1, 1)]
G = {(x, y): np.array([2*l[x] + l[2+y] for l in LAM]) for x, y in XY}   # outcome pair index a*2 + b of each strategy
SIGN = [1, 1, 1, -1]


def h2(q):
    return float(-(q*np.log2(q) + (1-q)*np.log2(1-q))) if 0 < q < 1 else 0.0


def closed_form(S):
    q = (4 + S)/8
    return 2 - h2(q) - q*np.log2(3)


def symmetric_table(S):
    """p(a, b | x, y) with index 0 = outcome +1, uniform marginals and E_xy = sign_xy * S/4"""
    P = {}
    for i, xy in enumerate(XY):
        E = SIGN[i]*S/4
        P[xy] = np.array([[(1 + a*b*E)/4 for b in (1, -1)] for a in (1, -1)])
    return P


def min_budget(P, iters=20000):
    """min I(XY; Lambda) reproducing the table P, with uniform settings; returns the value and a lower bound (bits)"""
    r = np.full(16, 1/16)
    for _ in range(iters):
        cond = {}
        for xy in XY:
            g = G[xy]; rg = np.bincount(g, r, 4); cond[xy] = r*P[xy].ravel()[g]/rg[g]   # p(lambda | xy)
        r = sum(cond.values())/4
    I = sum(0.25*np.sum(c[c > 0]*np.log2(c[c > 0]/r[c > 0])) for c in cond.values())
    # Frank–Wolfe lower bound on min_r Phi(r), Phi(r) = sum_xy 1/4 KL(P_xy || r o G_xy^-1)   (nats)
    phi = 0.0; grad = np.zeros(16)
    for xy in XY:
        g = G[xy]; rg = np.bincount(g, r, 4); p = P[xy].ravel(); m = p > 0
        phi += 0.25*np.sum(p[m]*np.log(p[m]/rg[m])); grad -= 0.25*(p/np.maximum(rg, 1e-300))[g]
    lower = (phi + grad.min() - r @ grad)/np.log(2)
    return float(I), float(lower), r, cond


def emulate(r, cond, n, seed, independent=False):
    """Deterministic emulator: Philox(seed) gives lambda ~ r, then settings ~ p(xy | lambda); outcomes from lambda."""
    g = np.random.Generator(np.random.Philox(seed)); u = g.random(n); v = g.random(n)
    lam = np.minimum(np.searchsorted(np.cumsum(r), u*np.sum(r)), 15)
    if independent:
        k = np.minimum((v*4).astype(int), 3)
    else:
        pxy = np.nan_to_num(np.array([[cond[xy][l]*0.25/r[l] if r[l] > 0 else 0.25 for xy in XY] for l in range(16)]))
        k = np.minimum((np.cumsum(pxy, 1)[lam] < v[:, None]).sum(1), 3)
    x = np.array([xy[0] for xy in XY])[k]; y = np.array([xy[1] for xy in XY])[k]
    Lb = np.array(LAM); a = Lb[lam, x]; b = Lb[lam, 2+y]
    prod = (1 - 2*a)*(1 - 2*b)
    E = [prod[k == i].mean() for i in range(4)]
    S = E[0] + E[1] + E[2] - E[3]
    se = np.sqrt(sum(prod[k == i].var()/max((k == i).sum(), 1) for i in range(4)))
    return float(S), float(se), np.bincount(k, minlength=4)/n


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--trials', type=int, default=10**6); args = ap.parse_args()
    print(f"{'S':>8s} {'closed form':>12s} {'minimum':>12s} {'lower bound':>12s}   (bits per trial)")
    worst = 0.0
    for S in (2.07, 2.2, 2.4, 2.5, 2.6, 2.8, 2*np.sqrt(2), 3.0, 3.5):
        I, lb, _, _ = min_budget(symmetric_table(S))
        cf = closed_form(S); worst = max(worst, abs(I - cf), abs(I - lb))
        print(f"{S:8.4f} {cf:12.6f} {I:12.6f} {lb:12.6f}")
    print(f"largest gap between closed form, minimum and lower bound: {worst:.1e}")

    S0 = 2*np.sqrt(2); _, _, r, cond = min_budget(symmetric_table(S0))
    for label, indep, seed in (('settings depend on lambda', False, 2026), ('independent settings', True, 2027)):
        S, se, freq = emulate(r, cond, args.trials, seed, independent=indep)
        print(f"emulator, {label:26s}: S = {S:.4f} +- {se:.4f}; settings frequencies {np.round(freq, 4).tolist()}")


if __name__ == "__main__":
    main()
