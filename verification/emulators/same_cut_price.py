"""Prices on the same cut (lab A | lab B): quantum versus local models (notes/NOTE_bell_trial_prices.md, Section 3).

A local model with a = f_A(X, W_A), b = f_B(Y, W_B) pays I(X W_A : Y W_B) >= I(X a : Y b) across the lab cut (data
processing). With independent uniform settings and no signalling, I(X a : Y b) = I(a:b|X,Y), attained by W_A = a,
W_B = b. So the least lab-cut cost of a table is the outcome correlation visible in it.

1. min over no-signalling tables with CHSH >= S of I(a:b|X,Y)  (the classical price on the lab cut);
2. min over all tables, signalling allowed, of I(X a : Y b)    (a lower bound only: signalling is not a model of the data);
3. the isotropic table, and the quantum Werner state that produces it;
4. multipartite: the conditional total correlation of GHZ statistics at the MABK quantum maximum.

Usage: python3 same_cut_price.py   (about 3 min, mostly the no-signalling minimisation)"""
import itertools
import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(5)
PM = (1, -1)
SIGN = {(0, 0): 1, (0, 1): 1, (1, 0): 1, (1, 1): -1}


def H(p):
    p = np.asarray(p, float).ravel(); p = p[p > 1e-15]; return float(-(p*np.log2(p)).sum())


def h2(x):
    return H([x, 1 - x])


def ns_tables(v):
    """v = (mA0, mA1, mB0, mB1, E00, E01, E10, E11) -> p(a,b|x,y) arrays, a,b in {+1,-1}"""
    mA, mB, E = v[0:2], v[2:4], v[4:8].reshape(2, 2)
    return {(x, y): np.array([[(1 + a*mA[x] + b*mB[y] + a*b*E[x, y])/4 for b in PM] for a in PM])
            for x in (0, 1) for y in (0, 1)}


def I_ab(t):
    return H(t.sum(1)) + H(t.sum(0)) - H(t)


def ns_min(S0, starts=60):
    cons = [dict(type='ineq', fun=lambda v: sum(SIGN[k]*v[4 + 2*k[0] + k[1]] for k in SIGN) - S0)]
    for x, y in itertools.product((0, 1), repeat=2):
        for a, b in itertools.product(PM, repeat=2):
            cons.append(dict(type='ineq', fun=lambda v, x=x, y=y, a=a, b=b:
                             1 + a*v[x] + b*v[2 + y] + a*b*v[4 + 2*x + y]))
    f = lambda v: np.mean([I_ab(t) for t in ns_tables(v).values()])
    best = 9
    for s in range(starts):
        v0 = np.r_[rng.uniform(-0.9, 0.9, 4), [S0/4]*3 + [-S0/4]] + 0.05*rng.normal(size=8)
        r = minimize(f, v0, method='SLSQP', constraints=cons, options=dict(maxiter=500, ftol=1e-12))
        if r.success or r.status == 9:
            v = r.x
            if all(c['fun'](v) >= -1e-7 for c in cons): best = min(best, f(v))
    return best


def free_min(S0, starts=40):
    """all tables p(ab|xy), signalling allowed: minimise I(X a : Y b) with X, Y uniform and independent"""
    def tables(u):
        T = np.exp(u.reshape(4, 4)); T /= T.sum(1, keepdims=True); return T      # rows: xy; cols: ab
    def S_of(T):
        o = np.array([1, -1, -1, 1])                                            # ab for (++, +-, -+, --)
        return sum(SIGN[k]*(T[2*k[0] + k[1]] @ o) for k in SIGN)
    def I(T):
        J = np.zeros((2, 2, 2, 2))                                              # x, a, y, b
        for (x, y) in SIGN:
            for ia in (0, 1):
                for ib in (0, 1):
                    J[x, ia, y, ib] = T[2*x + y, 2*ia + ib]/4
        return H(J.sum((2, 3))) + H(J.sum((0, 1))) - H(J)
    cons = [dict(type='ineq', fun=lambda u: S_of(tables(u)) - S0)]
    best = 9
    for _ in range(starts):
        r = minimize(lambda u: I(tables(u)), rng.normal(size=16)*2, method='SLSQP', constraints=cons,
                     options=dict(maxiter=600, ftol=1e-13))
        T = tables(r.x)
        if S_of(T) >= S0 - 1e-6: best = min(best, I(T))
    return best


def werner_I(S):
    v = S/(2*np.sqrt(2)); w = [(1 + 3*v)/4] + [(1 - v)/4]*3
    return 2 - H(w)


def ghz_same_cut(n, starts=40):
    """GHZ state with equatorial measurements cos(phi) X + sin(phi) Y: the correlator at setting tuple x is
    E_x = cos(sum_j phi_j(x_j)), all marginals of fewer than n parties are uniform, and the outcome table is
    (1 + prod(a) E_x)/2^n, so its total correlation is 1 - h((1 + |E_x|)/2). The angles are optimised for the MABK
    functional; returns the reached value and the mean total correlation over the functional's support."""
    w = ((1 - 1j)/2)**(n - 1)
    co = {x: 2*(w*(1j)**sum(x)).real for x in itertools.product((0, 1), repeat=n)}
    supp = [x for x in co if abs(co[x]) > 1e-12]
    val = lambda ph: sum(co[x]*np.cos(sum(ph[2*j + x[j]] for j in range(n))) for x in supp)
    best = max((minimize(lambda ph: -val(ph), rng.uniform(0, 2*np.pi, 2*n)) for _ in range(starts)), key=lambda r: -r.fun)
    ph = best.x
    tc = np.mean([1 - h2((1 + abs(np.cos(sum(ph[2*j + x[j]] for j in range(n)))))/2) for x in supp])
    return float(val(ph)), float(tc), len(supp)


def main():
    print("1-3. lab-cut prices (bits per trial)")
    print(f"  {'S':>6s} {'NS min I(a:b|XY)':>17s} {'signalling min':>15s} {'(1/2)(1-h(S/4))':>16s} {'isotropic':>10s} "
          f"{'Werner I(A:B)':>14s} {'quantum pure':>13s} {'ratio pure/NS':>14s}")
    for S in (2.05, 2.1, 2.2, 2.4, 2.6, 2.8, 2*np.sqrt(2)):
        ns = ns_min(S); fr = free_min(S); cf = 0.5*(1 - h2(S/4)); iso = 1 - h2((1 + S/4)/2)
        pm = (1 - np.sqrt(max(0, 2 - S*S/4)))/2; q = 2*h2(pm)
        print(f"  {S:6.4f} {ns:17.4f} {fr:15.6f} {cf:16.6f} {iso:10.4f} {werner_I(S):14.4f} {q:13.4f} {q/ns:14.2f}")
    print("4. multipartite at the quantum maximum: same-cut classical cost of GHZ statistics vs quantum n bits")
    for n in (2, 3, 4, 5):
        B, tc, nx = ghz_same_cut(n)
        print(f"  n = {n}: MABK value {B:.4f} (maximum {2**((n + 1)/2):.4f}); outcome total correlation {tc:.4f} bits "
              f"over {nx} setting tuples; quantum GHZ {n} bits; ratio {n/tc:.2f}")


if __name__ == "__main__":
    main()
