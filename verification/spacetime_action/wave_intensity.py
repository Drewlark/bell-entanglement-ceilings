"""Classical wave intensities as the coupling across the source, and the readout bound for 1 + V cos D.

Bloch (rotor) angle theta = 2 s for a linear polariser at orientation s. Coupling k(theta_A - theta_B) ~ 1 + V cos D.

Task 1 (classical waves).
(a) One field through two polarisers in series: transmitted intensity (I0/2) cos^2(s - s') = (I0/4)(1 + cos D), V = 1.
    The same field weighed by Malus's law on both sides of a mirror (boundary state = polarisation angle chi):
    int cos^2(s - chi) cos^2(s' - chi) dchi/pi = (1/4)(1 + cos(D)/2), V = 1/2.
(b) Two separate records: C(theta, theta') = E[I_A(theta) I_B(theta')] for classical random fields with square-law
    detection behind linear polarisers. Rotation-averaged visibility V <= 1/2 for every field (proof in the note);
    checked here: thermal light (V = 1/3), partially correlated thermal light (V = g^2/(2 + g^2)), a linearly
    polarised field of random orientation and random intensity (1/2), a field uniform on the Poincare sphere (1/3),
    independent fields (0), and 20 000 random finite mixtures of field pairs (none above 1/2).
Task 2 (readout bound). With flat setting frequencies every readout of 1 + V cos D gives S <= max(2, 2 sqrt2 V):
(c) the reduction to a two-qubit state: t1 = (r^2 + V)/(1 + V r^2), t2 = V(1 - r^2)/(1 + V r^2) against direct
    computation; (d) a see-saw over the exact feasible set (second-order cone m +- n in L, cvxpy) and the LP see-saw of
    rotor_kernels.py on 64 angles never exceed the bound and reach it within the grid's resolution;
    (e) max over r of max(2, 2 sqrt(t1^2 + t2^2)) = max(2, 2 sqrt2 V); (f) the endpoint inequalities as exact
    polynomial identities (sympy).

Requires numpy, scipy, sympy, cvxpy (Clarabel). Runtime: about 1 min.
"""
import math
import sys

import cvxpy as cp
import numpy as np
import sympy as sp

sys.path.insert(0, __file__.rsplit("/", 1)[0] if "/" in __file__ else ".")
from rotor_kernels import best_chsh  # noqa: E402  (LP see-saw over lab weights on a grid)

FAIL = []
rng = np.random.default_rng(2026)


def report(name, ok, detail):
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}")
    if not ok:
        FAIL.append(name)


NG = 32
TH = 2 * np.pi * np.arange(NG) / NG  # Bloch angles; polariser orientation s = theta / 2


def intensity(E, theta):
    """|e_s . E|^2 for complex 2-vectors E (shape (..., 2)), polariser at s = theta/2."""
    s = theta / 2
    amp = np.cos(s)[None, :] * E[:, 0:1] + np.sin(s)[None, :] * E[:, 1:2]
    return np.abs(amp) ** 2


def visibility(C):
    """Rotation-average C(theta_i, theta_j) and return |first harmonic| / constant."""
    cbar = np.array([np.mean([C[i, (i + k) % NG] for i in range(NG)]) for k in range(NG)])
    f = np.fft.fft(cbar) / NG
    return 2 * abs(f[1]) / f[0].real


def mc_visibility(sampler, n=400_000, batches=8):
    vals = []
    for _ in range(batches):
        EA, EB = sampler(n // batches)
        IA, IB = intensity(EA, TH), intensity(EB, TH)
        vals.append(visibility(IA.T @ IB / len(EA)))
    return float(np.mean(vals)), float(np.std(vals) / math.sqrt(batches))


def cgauss(n):
    return (rng.normal(size=(n, 2)) + 1j * rng.normal(size=(n, 2))) / math.sqrt(2)


def check_series_and_mirror():
    s = np.linspace(0, np.pi, 181)
    # (a1) series: unpolarised I0 = 1 through s gives 1/2 along e_s; then Malus cos^2(s - s')
    series = 0.5 * np.cos(s[:, None] - s[None, :]) ** 2
    err1 = np.abs(series - 0.25 * (1 + np.cos(2 * (s[:, None] - s[None, :])))).max()
    # (a2) mirror with Malus on both sides, boundary state chi uniform on [0, pi)
    chi = np.pi * np.arange(4096) / 4096
    W = np.cos(s[:, None] - chi[None, :]) ** 2
    mirror = W @ W.T / len(chi)
    err2 = np.abs(mirror - 0.25 * (1 + 0.5 * np.cos(2 * (s[:, None] - s[None, :])))).max()
    report("(a) series polarisers V = 1; same field weighed by Malus on both sides V = 1/2", err1 < 1e-14 and err2 < 1e-14,
           f"errors {err1:.1e}, {err2:.1e}")


def check_classical_fields():
    out, ok = [], True

    def thermal(n):
        E = cgauss(n)
        return E, E

    def thermal_g(g):
        def f(n):
            E1, E2 = cgauss(n), cgauss(n)
            return E1, g * E1 + math.sqrt(1 - g * g) * E2
        return f

    def random_linear(n):
        chi = rng.uniform(0, np.pi, n)
        amp = rng.exponential(1.0, n) ** 0.5 * np.exp(1j * rng.uniform(0, 2 * np.pi, n))
        E = np.stack([np.cos(chi), np.sin(chi)], 1) * amp[:, None]
        return E, E

    def poincare_uniform(n):  # fully polarised, fixed intensity, polarisation uniform on the Poincare sphere
        E = cgauss(n)
        E /= np.linalg.norm(E, axis=1, keepdims=True)
        return E, E

    def independent(n):
        return cgauss(n), cgauss(n)

    cases = [("thermal", thermal, 1 / 3), ("thermal g=0.6", thermal_g(0.6), 0.36 / 2.36),
             ("random linear, random intensity", random_linear, 0.5), ("Poincare-uniform", poincare_uniform, 1 / 3),
             ("independent thermal", independent, 0.0)]
    for name, smp, pred in cases:
        v, se = mc_visibility(smp)
        good = abs(v - pred) <= 4 * se + 1e-3 * (pred == 0)
        ok &= good
        out.append(f"{name}: {v:.4f} +- {se:.4f} (pred {pred:.4f})")
    report("(b1) classical fields: visibilities", ok, "; ".join(out))

    # (b2) random finite mixtures of deterministic field pairs (E_A, E_B): exact rotation-averaged V
    worst = 0.0
    for _ in range(20_000):
        k = rng.integers(1, 6)
        w = rng.dirichlet(np.ones(k))
        EA, EB = cgauss(k), cgauss(k)
        if rng.random() < 0.5:
            EB = EA * rng.uniform(0.2, 2.0)
        C = (intensity(EA, TH) * w[:, None]).T @ intensity(EB, TH)
        worst = max(worst, visibility(C))
    report("(b2) 20 000 random classical mixtures: no rotation-averaged V above 1/2", worst <= 0.5 + 1e-12, f"largest V {worst:.6f}")


# Task 2
def B(V, x, y):
    return x[0] * y[0] + V * (x[1] * y[1] + x[2] * y[2])


def t12(V, r):
    return (r * r + V) / (1 + V * r * r), V * (1 - r * r) / (1 + V * r * r)


def sqrtm_psd(M):
    w, U = np.linalg.eigh(M)
    return U @ np.diag(np.sqrt(np.clip(w, 0, None))) @ U.T


def vec(X):  # 2x2 real symmetric -> (t, v_z, v_x)
    return np.array([(X[0, 0] + X[1, 1]) / 2, (X[0, 0] - X[1, 1]) / 2, X[0, 1]])


def mat(v):
    return np.array([[v[0] + v[1], v[2]], [v[2], v[0] - v[1]]])


def check_reduction():
    worst = 0.0
    for _ in range(2000):
        V, r, ang = rng.uniform(0, 1), rng.uniform(0, 0.99), rng.uniform(0, 2 * np.pi)
        m = np.array([1.0, r * math.cos(ang), r * math.sin(ang)])
        M = mat(m)
        Mh = sqrtm_psd(M)
        phi, psi = rng.uniform(0, 2 * np.pi, 2)
        # reflections in the frame where beta lies along z: rotate by ang (Bloch), i.e. R_phi with phi measured from beta
        R = lambda a: mat(np.array([0.0, math.cos(a + ang), math.sin(a + ang)]))
        nphi, npsi = vec(Mh @ R(phi) @ Mh), vec(Mh @ R(psi) @ Mh)
        Z = B(V, m, m)
        t1, t2 = t12(V, r)
        worst = max(worst, abs(B(V, nphi, npsi) / Z - (t1 * math.cos(phi) * math.cos(psi) + t2 * math.sin(phi) * math.sin(psi))))
        # and the order interval: m +- n in the Lorentz cone
        assert m[0] + nphi[0] >= np.linalg.norm(m[1:] + nphi[1:]) - 1e-12 and m[0] - nphi[0] >= np.linalg.norm(m[1:] - nphi[1:]) - 1e-12
    report("(c) N = M^1/2 R M^1/2 gives correlation matrix diag(t1, t2)", worst < 1e-12, f"max error {worst:.1e}")


SIGNS = {(0, 2): 1, (0, 3): -1, (1, 2): 1, (1, 3): 1}


def socp_seesaw(V, r, restarts=6, sweeps=40):
    """See-saw over the exact feasible set {n : m +- n in L} (all non-negative measures on the circle)."""
    m = np.array([1.0, r, 0.0])
    D = np.array([1.0, V, V])
    Z = B(V, m, m)
    n = cp.Variable(3)
    c = cp.Parameter(3)
    cons = [cp.SOC(m[0] + n[0], m[1:] + n[1:]), cp.SOC(m[0] - n[0], m[1:] - n[1:])]
    prob = cp.Problem(cp.Maximize(c @ n), cons)

    def lp(cv):
        c.value = cv
        prob.solve(solver=cp.CLARABEL)
        return np.array(n.value)

    best = -np.inf
    for _ in range(restarts):
        h = {y: lp(rng.normal(size=3)) for y in (2, 3)}
        for _ in range(sweeps):
            for x in (0, 1):
                h[x] = lp(sum(sg * D * h[y] for (xx, y), sg in SIGNS.items() if xx == x))
            for y in (2, 3):
                h[y] = lp(sum(sg * D * h[x] for (x, yy), sg in SIGNS.items() if yy == y))
        best = max(best, sum(sg * B(V, h[x], h[y]) for (x, y), sg in SIGNS.items()) / Z)
    return best


def check_seesaws():
    lines, ok_bound, worst_gap_socp, worst_gap_lp = [], True, 0.0, 0.0
    for V in (0.5, 0.65, 1 / math.sqrt(2), 0.8, 1.0):
        for r in (0.0, 0.3, 0.6, 0.9):
            t1, t2 = t12(V, r)
            bound_r = max(2.0, 2 * math.sqrt(t1 * t1 + t2 * t2))
            s_socp = socp_seesaw(V, r)
            s_lp = best_chsh(V, 64, np.array([1.0, r, 0.0]), 3, rng, sweeps=30)
            ok_bound &= s_socp <= bound_r + 1e-6 and s_lp <= bound_r + 1e-6
            worst_gap_socp = max(worst_gap_socp, bound_r - s_socp)
            worst_gap_lp = max(worst_gap_lp, bound_r - s_lp)
    report("(d) see-saws never exceed max(2, 2 sqrt(t1^2 + t2^2))", ok_bound, "SOCP (continuum) and LP (64 angles)")
    report("(d') and reach it", worst_gap_socp < 1e-6,
           f"largest shortfall: SOCP {worst_gap_socp:.1e}; LP on 64 angles {worst_gap_lp:.1e} (local optima and grid; never above)")


def check_max_over_r():
    worst = 0.0
    u = np.linspace(0, 1, 2001)
    for V in np.linspace(0, 1, 201):
        t1, t2 = t12(V, np.sqrt(u))
        val = max(2.0, (2 * np.sqrt(t1 * t1 + t2 * t2)).max())
        worst = max(worst, abs(val - max(2.0, 2 * math.sqrt(2) * V)))
    report("(e) max over r equals max(2, 2 sqrt2 V)", worst < 1e-9, f"max deviation {worst:.1e}")


def check_endpoints_exact():
    u, V = sp.symbols("u V", nonnegative=True)
    lhs = sp.expand((u + V) ** 2 + V**2 * (1 - u) ** 2)
    f1 = sp.expand(lhs - (1 + V * u) ** 2)  # case c = 1
    f2 = sp.expand(lhs - 2 * V**2 * (1 + V * u) ** 2)  # case c = 2 V^2
    ok = (sp.Poly(f1, u).coeff_monomial(u**2) == 1 and sp.simplify(f1.subs(u, 0) - (2 * V**2 - 1)) == 0 and f1.subs(u, 1) == 0
          and sp.factor(sp.Poly(f2, u).coeff_monomial(u**2)) == sp.factor((1 - V**2) * (1 + 2 * V**2))
          and sp.simplify(f2.subs(u, 0)) == 0 and sp.factor(f2.subs(u, 1)) == sp.factor((1 + V) ** 2 * (1 - 2 * V**2)))
    report("(f) endpoint identities (exact)", ok,
           "c=1: u^2-coeff 1, f(0) = 2V^2-1, f(1) = 0; c=2V^2: u^2-coeff (1-V^2)(1+2V^2), f(0) = 0, f(1) = (1+V)^2(1-2V^2)")


if __name__ == "__main__":
    check_series_and_mirror()
    check_classical_fields()
    check_reduction()
    check_max_over_r()
    check_endpoints_exact()
    check_seesaws()
    if FAIL:
        print("FAILED:", ", ".join(FAIL))
        sys.exit(1)
    print("All wave-intensity and readout-bound checks passed.")
