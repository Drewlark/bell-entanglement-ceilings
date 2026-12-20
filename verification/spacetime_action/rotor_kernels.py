"""Rotor couplings across the source: which rotation-invariant starts are completely positive?

Setting (route 1 of notes/NOTE_reflection_positivity.md). The initial measure couples the two boundary rotor angles
through a rotation-invariant kernel k(theta_A - theta_B); the labs read setting and outcome off the angle. With flat
setting frequencies, a completely positive (CP) coupling gives S <= 2, and S > 2 needs a coupling that is positive
semidefinite but not CP.

Checks (each pre-registered before running):
(a) Von Mises exp(J cos D): its restriction to N equally spaced angles is invertible, and it is CP, by the Gaussian
    factorisation through a point z of the plane, checked here by quadrature. Heat and Poisson kernels factor
    through their midpoint (semigroup), with non-negative half-step kernels.
(b) Full circle, 1 + V cos D: the rotation average of (1 + cos(a - phi))(1 + cos(b - phi)) over three phases is
    exactly 1 + cos(a - b)/2 (sympy), the factorisation at V = 1/2.
(c) Eight angles, antipodal readout at Bloch angles 0, pi/2, pi/4, 3pi/4 (same weights on both sides): the setting
    frequencies are exactly flat, E = V cos(alpha - beta), and S = 2 sqrt2 V (exact, sympy).
(d) On N equally spaced angles the CP threshold of 1 + V cos D is t(N) = 1 / (2 cos^2(pi/N)). Lower bound: an explicit
    non-negative factorisation at V = t(N), checked in exact arithmetic in the cyclotomic field Q(zeta_2N) for
    N = 3..12. Upper bound (proof in the note): the factors lie in span{1, cos, sin}, and non-negativity on the grid
    caps the amplitude at sec(pi/N); checked here by linear programming on that polygon. Independent evidence: a
    search for a symmetric non-negative factorisation succeeds just below t(N) and fails just above (optimiser).
(e) The interaction -log(1 + V cos D) of the strictly positive couplings has every harmonic, coefficients
    2 (-1)^(n+1) rho^n / n with rho = (1 - sqrt(1 - V^2)) / V.
(f) Readouts beyond antipodal pairs: over all lab weights M >= 0 on 16 angles with flat Z imposed, a see-saw of exact
    LPs finds no CHSH value above max(2, 2 sqrt2 V). A see-saw gives a lower bound on the maximum: evidence only.

Requires numpy, scipy and sympy. Runtime: about 1 min.
"""
import math
import sys

import numpy as np
import sympy as sp
from scipy.optimize import linprog, minimize

FAIL = []


def report(name, ok, detail):
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}")
    if not ok:
        FAIL.append(name)


def grid(N):
    return 2 * np.pi * np.arange(N) / N


def rotor_kernel(N, V):
    th = grid(N)
    return 1.0 + V * np.cos(th[:, None] - th[None, :])


# (a) Von Mises, heat and Poisson kernels
def check_finite_temperature():
    # circulant eigenvalues: lambda_m = N sum_{n = m mod N} I_n(J) e^{...}, every term positive
    from scipy.special import ive
    worst, smallest = 0.0, np.inf
    for N in range(3, 17):
        for J in (0.1, 1.0, 10.0):
            th = grid(N)
            K = np.exp(J * (np.cos(th[:, None] - th[None, :]) - 1))  # scaled by e^-J
            n = np.arange(-60 * N, 60 * N + 1)
            lam = np.array([N * ive(n[(n - m) % N == 0], J).sum() for m in range(N)])
            num = np.sort(np.linalg.eigvalsh(K))
            worst = max(worst, np.abs(np.sort(lam) - num).max() / num.max())
            smallest = min(smallest, lam.min())
    report("(a1) von Mises restrictions: eigenvalues are aliased sums of I_n(J) > 0, so invertible", worst < 1e-12 and smallest > 0,
           f"formula vs numerical eigenvalues {worst:.1e}; smallest eigenvalue (e^-J units) {smallest:.1e} > 0")

    # exp(J cos(a-b)) = e^J exp(-J |x_a - x_b|^2 / 2) = e^J (2J/pi) int exp(-J|x_a - z|^2) exp(-J|x_b - z|^2) dz
    worst = 0.0
    for J in (0.1, 1.0, 10.0):
        N = 8
        th = grid(N)
        x = np.stack([np.cos(th), np.sin(th)], 1)
        L = 1.0 + 8.0 / math.sqrt(J)
        h = 0.3 / math.sqrt(J)
        g = np.arange(-L, L + h / 2, h)
        Z1, Z2 = np.meshgrid(g, g, indexing="ij")
        z = np.stack([Z1.ravel(), Z2.ravel()], 1)
        F = np.exp(-J * ((x[:, None, :] - z[None, :, :]) ** 2).sum(-1)) * math.sqrt(math.exp(J) * 2 * J / math.pi * h * h)
        K = np.exp(J * np.cos(th[:, None] - th[None, :]))
        worst = max(worst, np.abs(F @ F.T - K).max() / K.max())
    report("(a2) von Mises = sum of non-negative rank-ones (Gaussian midpoint)", worst < 1e-8, f"relative error {worst:.1e}")

    # heat kernel h_t and Poisson kernel P_r on the circle: k = int k_half(a - z) k_half(z - b) dz / 2pi
    M = 4096
    zz = 2 * np.pi * np.arange(M) / M
    n = np.arange(1, 200)

    def heat(t, d):
        d = np.asarray(d)
        return (1 + 2 * (np.exp(-n**2 * t)[None, :] * np.cos(np.outer(d.ravel(), n))).sum(1)).reshape(d.shape)

    def poisson(r, d):
        return (1 - r * r) / (1 - 2 * r * np.cos(d) + r * r)

    th = grid(8)
    worst, min_half = 0.0, np.inf
    for fam, par, half in ((heat, 0.3, 0.15), (heat, 2.0, 1.0), (poisson, 0.5, math.sqrt(0.5)), (poisson, 0.9, math.sqrt(0.9))):
        Fh = np.stack([fam(half, a - zz) for a in th])
        min_half = min(min_half, Fh.min())
        K = Fh @ Fh.T / M
        Kd = fam(par, th[:, None] - th[None, :])
        worst = max(worst, np.abs(K - Kd).max() / Kd.max())
    report("(a3) heat and Poisson kernels factor through their midpoint", worst < 1e-10 and min_half > 0,
           f"relative error {worst:.1e}, smallest half-step value {min_half:.1e} > 0")


# (b) Full circle: V = 1/2 factorisation
def check_full_circle():
    a, b = sp.symbols("a b", real=True)
    avg = sum((1 + sp.cos(a - 2 * sp.pi * j / 3)) * (1 + sp.cos(b - 2 * sp.pi * j / 3)) for j in range(3)) / 3
    diff = sp.simplify(sp.expand_trig(sp.expand(avg - (1 + sp.cos(a - b) / 2))))
    report("(b) rotation average of (1+cos(a-phi))(1+cos(b-phi)) = 1 + cos(a-b)/2", diff == 0, f"difference {diff}")


# (c) Eight angles: the quantum table with flat frequencies
def check_eight_angles():
    V = sp.symbols("V", positive=True)
    ang = [0, 2, 1, 3]  # Bloch angles in units of pi/4: settings 0, 1 (lab A side) and 2, 3 (lab B side)
    K = lambda m, n: 1 + V * sp.cos(sp.pi * (m - n) / 4)  # boundary states m = 0..7 at angle m pi/4
    Zs, ok_E = set(), True
    E = {}
    for x in range(4):
        for y in range(4):
            Zxy = sum(K(ang[x] + 4 * i, ang[y] + 4 * j) for i in (0, 1) for j in (0, 1))
            Gxy = sum((-1) ** (i + j) * K(ang[x] + 4 * i, ang[y] + 4 * j) for i in (0, 1) for j in (0, 1))
            Zs.add(sp.simplify(Zxy))
            E[x, y] = sp.simplify(Gxy / Zxy)
            ok_E &= sp.simplify(E[x, y] - V * sp.cos(sp.pi * (ang[x] - ang[y]) / 4)) == 0
    S = sp.simplify(E[0, 2] - E[0, 3] + E[1, 2] + E[1, 3])
    Kn = np.array([[1 + np.cos(np.pi * (m - n) / 4) for n in range(8)] for m in range(8)])
    rank = np.linalg.matrix_rank(Kn, tol=1e-9)
    report("(c) eight angles: flat Z, E = V cos, S = 2 sqrt2 V", Zs == {4} and ok_E and sp.simplify(S - 2 * sp.sqrt(2) * V) == 0 and rank == 3,
           f"Z values {Zs}, S = {S}, rank at V = 1: {rank} of 8")


# (d) The CP threshold on N angles
def cyclotomic_check(N):
    """Exact check in Q(zeta), zeta = exp(i pi / N): (1/N) sum_j k_j k_j^T = 1 + t(N) cos(2 pi (i - i')/N)."""
    z = sp.symbols("z")
    Phi = sp.Poly(sp.cyclotomic_poly(2 * N, z), z, domain="QQ")
    red = lambda p: sp.Poly(p, z, domain="QQ").rem(Phi)

    def cos_m(m):  # cos(m pi / N) as a polynomial in zeta
        m %= 2 * N
        return red(sp.Rational(1, 2) * (z**m + z ** ((2 * N - m) % (2 * N))))

    c1 = cos_m(1)
    sec = sp.Poly(sp.invert(c1.as_expr(), Phi.as_expr(), z), z, domain="QQ")  # 1 / cos(pi/N)
    assert red(sec * c1) == sp.Poly(1, z, domain="QQ")
    t = red(sp.Rational(1, 2) * sec * sec)
    phi0 = 0 if N % 2 else 1  # phase (units of pi/N) whose antipode falls midway between grid points
    nonneg = True
    k = {}
    for j in range(N):
        for i in range(N):
            m = (2 * i - phi0 - 2 * j) % (2 * N)
            m = m - 2 * N if m > N else m
            nonneg &= abs(m) <= N - 1  # then cos(m pi/N) >= -cos(pi/N), so k_j(i) >= 0
            k[i, j] = red(1 + sec * cos_m(m))
    exact = True
    for i in range(N):
        for ip in range(N):
            lhs = red(sum((k[i, j] * k[ip, j] for j in range(N)), sp.Poly(0, z, domain="QQ")) * sp.Rational(1, N))
            rhs = red(1 + t * cos_m(2 * (i - ip)))
            exact &= (lhs - rhs).is_zero
    return nonneg and exact


def polygon_radius(N):
    """Largest |(p, q)| with 1 + p cos(theta_i) + q sin(theta_i) >= 0 on the grid, by LP in 720 directions."""
    th = grid(N)
    A = -np.stack([np.cos(th), np.sin(th)], 1)
    best = 0.0
    for psi in np.linspace(0, 2 * np.pi, 720, endpoint=False):
        r = linprog(-np.array([np.cos(psi), np.sin(psi)]), A_ub=A, b_ub=np.ones(N), bounds=[(None, None)] * 2, method="highs")
        best = max(best, -r.fun)
    return best


def nonneg_factor_residual(C, r, restarts, rng):
    N = C.shape[0]
    f = lambda v: ((v.reshape(N, r) @ v.reshape(N, r).T - C) ** 2).sum()
    g = lambda v: (4 * (v.reshape(N, r) @ v.reshape(N, r).T - C) @ v.reshape(N, r)).ravel()
    best = np.inf
    for _ in range(restarts):
        v0 = rng.uniform(0, 1, N * r) * math.sqrt(C.mean() / r * 2)
        res = minimize(f, v0, jac=g, method="L-BFGS-B", bounds=[(0, None)] * (N * r), options={"maxiter": 200000, "maxfun": 400000, "ftol": 0, "gtol": 1e-14})
        best = min(best, math.sqrt(res.fun) / np.linalg.norm(C))
    return best


def check_threshold():
    ok = all(cyclotomic_check(N) for N in range(3, 13))
    report("(d1) exact non-negative factorisation at V = t(N) = 1/(2cos^2(pi/N)), N = 3..12", ok, "verified in Q(zeta_2N)")
    rad_err = max(abs(polygon_radius(N) - 1 / math.cos(math.pi / N)) for N in range(3, 13))
    report("(d2) largest admissible factor amplitude on the grid is sec(pi/N)", rad_err < 1e-6, f"max deviation {rad_err:.1e}")
    rng = np.random.default_rng(0)
    lines = []
    ok = True
    for N in (5, 8):
        t = 1 / (2 * math.cos(math.pi / N) ** 2)
        below = nonneg_factor_residual(rotor_kernel(N, t - 0.03), 4 * N, 4, rng)
        above = nonneg_factor_residual(rotor_kernel(N, t + 0.03), 4 * N, 4, rng)
        ok &= below < 1e-6 and above > 1e-4
        lines.append(f"N={N}: t={t:.4f}, residual {below:.1e} below / {above:.1e} above")
    report("(d3) factorisation search (optimiser) agrees with t(N)", ok, "; ".join(lines))
    print("      t(N): " + ", ".join(f"{N}: {1 / (2 * math.cos(math.pi / N) ** 2):.4f}" for N in (3, 4, 5, 6, 8, 12, 16, 32)))


# (e) The interaction of the strictly positive couplings
def check_interaction():
    worst = 0.0
    d = np.linspace(0, 2 * np.pi, 257)
    for V in (0.6, 0.75, 0.9):
        s = math.sqrt(1 - V * V)
        rho = (1 - s) / V
        n = np.arange(1, 400)
        series = math.log((1 + s) / 2) + (2 * (-1.0) ** (n + 1) * rho**n / n * np.cos(np.outer(d, n))).sum(1)
        worst = max(worst, np.abs(series - np.log(1 + V * np.cos(d))).max())
    report("(e) log(1 + V cos D) = log((1+s)/2) + sum 2(-1)^(n+1) rho^n cos(nD)/n", worst < 1e-10, f"max error {worst:.1e}")


# (f) Readouts beyond antipodal pairs
SIGNS = {(0, 2): 1, (0, 3): -1, (1, 2): 1, (1, 3): 1}  # CHSH for Bloch angles 0, pi/2 (A) and pi/4, 3pi/4 (B)


def best_chsh(V, N, m, restarts, rng, sweeps=60):
    """See-saw over lab weights M >= 0 on N angles, same weights on both sides.

    K = J + V (c c^T + s s^T) has rank 3, so Z(x, y) = <D mom(F_x), mom(F_y)> with D = diag(1, V, V) and
    mom = (sum, cos-moment, sin-moment). All Z equal forces mom(F_x) = m for every x: a linear constraint. Given one
    side, CHSH is then linear in the other side's weights, so each half-step is an exact LP. Returns the best value.
    """
    th = grid(N)
    B = np.stack([np.ones(N), np.cos(th), np.sin(th)])  # moment map
    D = np.array([1.0, V, V])
    Z = float(D @ (m * m))
    A_eq = np.hstack([B, B])  # mom(M+ + M-) = m
    obj_map = np.hstack([B, -B])  # mom(M+ - M-) = h

    def lp(c):
        r = linprog(-(c @ obj_map), A_eq=A_eq, b_eq=m, bounds=[(0, None)] * (2 * N), method="highs")
        return obj_map @ r.x

    def S(h):
        return sum(sg * float(h[x] @ (D * h[y])) for (x, y), sg in SIGNS.items()) / Z

    best = -np.inf
    for _ in range(restarts):
        h = {y: lp(rng.normal(size=3)) for y in (2, 3)}
        for _ in range(sweeps):
            for x in (0, 1):
                h[x] = lp(sum(sg * D * h[y] for (xx, y), sg in SIGNS.items() if xx == x))
            for y in (2, 3):
                h[y] = lp(sum(sg * D * h[x] for (x, yy), sg in SIGNS.items() if yy == y))
        best = max(best, S(h))
    return best


def check_readouts():
    rng = np.random.default_rng(1)
    lines, ok = [], True
    for V in (0.6, 0.75, 0.9, 1.0):
        b = -np.inf
        for r in np.linspace(0, 0.9, 10):  # common moment vector m = (1, r, 0), up to rotation and scale
            b = max(b, best_chsh(V, 16, np.array([1.0, r, 0.0]), 4, rng))
        pred = max(2.0, 2 * math.sqrt(2) * V)
        ok &= b <= pred + 1e-6
        lines.append(f"V={V}: best {b:.6f} vs {pred:.6f}")
    report("(f) no readout found above max(2, 2 sqrt2 V) (see-saw: lower bound on the max)", ok, "; ".join(lines))


if __name__ == "__main__":
    check_finite_temperature()
    check_full_circle()
    check_eight_angles()
    check_threshold()
    check_interaction()
    check_readouts()
    if FAIL:
        print("FAILED:", ", ".join(FAIL))
        sys.exit(1)
    print("All rotor-kernel checks passed.")
