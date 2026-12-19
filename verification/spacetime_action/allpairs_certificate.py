"""Exact certificates for the least normaliser variation of the symmetric positive class (all pairs logged).

The SDPs of allpairs_sdp.py maximise t subject to t <= Z(x,y) <= 1, Z(x,y) P(a,b|x,y) = sum over blocks b of
G_b[x,y] (over the blocks whose assignments put outcome a at x and b at y), and each G_b PSD and non-negative.

Certificate. Multipliers y_e on the table constraints e = (x, y, a, b). For each block b let C_b be the symmetric matrix
with <C_b, G> = sum_e y_e (coefficient of G in constraint e). If -C_b = S_b + N_b with S_b PSD and N_b >= 0 entrywise,
then sum_e y_e Z_e P_e = sum_b <C_b, G_b> <= 0 for every feasible point. Writing r_{xy} = sum_{a,b} y_{xyab} P_{xyab}
(summed over both orders of an unordered pair), t <= Z and Z <= 1 give
    t * sum max(r, 0) <= sum max(r, 0) Z <= sum max(-r, 0) Z + sum r Z <= sum max(-r, 0),
so dZ >= 1 - sum max(-r, 0) / sum max(r, 0).
Here y is rounded to rationals, -C_b - N_b is shown positive definite exactly (LDL^T over the rationals), and r is
enclosed with rigorous rational bounds on cos(theta_x - theta_y). To leave room for rounding, the margin is put into
the certificate itself: y is lowered by epsilon on the constraints (x, x, a, a), which raises the diagonal entries of
-C_b that those constraints touch (every entry in the one-assignment SDP; in the two-assignment relaxation, the
settings where the block's two assignments agree). The bound is then computed from this modified y, so it is valid as
stated; a larger margin only weakens it. The direction certificate does the same with the sign reversed.

Direction. A second certificate bounds the equal-versus-unequal contrast
    D(Z) = mean_x Z(x, x) - mean_{x != y} Z(x, y),  normalised by sum over all 16 ordered pairs of Z = 16.
Feasible points have Z >= 0 (every table entry is positive). If C_b(y) = S_b + N_b with S_b PSD and N_b >= 0, and
d_u + w m_u - r_u >= 0 for every unordered pair u (d the coefficients of D, m_u the pair's multiplicity in the
normalisation), then D >= sum r Z - 16 w >= -16 w. So D_min >= -16 max_u (r_u - d_u)/m_u, with r enclosed rigorously.

Requires cvxpy with Clarabel (to find y) and the Python standard library (to check it). Runtime: about a minute.
"""
import itertools
import math
from fractions import Fraction as Fr

import cvxpy as cp
import numpy as np

PREC = 10 ** 30


def sqrt_bounds(q_lo, q_hi):
    """Rational bounds [lo, hi] on sqrt of a number known to lie in [q_lo, q_hi] (q_lo >= 0)."""
    lo = Fr(math.isqrt(int(q_lo * PREC * PREC)), PREC)
    hi = Fr(math.isqrt(int(math.ceil(q_hi * PREC * PREC))) + 1, PREC)
    assert lo * lo <= q_lo and hi * hi >= q_hi
    return lo, hi


def cos_bounds(k, n):
    """Rigorous rational bounds on cos(k pi / n) for n in {4, 8}; k any integer."""
    k = k % (2 * n)
    sign = 1
    if k > n:
        k = 2 * n - k
    if k > n // 2:
        k, sign = n - k, -1
    if k == 0:
        lo = hi = Fr(1)
    elif 2 * k == n:
        lo = hi = Fr(0)
    elif n == 4 and k == 1:
        lo, hi = sqrt_bounds(Fr(2), Fr(2)); lo, hi = lo / 2, hi / 2
    elif n == 8 and k == 2:
        lo, hi = sqrt_bounds(Fr(2), Fr(2)); lo, hi = lo / 2, hi / 2
    elif n == 8 and k in (1, 3):
        r2lo, r2hi = sqrt_bounds(Fr(2), Fr(2))
        if k == 1:
            lo, hi = sqrt_bounds(2 + r2lo, 2 + r2hi)
        else:
            lo, hi = sqrt_bounds(2 - r2hi, 2 - r2lo)
        lo, hi = lo / 2, hi / 2
    else:
        raise ValueError((k, n))
    return (lo, hi) if sign == 1 else (-hi, -lo)


def ldl_pd(Mx):
    """Exact test that a rational symmetric matrix is positive definite (all LDL^T pivots > 0)."""
    n = len(Mx)
    A = [row[:] for row in Mx]
    for i in range(n):
        if A[i][i] <= 0:
            return False
        for j in range(i + 1, n):
            f = A[j][i] / A[i][i]
            for k in range(i, n):
                A[j][k] -= f * A[i][k]
    return True


def build(thetas_k, n_div, V, mode, objective="maxmin", coef=None, eps=None):
    """Set up the primal SDP; thetas are k pi / n_div. mode: 'det' (one assignment per block) or 'pairs'."""
    n = len(thetas_k)
    thetas = [k * math.pi / n_div for k in thetas_k]
    lambdas = list(itertools.product((0, 1), repeat=n))
    if mode == "det":
        blocks = [(i, i) for i in range(len(lambdas))]
    else:
        blocks = [(i, j) for i in range(len(lambdas)) for j in range(i, len(lambdas))]
    G = [cp.Variable((n, n), symmetric=True) for _ in blocks]
    Z = cp.Variable((n, n), symmetric=True)
    t = cp.Variable()
    psd = [g >> 0 for g in G]
    nonneg = [g >= 0 for g in G]
    eqs, terms_of = [], []
    for x, y in itertools.product(range(n), repeat=2):
        if mode == "det" and y < x:
            continue
        c = V * math.cos(thetas[x] - thetas[y])
        for ia, ib in itertools.product((0, 1), repeat=2):
            a, b = 1 - 2 * ia, 1 - 2 * ib
            terms = []
            for bi, (i, j) in enumerate(blocks):
                lam, mu = lambdas[i], lambdas[j]
                if lam[x] == ia and mu[y] == ib:
                    terms.append((bi, x, y))
                if i != j and mu[x] == ia and lam[y] == ib:
                    terms.append((bi, x, y))
            lhs = cp.sum(cp.hstack([G[bi][xx, yy] for bi, xx, yy in terms])) if terms else 0
            eqs.append(lhs == Z[x, y] * (1 + a * b * c) / 4)
            terms_of.append(((x, y, ia, ib), terms))
    if objective == "maxmin":
        box = []
        for x in range(n):
            for y in range(x, n):
                box += [Z[x, y] <= 1, Z[x, y] >= t]
        prob = cp.Problem(cp.Maximize(t), psd + nonneg + eqs + box)
    else:
        if coef is None:  # contrast: mean equal minus mean unequal
            coef = {(x, y): (Fr(1, n) if x == y else -Fr(1, n * n - n)) for x in range(n) for y in range(n)}
        obj = sum(float(c) * Z[x, y] for (x, y), c in coef.items() if c != 0)
        rows_hi, rows_lo = [], []
        if eps is not None:  # setting marginals within eps of uniform: |sum_y Z[x, y] - n| <= n * n * eps
            rows_hi = [cp.sum(Z[x, :]) <= n + n * n * float(eps) for x in range(n)]
            rows_lo = [cp.sum(Z[x, :]) >= n - n * n * float(eps) for x in range(n)]
        prob = cp.Problem(cp.Minimize(obj), psd + nonneg + eqs + rows_hi + rows_lo + [cp.sum(Z) == n * n, t == 0])
    prob.solve(solver="CLARABEL")
    assert prob.status == "optimal", prob.status
    return dict(n=n, blocks=blocks, eqs=eqs, terms_of=terms_of, nonneg=nonneg, t=float(t.value), value=float(prob.value),
                coef=coef, eps=eps, rows_hi=locals().get("rows_hi", []), rows_lo=locals().get("rows_lo", []),
                thetas_k=thetas_k, n_div=n_div, V=V)


def certify(P, margin=Fr(1, 10 ** 9)):
    n, nb = P["n"], len(P["blocks"])
    yv = [float(np.asarray(e.dual_value).ravel()[0]) for e in P["eqs"]]
    Nv = [np.asarray(c.dual_value) for c in P["nonneg"]]

    def C_of(y):
        Cs = [[[Fr(0)] * n for _ in range(n)] for _ in range(nb)]
        for ye, (_, terms) in zip(y, P["terms_of"]):
            for bi, x, yy in terms:
                if x == yy:
                    Cs[bi][x][x] += ye
                else:
                    Cs[bi][x][yy] += ye / 2
                    Cs[bi][yy][x] += ye / 2
        return Cs

    # choose the sign of the solver's multipliers that makes -C = S + N with S, N >= 0
    for sgn in (1, -1):
        y = [Fr(sgn * v).limit_denominator(10 ** 12) for v in yv]
        # margin: lowering y on the diagonal outcome-agreeing constraints raises every -C_b's diagonal
        y = [ye - (margin if (k[0] == k[1] and k[2] == k[3]) else 0) for ye, (k, _) in zip(y, P["terms_of"])]
        Cs = C_of(y)
        ok = True
        for bi in range(nb):
            Nr = [[Fr(max(float(Nv[bi][i, j]), 0.0)).limit_denominator(10 ** 12) if i != j else Fr(0)
                   for j in range(n)] for i in range(n)]
            S = [[-Cs[bi][i][j] - Nr[i][j] for j in range(n)] for i in range(n)]
            if not ldl_pd(S):
                ok = False
                break
        if ok:
            break
    else:
        return None
    # rigorous enclosure of r_{xy} for each unordered pair
    rlo, rhi = {}, {}
    for ye, (k, _) in zip(y, P["terms_of"]):
        x, yy, ia, ib = k
        key = (min(x, yy), max(x, yy))
        clo, chi = cos_bounds(P["thetas_k"][x] - P["thetas_k"][yy], P["n_div"])
        Vf = P["V"]
        ab = (1 - 2 * ia) * (1 - 2 * ib)
        plo = (1 + ab * Vf * (clo if ab * Vf >= 0 else chi)) / 4
        phi = (1 + ab * Vf * (chi if ab * Vf >= 0 else clo)) / 4
        lo, hi = (ye * plo, ye * phi) if ye >= 0 else (ye * phi, ye * plo)
        rlo[key] = rlo.get(key, Fr(0)) + lo
        rhi[key] = rhi.get(key, Fr(0)) + hi
    num = sum(max(-v, Fr(0)) for v in rlo.values())
    den = sum(max(v, Fr(0)) for v in rlo.values())
    assert den > 0
    return 1 - num / den


def certify_contrast(P, margin=Fr(1, 10 ** 9)):
    """Certified lower bound on the least contrast D (see the docstring); None if no certificate is found."""
    n, nb = P["n"], len(P["blocks"])
    yv = [float(np.asarray(e.dual_value).ravel()[0]) for e in P["eqs"]]
    Nv = [np.asarray(c.dual_value) for c in P["nonneg"]]
    for sgn in (1, -1):
        y = [Fr(sgn * v).limit_denominator(10 ** 12) for v in yv]
        y = [ye + (margin if (k[0] == k[1] and k[2] == k[3]) else 0) for ye, (k, _) in zip(y, P["terms_of"])]
        Cs = [[[Fr(0)] * n for _ in range(n)] for _ in range(nb)]
        for ye, (_, terms) in zip(y, P["terms_of"]):
            for bi, x, yy in terms:
                if x == yy:
                    Cs[bi][x][x] += ye
                else:
                    Cs[bi][x][yy] += ye / 2
                    Cs[bi][yy][x] += ye / 2
        ok = True
        for bi in range(nb):
            Nr = [[Fr(max(float(Nv[bi][i, j]), 0.0)).limit_denominator(10 ** 12) if i != j else Fr(0)
                   for j in range(n)] for i in range(n)]
            S = [[Cs[bi][i][j] - Nr[i][j] for j in range(n)] for i in range(n)]
            if not ldl_pd(S):
                ok = False
                break
        if ok:
            break
    else:
        return None
    rhi = {}
    for ye, (k, _) in zip(y, P["terms_of"]):
        x, yy, ia, ib = k
        key = (min(x, yy), max(x, yy))
        clo, chi = cos_bounds(P["thetas_k"][x] - P["thetas_k"][yy], P["n_div"])
        ab = (1 - 2 * ia) * (1 - 2 * ib)
        Vf = P["V"]
        plo = (1 + ab * Vf * (clo if ab * Vf >= 0 else chi)) / 4
        phi = (1 + ab * Vf * (chi if ab * Vf >= 0 else clo)) / 4
        rhi[key] = rhi.get(key, Fr(0)) + (ye * phi if ye >= 0 else ye * plo)
    # row-sum multipliers (marginal constraints), if any: beta_x = alpha+_x - alpha-_x
    ap = [Fr(max(float(np.asarray(c.dual_value).ravel()[0]), 0.0)).limit_denominator(10 ** 12) for c in P["rows_hi"]]
    am = [Fr(max(float(np.asarray(c.dual_value).ravel()[0]), 0.0)).limit_denominator(10 ** 12) for c in P["rows_lo"]]
    beta = [ap[x] - am[x] for x in range(len(ap))]
    worst = None
    for (x, yy), r in rhi.items():
        if x == yy:
            d, m = P["coef"][(x, x)], 1
            rho = beta[x] if beta else 0
        else:
            d, m = P["coef"][(x, yy)] + P["coef"][(yy, x)], 2
            rho = (beta[x] + beta[yy]) if beta else 0
        v = (r - d - rho) / m
        worst = v if worst is None else max(worst, v)
    bound = -n * n * worst
    if beta:
        e = Fr(P["eps"])
        bound += -sum(ap) * (n + n * n * e) + sum(am) * (n - n * n * e)
    return bound


def main():
    canon, eight = [0, 2, 1, 3], list(range(8))  # Bloch angles k pi/4 and k pi/8
    cases = [("4 canonical angles, V = 1 (exact problem)", canon, 4, Fr(1), "det"),
             ("8 angles k pi/8, V = 1 (relaxation)", eight, 8, Fr(1), "det")]
    for V in (Fr(23, 25), Fr(17, 20), Fr(39, 50), Fr(1467, 2000)):
        cases.append((f"4 canonical angles, V = {float(V):.4f}, S = {2 * math.sqrt(2) * float(V):.4f} (relaxation)",
                      canon, 4, V, "pairs"))
    print(f"{'case':<66}{'solver dZ':>11}{'certified dZ >=':>17}")
    for label, th, nd, V, mode in cases:
        P = build(th, nd, float(V), mode)
        P["V"] = V
        bound = None
        for margin in (Fr(1, 10 ** 9), Fr(1, 10 ** 8), Fr(1, 10 ** 7), Fr(1, 10 ** 6), Fr(1, 10 ** 5), Fr(1, 10 ** 4)):
            bound = certify(P, margin)
            if bound is not None:
                break
        cert = "none" if bound is None else f"{float(bound):.6f}"
        print(f"{label:<66}{1 - P['t']:>11.6f}{cert:>17}")
        assert bound is not None and bound <= 1 - P["t"] + 1e-6
    print(f"\n{'direction: least (mean equal - mean unequal)/mean':<66}{'solver':>11}{'certified >=':>17}")
    for V in (Fr(1), Fr(23, 25), Fr(17, 20), Fr(39, 50)):
        P = build(canon, 4, float(V), "pairs", objective="contrast")
        P["V"] = V
        bound = None
        for margin in (Fr(1, 10 ** 9), Fr(1, 10 ** 8), Fr(1, 10 ** 7), Fr(1, 10 ** 6), Fr(1, 10 ** 5)):
            bound = certify_contrast(P, margin)
            if bound is not None:
                break
        cert = "none" if bound is None else f"{float(bound):+.6f}"
        print(f"{'4 canonical angles, V = ' + format(float(V), '.4f') + ', S = ' + format(2 * math.sqrt(2) * float(V), '.4f'):<66}"
              f"{P['value']:>+11.6f}{cert:>17}")
        assert bound is not None and bound <= P["value"] + 1e-6 and bound > 0
    print(f"\n{'independence test: E = f_eq - sum_i pA(i) pB(i), marginals within eps of 1/4':<66}{'S':>11}"
          f"{'eps':>8}{'certified E >=':>16}")
    for V in (Fr(1), Fr(23, 25), Fr(17, 20), Fr(39, 50)):
        for eps in (Fr(1, 1000), Fr(1, 100)):
            coef = {(x, y): (Fr(1) if x == y else Fr(0)) for x in range(4) for y in range(4)}  # A = trace Z
            P = build(canon, 4, float(V), "pairs", objective="linear", coef=coef, eps=eps)
            P["V"] = V
            bound = None
            for margin in (Fr(1, 10 ** 9), Fr(1, 10 ** 8), Fr(1, 10 ** 7), Fr(1, 10 ** 6), Fr(1, 10 ** 5)):
                bound = certify_contrast(P, margin)
                if bound is not None:
                    break
            assert bound is not None and bound <= P["value"] + 1e-6
            E = bound / 16 - Fr(1, 4) - 4 * eps * eps  # sum p^2 <= 1/4 + 4 eps^2
            print(f"{'4 canonical angles, V = ' + format(float(V), '.4f'):<66}{2 * math.sqrt(2) * float(V):>11.4f}"
                  f"{float(eps):>8.3f}{float(E):>+16.6f}")
            assert E > 0
    print("OK: every bound verified in exact rational arithmetic")


if __name__ == "__main__":
    main()
