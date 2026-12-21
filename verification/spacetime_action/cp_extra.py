"""Two extra exact certificates for small DNN matrices (used where rule_ensemble's certificates leave a gap).

positive_split_cp(K): exact CP certificate for an entrywise positive PSD matrix that is close to rank one.
  With rational x > 0 and v = K x, K = v v^T / (x^T K x) + E, E PSD and rational (E x = 0). Write E = sum_i d_i l_i l_i^T
  (exact LDL^T). For rational t_i > 0 with v +- t_i l_i >= 0, (v + t l)(v + t l)^T + (v - t l)(v - t l)^T = 2 v v^T + 2 t^2 l l^T,
  so K = (c - sum_i d_i / t_i^2) v v^T + sum_i d_i / (2 t_i^2) [(v + t_i l_i)(...)^T + (v - t_i l_i)(...)^T], c = 1/(x^T K x):
  completely positive when sum_i d_i / t_i^2 <= c. All arithmetic is exact (Fractions); the result is re-checked entrywise.
horn_witness(K): for 5 x 5 K, an exact copositive witness D P H P^T D (H the Horn matrix, copositive by Hall and Newman,
  J. Res. Nat. Bur. Standards 67B, 1963; with the T-matrices these orbits are the extreme rays of the 5 x 5 copositive
  cone, Hildebrand, Linear Algebra Appl. 437, 1538 (2012)) with <D P H P^T D, K> < 0, D a positive rational diagonal.
"""
import itertools
from fractions import Fraction as Fr

import numpy as np
from scipy.optimize import minimize

HORN = [[1, -1, 1, 1, -1], [-1, 1, -1, 1, 1], [1, -1, 1, -1, 1], [1, 1, -1, 1, -1], [-1, 1, 1, -1, 1]]


def ldl_psd(E):
    """Exact E = sum_i d_i l_i l_i^T for PSD rational E (symmetric pivoting); None if not PSD."""
    n = len(E)
    A = [[Fr(x) for x in row] for row in E]
    terms = []
    idx = list(range(n))
    while idx:
        p = max(idx, key=lambda i: A[i][i])
        if A[p][p] < 0:
            return None
        if A[p][p] == 0:
            if any(A[i][j] != 0 for i in idx for j in idx):
                return None
            break
        piv = A[p][p]
        l = [A[i][p] / piv if i in idx else Fr(0) for i in range(n)]
        terms.append((piv, l))
        for i in idx:
            for j in idx:
                A[i][j] -= piv * l[i] * l[j]
        idx = [i for i in idx if i != p]
    return terms


def positive_split_cp(K, tries=40, rng=None):
    rng = rng or np.random.default_rng(0)
    n = len(K)
    Kf = [[Fr(x) for x in row] for row in K]
    if any(x <= 0 for row in Kf for x in row):
        return None
    cands = [[Fr(1)] * n] + [[Fr(int(v)) for v in rng.integers(1, 20, size=n)] for _ in range(tries)]
    for x in cands:
        v = [sum(Kf[i][j] * x[j] for j in range(n)) for i in range(n)]
        q = sum(x[i] * v[i] for i in range(n))
        c = 1 / q
        E = [[Kf[i][j] - c * v[i] * v[j] for j in range(n)] for i in range(n)]
        terms = ldl_psd(E)
        if terms is None:
            continue
        need, ts = Fr(0), []
        for d, l in terms:
            bound = min((v[j] / abs(l[j]) for j in range(n) if l[j] != 0), default=None)
            if bound is None:
                ts.append(None)
                continue
            t = Fr(int(bound * 10**6) - 1, 10**6) if bound > Fr(2, 10**6) else bound / 2
            t = min(t, bound * Fr(999, 1000))
            ts.append(t)
            need += d / (t * t)
        if need > c:
            continue
        # rebuild exactly and check
        R = [[(c - need) * v[i] * v[j] for j in range(n)] for i in range(n)]
        for (d, l), t in zip(terms, ts):
            if t is None:
                continue
            a = d / (2 * t * t)
            p = [v[i] + t * l[i] for i in range(n)]
            m = [v[i] - t * l[i] for i in range(n)]
            if min(p) < 0 or min(m) < 0:
                break
            for i in range(n):
                for j in range(n):
                    R[i][j] += a * (p[i] * p[j] + m[i] * m[j])
        else:
            if R == Kf:
                return "positive split (exact)"
    return None


def horn_witness(K, restarts=20, rng=None):
    rng = rng or np.random.default_rng(0)
    if len(K) != 5:
        return None
    Kf = np.array(K, dtype=float)
    Kf = Kf / Kf.max()
    H = np.array(HORN, dtype=float)
    for perm in itertools.permutations(range(5)):
        if perm[0] != 0:
            continue
        Kp = Kf[np.ix_(perm, perm)]
        A = H * Kp
        if np.linalg.eigvalsh(A).min() >= -1e-12:
            continue
        best = None
        for _ in range(restarts):
            def f(y):
                e = np.exp(np.clip(y - y.max(), -50, 0))
                e = e / e.sum()
                return e @ A @ e
            r = minimize(f, rng.normal(size=5), method="Nelder-Mead", options={"maxiter": 4000, "xatol": 1e-10, "fatol": 1e-14})
            if r.fun < -1e-9 and (best is None or r.fun < best.fun):
                best = r
        if best is None:
            continue
        e = np.exp(np.clip(best.x - best.x.max(), -50, 0))
        d = [Fr(float(x)).limit_denominator(10**9) for x in e / e.sum()]
        val = sum(HORN[i][j] * d[i] * d[j] * K[perm[i]][perm[j]] for i in range(5) for j in range(5))
        if val < 0:
            return {"perm": list(perm), "d": [str(x) for x in d], "value": str(val)}
    return None


def _solve_affine_exact(Arows, b, y0):
    """Exact projection-free correction: find y = y0 + N z solving A y = b exactly (Fractions), least change via pivots."""
    m, nv = len(Arows), len(Arows[0])
    r = [b[i] - sum(Arows[i][j] * y0[j] for j in range(nv)) for i in range(m)]
    # solve A d = r for d with a basic solution (Gauss-Jordan), d added to y0
    A = [list(Arows[i]) + [r[i]] for i in range(m)]
    piv, rr = [], 0
    for c in range(nv):
        p = next((i for i in range(rr, m) if A[i][c] != 0), None)
        if p is None:
            continue
        A[rr], A[p] = A[p], A[rr]
        inv = 1 / A[rr][c]
        A[rr] = [x * inv for x in A[rr]]
        for i in range(m):
            if i != rr and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[rr])]
        piv.append(c)
        rr += 1
    if any(all(A[i][c] == 0 for c in range(nv)) and A[i][nv] != 0 for i in range(m)):
        return None
    d = [Fr(0)] * nv
    for i, c in enumerate(piv):
        d[c] = A[i][nv]
    return [y0[j] + d[j] for j in range(nv)]


def ray_lift_cp(K):
    """Exact CP certificate through the extreme rays of P = range(K) cap R^n_+: K = R Y R^T with Y completely positive.
    Y is found by SDP (interior point), snapped exactly onto the affine constraints, and certified: m <= 4 by
    Maxfield-Minc (DNN = CP), otherwise by positive_split_cp."""
    import cvxpy as cp
    from rule_ensemble import extreme_rays, merge_proportional, psd_exact
    K = merge_proportional(K)
    n = len(K)
    rays = extreme_rays(K)
    m = len(rays)
    if m == 0:
        return None
    # unique lift when the rays are linearly independent: Y = (R^T R)^-1 R^T K R (R^T R)^-1, exactly
    if m <= 4:
        import sympy as sp
        Rs = sp.Matrix([[rays[a][i] for a in range(m)] for i in range(n)])
        if Rs.rank() == m:
            Ls = (Rs.T * Rs).inv() * Rs.T
            Ys = Ls * sp.Matrix(K) * Ls.T
            Yx = [[Fr(int(sp.fraction(Ys[a, b])[0]), int(sp.fraction(Ys[a, b])[1])) for b in range(m)] for a in range(m)]
            if (all(v >= 0 for row in Yx for v in row) and psd_exact(Yx)[0] and
                    all(sum(rays[a][i] * Yx[a][b] * rays[b][j] for a in range(m) for b in range(m)) == K[i][j]
                        for i in range(n) for j in range(n))):
                return f"ray lift, m = {m}, unique Y (Maxfield-Minc)"
            return None
    R = np.array([[float(x) for x in r] for r in rays]).T  # n x m
    Kf = np.array(K, dtype=float)
    sc = Kf.max()
    Y = cp.Variable((m, m), symmetric=True)
    t = cp.Variable()
    cons = [R @ Y @ R.T == Kf / sc, Y - t * np.eye(m) >> 0, Y >= t]
    prob = cp.Problem(cp.Maximize(t), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        return None
    if Y.value is None or t.value is None or t.value <= 1e-9:
        return None
    # exact snap: unknowns = upper-triangular entries of Y (scaled back by sc)
    pairs = [(a, b) for a in range(m) for b in range(a, m)]
    y0 = [Fr(float(Y.value[a, b] * sc)).limit_denominator(10**12) for (a, b) in pairs]
    Arows, bvec = [], []
    for i in range(n):
        for j in range(i, n):
            Arows.append([rays[a][i] * rays[b][j] + (rays[b][i] * rays[a][j] if a != b else 0) for (a, b) in pairs])
            bvec.append(Fr(K[i][j]))
    y = _solve_affine_exact(Arows, bvec, y0)
    if y is None:
        return None
    Yx = [[Fr(0)] * m for _ in range(m)]
    for (a, b), v in zip(pairs, y):
        Yx[a][b] = Yx[b][a] = v
    if any(v < 0 for row in Yx for v in row) or not psd_exact(Yx)[0]:
        return None
    ok = all(sum(rays[a][i] * Yx[a][b] * rays[b][j] for a in range(m) for b in range(m)) == K[i][j]
             for i in range(n) for j in range(n))
    if not ok:
        return None
    if m <= 4:
        return f"ray lift, m = {m} (Maxfield-Minc)"
    den = 1
    for row in Yx:
        for v in row:
            den = den * v.denominator // np.gcd(den, v.denominator)
    Yi = [[int(v * den) for v in row] for row in Yx]
    if positive_split_cp(Yi):
        return f"ray lift, m = {m}, Y by positive split"
    return None
