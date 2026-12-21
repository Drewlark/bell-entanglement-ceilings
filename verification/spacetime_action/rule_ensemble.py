"""Are quantum-shaped couplings typical among simple exact laws?

Ensemble. Each side of the mirror is a chain of k sites with q states. Site 1 is the boundary state the lab reads;
site k is next to the mirror. A 0/1 matrix T constrains each neighbouring pair (the same on both sides), and a
symmetric 0/1 matrix B couples the two sites at the mirror. Counting measure. The coarse-grained coupling on
boundary states is K = C B C^T with C = T^(k-1). T is uniform on {0,1}^(q x q), B uniform on symmetric 0/1
matrices.

Classification of each K, exact or certified:
  notpsd    exact pivoted LDL^T in rational arithmetic;
  cp        n <= 4 live states (Maxfield-Minc), or diagonally dominant, or a rational factorisation W W^T, W >= 0,
            with K - W W^T entrywise non-negative and diagonally dominant (checked exactly);
  noncp     a copositive witness X' with <X', K> < 0: X' is checked copositive exactly by simplicial subdivision
            (Bundfuss-Duer) in integer arithmetic; the candidate comes from an SDP (Parrilo's K^(1), heuristic);
  unclass   PSD, and neither certificate was found within the limits.
For PSD K the best flat-frequency CHSH value is estimated by a see-saw over readouts (union settings, the same lab
weights on both sides; flatness is linear for PSD K: K F_x = f for all x). This is a lower bound on the maximum.

Usage: python3 rule_ensemble.py            full ensemble (q = 4..8, k = 1, 2, 3, 4, 6, 8), writes rule_ensemble.json
       python3 rule_ensemble.py --merge    rebuild rule_ensemble.json from the per-cell files
       python3 rule_ensemble.py --ci       controls, a reduced ensemble, and exact re-verification of the stored
                                           non-CP witnesses in rule_ensemble.json
Requires numpy, scipy, cvxpy (Clarabel).
"""
import json
import math
import os
import sys
import time
from fractions import Fraction as Fr
from multiprocessing import Pool

import cvxpy as cp
import numpy as np
from scipy.optimize import linprog, minimize

HERE = os.path.dirname(os.path.abspath(__file__))
SIGNS = {(0, 2): 1, (0, 3): -1, (1, 2): 1, (1, 3): 1}


# ---------------------------------------------------------------- exact linear algebra
def psd_exact(K):
    """Exact PSD test and rank for a symmetric integer/rational matrix (list of lists)."""
    A = [[Fr(x) for x in row] for row in K]
    idx = list(range(len(A)))
    rank = 0
    while idx:
        d = [A[i][i] for i in idx]
        if min(d) < 0:
            return False, None
        p = max(idx, key=lambda i: A[i][i])
        if A[p][p] == 0:
            return all(A[i][j] == 0 for i in idx for j in idx), rank
        rest = [i for i in idx if i != p]
        piv = A[p][p]
        for i in rest:
            if A[i][p] != 0:
                f = A[i][p] / piv
                for j in rest:
                    A[i][j] -= f * A[p][j]
        idx = rest
        rank += 1
    return True, rank


def rank_exact(T):
    A = [[Fr(x) for x in row] for row in T]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        p = next((i for i in range(r, m) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c] / A[r][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        r += 1
    return r


def primitive(T):
    q = T.shape[0]
    P = (T > 0).astype(np.int64)
    M = P.copy()
    for _ in range((q - 1) ** 2 + 1):
        if M.min() > 0:
            return True
        M = ((M @ P) > 0).astype(np.int64)
    return bool(M.min() > 0)


# ---------------------------------------------------------------- CP certificates
def dd_exact(R):
    n = len(R)
    for i in range(n):
        if any(R[i][j] < 0 for j in range(n)):
            return False
        if R[i][i] < sum(R[i][j] for j in range(n) if j != i):
            return False
    return True


def symnmf(target, r, rng, restarts=4):
    n = target.shape[0]

    def f(v):
        W = v.reshape(n, r)
        D = W @ W.T - target
        return (D * D).sum(), (4 * D @ W).ravel()

    best, bestW = np.inf, None
    for _ in range(restarts):
        v0 = rng.uniform(0, 1, n * r) * math.sqrt(max(target.mean(), 1e-3) / r * 2)
        res = minimize(f, v0, jac=True, method="L-BFGS-B", bounds=[(0, None)] * (n * r),
                       options={"maxiter": 30000, "maxfun": 60000, "ftol": 0, "gtol": 1e-15})
        if res.fun < best:
            best, bestW = res.fun, res.x.reshape(n, r)
    return bestW


def merge_proportional(K, return_keep=False):
    """Merge states whose rows of K are proportional (exact). CP status is unchanged both ways:
    if row u' = mu * row u (mu = K_uu'/K_uu), any factor of the merged matrix extends with w_u' = mu w_u."""
    n = len(K)
    keep = []
    for u in range(n):
        dup = False
        for v in keep:
            mu = Fr(K[u][v], K[v][v])
            if all(K[u][j] * K[v][v] == K[u][v] * K[v][j] for j in range(n)):
                dup = True
                break
        if not dup:
            keep.append(u)
    Km = [[K[i][j] for j in keep] for i in keep]
    return (Km, keep) if return_keep else Km


def nullspace_exact(K):
    """Basis of the null space of a rational matrix (Fractions)."""
    A = [[Fr(x) for x in row] for row in K]
    m, n = len(A), len(A[0])
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, m) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        inv = 1 / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(n) if c not in piv]
    basis = []
    for fc in free:
        v = [Fr(0)] * n
        v[fc] = Fr(1)
        for i, pc in enumerate(piv):
            v[pc] = -A[i][fc]
        basis.append(v)
    return basis


def extreme_rays(K):
    """Extreme rays of P = range(K) cap R^n_+ (exact): a ray is fixed by d - 1 independent zero coordinates."""
    from itertools import combinations
    n = len(K)
    N = nullspace_exact(K)  # range(K) = orthogonal complement of null(K) (K symmetric)
    d = n - len(N)
    rays = []
    for Z in combinations(range(n), d - 1):
        rows = [list(g) for g in N] + [[Fr(1) if j == z else Fr(0) for j in range(n)] for z in Z]
        sol = nullspace_exact(rows) if rows else [[Fr(1) if j == i else Fr(0) for j in range(n)] for i in range(n)]
        if len(sol) != 1:
            continue
        v = sol[0]
        if all(x <= 0 for x in v):
            v = [-x for x in v]
        if all(x >= 0 for x in v) and any(x > 0 for x in v):
            g = max(x for x in v)
            v = tuple(x / g for x in v)
            if v not in rays:
                rays.append(v)
    return rays


def exact_dictionary_factor(K, vecs):
    """Find c >= 0 with sum_v c_v v v^T = K exactly; vecs are non-negative rational vectors."""
    n = len(K)
    pairs = [(i, j) for i in range(n) for j in range(i, n)]
    Aeq = np.array([[float(v[i] * v[j]) for v in vecs] for (i, j) in pairs])
    beq = np.array([float(K[i][j]) for (i, j) in pairs])
    sc = max(1.0, beq.max())
    r = linprog(np.zeros(len(vecs)), A_eq=Aeq / sc, b_eq=beq / sc, bounds=[(0, None)] * len(vecs), method="highs")
    if r.status != 0:
        return False
    supp = [t for t in range(len(vecs)) if r.x[t] > 1e-12 * sc]
    # exact solve on the support (a vertex solution: columns independent), then check
    M = [[vecs[t][i] * vecs[t][j] for t in supp] + [Fr(K[i][j])] for (i, j) in pairs]
    rows, cols = len(M), len(supp)
    A = [list(row) for row in M]
    piv, rr = [], 0
    for c in range(cols):
        p = next((i for i in range(rr, rows) if A[i][c] != 0), None)
        if p is None:
            continue
        A[rr], A[p] = A[p], A[rr]
        inv = 1 / A[rr][c]
        A[rr] = [x * inv for x in A[rr]]
        for i in range(rows):
            if i != rr and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[rr])]
        piv.append(c)
        rr += 1
    if any(all(A[i][c] == 0 for c in range(cols)) and A[i][cols] != 0 for i in range(rows)):
        return False
    if len(piv) < cols:
        return False
    coef = [A[i][cols] for i in range(len(piv))]
    if any(c < 0 for c in coef):
        return False
    return all(sum(coef[q_] * vecs[supp[q_]][i] * vecs[supp[q_]][j] for q_ in range(cols)) == K[i][j] for (i, j) in pairs)


def exact_simplex_feasible(A, b, max_iter=5000):
    """Exact phase-1 simplex (Bland's rule) for {x >= 0 : A x = b}; A, b rational. Returns x or None."""
    m, nv = len(A), len(A[0])
    A = [list(r) for r in A]
    b = list(b)
    for i in range(m):
        if b[i] < 0:
            A[i] = [-x for x in A[i]]
            b[i] = -b[i]
    # tableau with artificials nv..nv+m-1
    T = [A[i] + [Fr(1) if j == i else Fr(0) for j in range(m)] + [b[i]] for i in range(m)]
    basis = [nv + i for i in range(m)]
    ncol = nv + m
    for _ in range(max_iter):
        # reduced costs for objective: minimise sum of artificials
        cost = [Fr(0)] * ncol
        for j in range(nv, ncol):
            cost[j] = Fr(1)
        red = [cost[j] - sum(cost[basis[i]] * T[i][j] for i in range(m)) for j in range(ncol)]
        enter = next((j for j in range(ncol) if red[j] < 0), None)
        if enter is None:
            break
        ratios = [(T[i][-1] / T[i][enter], basis[i], i) for i in range(m) if T[i][enter] > 0]
        if not ratios:
            return None
        _, _, r = min(ratios)
        piv = T[r][enter]
        T[r] = [x / piv for x in T[r]]
        for i in range(m):
            if i != r and T[i][enter] != 0:
                f = T[i][enter]
                T[i] = [x - f * y for x, y in zip(T[i], T[r])]
        basis[r] = enter
    else:
        return None
    if sum(T[i][-1] for i in range(m) if basis[i] >= nv) != 0:
        return None
    x = [Fr(0)] * nv
    for i in range(m):
        if basis[i] < nv:
            x[basis[i]] = T[i][-1]
    return x


def exact_dictionary_factor_exact(K, vecs):
    n = len(K)
    pairs = [(i, j) for i in range(n) for j in range(i, n)]
    A = [[v[i] * v[j] for v in vecs] for (i, j) in pairs]
    b = [Fr(K[i][j]) for (i, j) in pairs]
    x = exact_simplex_feasible(A, b)
    if x is None:
        return False
    return all(sum(x[t] * vecs[t][i] * vecs[t][j] for t in range(len(vecs))) == K[i][j] for (i, j) in pairs)


def rank2_cp(K):
    """Exact: a DNN matrix of rank 2 is CP. K = [a b] Y [a b]^T with a, b the two extreme rays of range(K) cap R^n_+;
    Y is then a 2 x 2 DNN matrix, and Y = beta^-1 (g, beta)(g, beta)^T + (alpha - g^2/beta) e1 e1^T."""
    rays = extreme_rays(K)
    if len(rays) != 2:
        return False
    a, b = rays
    n = len(K)
    # exact solve: Y = (R^T R)^-1 R^T K R (R^T R)^-1 with R = [a b], then verify K = R Y R^T
    G = [[sum(a[i] * a[i] for i in range(n)), sum(a[i] * b[i] for i in range(n))],
         [sum(a[i] * b[i] for i in range(n)), sum(b[i] * b[i] for i in range(n))]]
    det = G[0][0] * G[1][1] - G[0][1] ** 2
    if det == 0:
        return False
    Gi = [[G[1][1] / det, -G[0][1] / det], [-G[0][1] / det, G[0][0] / det]]
    R = [[a[i], b[i]] for i in range(n)]
    RtKR = [[sum(R[i][p] * K[i][j] * R[j][q_] for i in range(n) for j in range(n)) for q_ in range(2)] for p in range(2)]
    Y = [[sum(Gi[p][s] * RtKR[s][t] * Gi[t][q_] for s in range(2) for t in range(2)) for q_ in range(2)] for p in range(2)]
    if not all(sum(R[i][p] * Y[p][q_] * R[j][q_] for p in range(2) for q_ in range(2)) == K[i][j]
               for i in range(n) for j in range(n)):
        return False
    al, g, be = Y[0][0], Y[0][1], Y[1][1]
    if g < 0 or al < 0 or be < 0 or al * be < g * g:
        return False
    return True


def cp_certificate(K, rng, extra=()):
    """Return a certificate tag if K (live, PSD, integer) is certified CP, else None. Every tag is exact.
    extra: optional non-negative integer vectors on the same states (e.g. columns of C) added to the dictionary."""
    K, keep = merge_proportional(K, return_keep=True)
    n = len(K)
    extra = [tuple(Fr(int(v[i])) for i in keep) for v in extra]
    extra = [v for v in extra if any(x > 0 for x in v)]
    if n <= 4:
        return "n<=4"
    if dd_exact(K):
        return "diag-dominant"
    unit = [tuple(Fr(1) if j == i else Fr(0) for j in range(n)) for i in range(n)]
    pairv = [tuple(Fr(1) if j in (i, k) else Fr(0) for j in range(n)) for i in range(n) for k in range(i + 1, n)]
    rays = extreme_rays(K)
    sums = [tuple(a_ + w * b_ for a_, b_ in zip(a, b)) for i_, a in enumerate(rays) for b in rays[i_ + 1:] for w in (1, 2, Fr(1, 2))]
    if exact_dictionary_factor(K, unit + pairv + rays + sums + extra):
        return "exact factorisation (rays, C columns)"
    Kf = np.array(K, dtype=float)
    W = symnmf(Kf / Kf.diagonal().max(), n * (n + 1) // 2, rng)
    cols = []
    for c in W.T:
        if c.max() <= 1e-6:
            continue
        c = c / c.max()
        c[c < 1e-6] = 0
        cols.append(tuple(Fr(int(round(x * 2**20)), 2**20) for x in c))
    if exact_dictionary_factor(K, unit + pairv + rays + sums + extra + cols):
        return "exact factorisation (rays + NMF columns)"
    if psd_exact(K)[1] == 2 and rank2_cp(K):
        return "exact rank-2"
    if exact_dictionary_factor_exact(K, unit + pairv + rays + sums + extra):
        return "exact factorisation (exact simplex)"
    return None


# ---------------------------------------------------------------- non-CP certificates
def k1_witness(Kh):
    """Candidate copositive witness X with multipliers M^k (heuristic SDP).

    Certificate used: for y >= 0, (sum_k y_k) y^T X y = sum_k y_k y^T (X - M^k) y + sum_{ijk} M^k_ij y_i y_j y_k.
    It is >= 0 if every X - M^k is PSD and every symmetrised coefficient of the cubic form is >= 0:
    M^a_aa >= 0, M^b_aa + 2 M^a_ab >= 0 (a != b), M^c_ab + M^b_ac + M^a_bc >= 0 (a < b < c).
    (Parrilo's first SOS level, in the LMI form of Bomze and de Klerk, with equalities relaxed to inequalities.)"""
    n = Kh.shape[0]
    X = cp.Variable((n, n), symmetric=True)
    Ms = [cp.Variable((n, n), symmetric=True) for _ in range(n)]
    cons = [cp.trace(X) == 1]
    for i in range(n):
        cons += [X - Ms[i] >> 0, Ms[i][i, i] >= 0]
        for j in range(n):
            if j != i:
                cons.append(Ms[j][i, i] + 2 * Ms[i][i, j] >= 0)
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                cons.append(Ms[i][j, k] + Ms[j][i, k] + Ms[k][i, j] >= 0)
    prob = cp.Problem(cp.Minimize(cp.sum(cp.multiply(X, Kh))), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        return None, None, None
    if X.value is None:
        return None, None, None
    return prob.value, np.array(X.value), [np.array(M.value) for M in Ms]


def check_k1_certificate(X, Ms):
    """Exact check (Fractions) that X is copositive via the multipliers Ms (see k1_witness)."""
    n = len(X)
    for a in range(n):
        if Ms[a][a][a] < 0:
            return False
        for b in range(n):
            if b != a and Ms[b][a][a] + 2 * Ms[a][a][b] < 0:
                return False
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                if Ms[c][a][b] + Ms[b][a][c] + Ms[a][b][c] < 0:
                    return False
    return all(psd_exact([[X[i][j] - Ms[k][i][j] for j in range(n)] for i in range(n)])[0] for k in range(n))


def rationalise_sym(A, den):
    n = len(A)
    R = [[Fr(int(round(A[i][j] * den)), den) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i):
            R[i][j] = R[j][i]
    return R


def copositive_exact(Xi, max_simplices=200_000):
    """Exact strict-copositivity check of an integer symmetric matrix by simplicial subdivision.

    Returns True (certified copositive), False (a vertex with x^T X x < 0 found), or None (limit reached)."""
    n = len(Xi)
    Xi = [[int(v) for v in row] for row in Xi]

    def prod(p, r):
        return sum(p[a] * sum(Xi[a][b] * r[b] for b in range(n)) for a in range(n))

    verts = [([1 if j == i else 0 for j in range(n)], 1) for i in range(n)]  # (integer vector, denominator)
    root = list(range(n))
    A0 = [[prod(verts[a][0], verts[b][0]) for b in root] for a in root]
    stack = [(root, A0)]
    count = 0
    while stack:
        simp, A = stack.pop()
        count += 1
        if count > max_simplices:
            return None
        if any(A[i][i] < 0 for i in range(n)):
            return False
        if min(min(row) for row in A) >= 0:
            continue
        # split the longest edge (Euclidean, in simplex coordinates; only the choice uses floats)
        best, ea, eb = -1.0, 0, 1
        for a in range(n):
            pa, da = verts[simp[a]]
            for b in range(a + 1, n):
                pb, db = verts[simp[b]]
                L = sum((x / da - y / db) ** 2 for x, y in zip(pa, pb))
                if L > best:
                    best, ea, eb = L, a, b
        pa, da = verts[simp[ea]]
        pb, db = verts[simp[eb]]
        D = max(da, db)
        pm = [x * (D // da) + y * (D // db) for x, y in zip(pa, pb)]
        verts.append((pm, 2 * D))
        m = len(verts) - 1
        row = [prod(pm, verts[simp[j]][0]) for j in range(n)]
        for repl in (ea, eb):
            s2 = list(simp)
            s2[repl] = m
            A2 = [list(r) for r in A]
            mm = prod(pm, pm)
            for j in range(n):
                A2[repl][j] = A2[j][repl] = row[j]
            A2[repl][repl] = mm
            stack.append((s2, A2))
    return True


def noncp_certificate(K):
    """Return a witness (X, Ms as strings) certified exactly: X copositive and <X, K> < 0. Else None."""
    Kf = np.array(K, dtype=float)
    Kh = Kf / Kf.diagonal().max()
    val, X, Ms = k1_witness(Kh)
    if X is None or val > -1e-7:
        return None
    n = len(K)
    den = 2**32
    Xr = rationalise_sym(X, den)
    Mr = [rationalise_sym(M, den) for M in Ms]
    # repair rounding in the linear conditions by raising entries of M (absorbed by the eps I margin below)
    for a in range(n):
        if Mr[a][a][a] < 0:
            Mr[a][a][a] = Fr(0)
        for b in range(n):
            if b != a:
                d = Mr[b][a][a] + 2 * Mr[a][a][b]
                if d < 0:
                    Mr[a][a][b] -= d / 2
                    Mr[a][b][a] = Mr[a][a][b]
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                d = Mr[c][a][b] + Mr[b][a][c] + Mr[a][b][c]
                if d < 0:
                    Mr[a][b][c] -= d
                    Mr[a][c][b] = Mr[a][b][c]
    v = sum(Xr[i][j] * K[i][j] for i in range(n) for j in range(n))
    if v >= 0:
        return None
    eps = -v / (2 * sum(K[i][i] for i in range(n)))
    Xp = [[Xr[i][j] + (eps if i == j else 0) for j in range(n)] for i in range(n)]
    if sum(Xp[i][j] * K[i][j] for i in range(n) for j in range(n)) >= 0:
        return None
    if not check_k1_certificate(Xp, Mr):
        return None
    return {"X": [[str(x) for x in row] for row in Xp], "M": [[[str(x) for x in row] for row in M] for M in Mr]}


def verify_witness(W, K):
    X = [[Fr(x) for x in row] for row in W["X"]]
    Ms = [[[Fr(x) for x in row] for row in M] for M in W["M"]]
    n = len(K)
    return sum(X[i][j] * K[i][j] for i in range(n) for j in range(n)) < 0 and check_k1_certificate(X, Ms)


# ---------------------------------------------------------------- readout see-saw
def best_flat_chsh(K, rng, restarts=16, sweeps=30):
    """See-saw over lab weights M(x, a, u) >= 0 (x = 0..3, the same weights on both sides) with K F_x = f."""
    Kf = np.array(K, dtype=float)
    Kf = Kf / Kf.max()
    n = Kf.shape[0]
    A_eq = np.hstack([Kf, Kf])
    best = -np.inf
    for rs in range(restarts):
        F0 = np.ones(n) if rs % 2 == 0 else rng.dirichlet(np.ones(n)) * n
        f = Kf @ F0
        Z = F0 @ f

        def lp(c):
            r = linprog(-(np.concatenate([c, -c])), A_eq=A_eq, b_eq=f, bounds=[(0, None)] * (2 * n), method="highs")
            if r.status != 0:
                return F0 * 0.0
            return r.x[:n] - r.x[n:]

        G = {y: F0 * (2 * rng.uniform(0, 1, n) - 1) for y in (2, 3)}  # interior start: M+ = F0 w, M- = F0 (1 - w)
        for _ in range(sweeps):
            for x in (0, 1):
                G[x] = lp(Kf @ sum(sg * G[y] for (xx, y), sg in SIGNS.items() if xx == x))
            for y in (2, 3):
                G[y] = lp(Kf @ sum(sg * G[x] for (x, yy), sg in SIGNS.items() if yy == y))
        best = max(best, sum(sg * G[x] @ Kf @ G[y] for (x, y), sg in SIGNS.items()) / Z)
    return float(best)


# ---------------------------------------------------------------- the ensemble
def classify_rule(args):
    q, k, seed = args
    rng = np.random.default_rng(seed)
    T = rng.integers(0, 2, size=(q, q)).astype(np.int64)
    Bu = np.triu(rng.integers(0, 2, size=(q, q)))
    B = (Bu + Bu.T - np.diag(np.diag(Bu))).astype(np.int64)
    C = np.linalg.matrix_power(T, k - 1) if k > 1 else np.eye(q, dtype=np.int64)
    K = C @ B @ C.T
    Kl = [[int(x) for x in row] for row in K]
    rec = {"seed": int(seed), "q": q, "T_rank": rank_exact(T.tolist()), "T_primitive": primitive(T),
           "B_psd": psd_exact(B.tolist())[0]}
    ok, _ = psd_exact(Kl)
    if not ok:
        rec["cls"] = "notpsd"
        return rec
    live = [i for i in range(q) if Kl[i][i] > 0]
    Kv = [[Kl[i][j] for j in live] for i in live]
    rec["n"] = len(live)
    rec["K_rank"] = psd_exact(Kv)[1] if Kv else 0
    if not Kv:
        rec["cls"] = "cp"
        rec["cert"] = "zero"
        return rec
    from itertools import combinations
    cols = [C[live, c] for c in range(q)]
    extra = cols + [a + b for a, b in combinations(cols, 2)] + [a + b + c for a, b, c in combinations(cols, 3)]
    extra.append(sum(cols))
    tag = cp_certificate(Kv, rng, extra)
    if tag:
        rec["cls"] = "cp"
        rec["cert"] = tag
        return rec
    W = noncp_certificate(Kv)
    rec["cls"] = "noncp" if W else "unclass"
    rec["C"] = C[live].tolist()
    if W:
        rec["witness"] = W
    rec["K"] = Kv
    rec["T"] = T.tolist()
    rec["B"] = B.tolist()
    rec["S"] = best_flat_chsh(Kv, rng)
    return rec


def run_ensemble(qs, ks, n_rules, seed0=20261220, procs=4):
    jobs = [(q, k, seed0 + 1_000_003 * q + 10_007 * k + i) for q in qs for k in ks for i in range(n_rules)]
    with Pool(procs) as pool:
        recs = pool.map(classify_rule, jobs, chunksize=20)
    cells = {}
    for (q, k, _), r in zip(jobs, recs):
        cells.setdefault(f"q={q},k={k}", []).append(r)
    return cells


def summarise(cells):
    out = {}
    for key, recs in cells.items():
        cnt = {c: sum(r["cls"] == c for r in recs) for c in ("notpsd", "cp", "noncp", "unclass")}
        Ss = sorted(r["S"] for r in recs if r["cls"] == "noncp")
        out[key] = {"rules": len(recs), **cnt,
                    "noncp_frac": cnt["noncp"] / len(recs),
                    "noncp_S_gt_2": sum(s > 2 + 1e-6 for s in Ss),
                    "noncp_S_max": max(Ss) if Ss else None,
                    "noncp_S_median": Ss[len(Ss) // 2] if Ss else None,
                    "violations_R1": sum(r["cls"] == "noncp" and r["T_rank"] == r["q"] for r in recs),
                    "noncp_T_primitive": sum(r["cls"] == "noncp" and r["T_primitive"] for r in recs),
                    "psd_B_psd": sum(r["cls"] != "notpsd" and r["B_psd"] for r in recs),
                    "psd_T_invertible": sum(r["cls"] != "notpsd" and r["T_rank"] == r["q"] for r in recs),
                    "psd_rank_hist": {str(h): sum(r["cls"] != "notpsd" and r.get("K_rank") == h for r in recs)
                                      for h in range(0, 9) if any(r["cls"] != "notpsd" and r.get("K_rank") == h for r in recs)},
                    "classes": "".join({"notpsd": "N", "cp": "C", "noncp": "X", "unclass": "U"}[r["cls"]] for r in recs)}
    return out


# ---------------------------------------------------------------- addendum E1: flat CHSH of the not-PSD couplings
def notpsd_job(args):
    q, k, seed = args
    rng = np.random.default_rng(seed)
    T = rng.integers(0, 2, size=(q, q)).astype(np.int64)
    Bu = np.triu(rng.integers(0, 2, size=(q, q)))
    B = (Bu + Bu.T - np.diag(np.diag(Bu))).astype(np.int64)
    C = np.linalg.matrix_power(T, k - 1) if k > 1 else np.eye(q, dtype=np.int64)
    K = C @ B @ C.T
    if psd_exact([[int(x) for x in row] for row in K])[0]:
        return None
    live = [i for i in range(q) if K[i].any()]
    Kv = K[np.ix_(live, live)]
    return best_flat_chsh(Kv.tolist(), np.random.default_rng(seed + 1), restarts=8, sweeps=20)


def run_e1(qs, ks, per_cell, seed0=20261220, procs=4):
    out = {}
    with Pool(procs) as pool:
        for q in qs:
            for k in ks:
                vals, i = [], 0
                while len(vals) < per_cell:
                    jobs = [(q, k, seed0 + 1_000_003 * q + 10_007 * k + j) for j in range(i, i + 200)]
                    i += 200
                    vals += [v for v in pool.map(notpsd_job, jobs) if v is not None]
                vals = vals[:per_cell]
                out[f"q={q},k={k}"] = {"n": len(vals), "frac_gt_2": sum(v > 2 + 1e-6 for v in vals) / len(vals),
                                       "frac_gt_tsirelson": sum(v > 2 * math.sqrt(2) + 1e-6 for v in vals) / len(vals),
                                       "max": max(vals), "median": float(np.median(vals))}
                print(f"E1 q={q} k={k}", json.dumps(out[f"q={q},k={k}"]), flush=True)
    return out


# ---------------------------------------------------------------- controls
def control_8229():
    u = [(Fr(1), Fr(0)), (Fr(0), Fr(1)), (Fr(20, 29), Fr(21, 29)), (Fr(-20, 29), Fr(21, 29))]
    E = [[a[0] * b[0] + a[1] * b[1] for b in u] for a in u]
    sig = [[1, -1], [-1, 1]]
    N = [[841 * (1 + E[i // 2][j // 2] * sig[i % 2][j % 2]) for j in range(8)] for i in range(8)]
    assert all(x.denominator == 1 for row in N for x in row)
    N = [[int(x) for x in row] for row in N]
    return N


def run_controls(rng):
    ok = True
    N = control_8229()
    psd, rank = psd_exact(N)
    W = noncp_certificate(N)
    S = best_flat_chsh(N, rng, restarts=24)
    good = psd and W is not None and verify_witness(W, N) and S >= 82 / 29 - 1e-6
    print(f"[{'PASS' if good else 'FAIL'}] control 82/29 table: PSD {psd} (rank {rank}), witness {W is not None}, "
          f"see-saw S = {S:.6f} (82/29 = {82 / 29:.6f})")
    ok &= good
    n_ok, Smax = 0, -np.inf
    for t in range(10):
        n = int(rng.integers(5, 9))
        Wm = rng.integers(0, 3, size=(n, 2 * n))
        K = (Wm @ Wm.T).tolist()
        if cp_certificate(K, rng):
            n_ok += 1
        Smax = max(Smax, best_flat_chsh(K, rng, restarts=4))
    good = n_ok == 10 and Smax <= 2 + 1e-6
    print(f"[{'PASS' if good else 'FAIL'}] control random W W^T: {n_ok}/10 certified CP; largest see-saw S {Smax:.6f} <= 2")
    ok &= good
    cnt = good_n = 0
    for sd in range(20000):
        r = np.random.default_rng(sd)
        Bu = np.triu(r.integers(0, 2, size=(6, 6)))
        Bl = (Bu + Bu.T - np.diag(np.diag(Bu))).tolist()
        if psd_exact(Bl)[0]:
            live = [i for i in range(6) if Bl[i][i] > 0]
            if live:
                cnt += 1
                good_n += bool(cp_certificate([[Bl[i][j] for j in live] for i in live], rng))
    good = good_n == cnt
    print(f"[{'PASS' if good else 'FAIL'}] control PSD 0/1 matrices (provably CP): {good_n}/{cnt} certified")
    ok &= good
    return ok


if __name__ == "__main__":
    rng = np.random.default_rng(7)
    t0 = time.time()
    if "--e1" in sys.argv:
        e1 = run_e1([4, 5, 6, 8], [1, 2, 4, 8], 300)
        path = os.path.join(HERE, "rule_ensemble.json")
        data = json.load(open(path))
        data["e1_notpsd_flat_chsh"] = e1
        json.dump(data, open(path, "w"))
        sys.exit(0)
    if "--ci" in sys.argv:
        ok = run_controls(rng)
        cells = run_ensemble([5, 6], [1, 2, 3], 60)
        summ = summarise(cells)
        v1 = sum(s["violations_R1"] for s in summ.values())
        print(f"[{'PASS' if v1 == 0 else 'FAIL'}] reduced ensemble: no PSD-not-CP rule with invertible T ({v1} found)")
        ok &= v1 == 0
        path = os.path.join(HERE, "rule_ensemble.json")
        data = json.load(open(path))
        same = all(summ[key]["classes"] == data["summary"][key]["classes"][:60] for key in summ)
        print(f"[{'PASS' if same else 'FAIL'}] reduced ensemble reproduces the first 60 rules of each stored cell")
        ok &= same
        nw = bad = 0
        for key, recs in data["noncp_rules"].items():
            for r in recs:
                nw += 1
                bad += not verify_witness(r["witness"], r["K"])
        print(f"[{'PASS' if bad == 0 else 'FAIL'}] stored non-CP witnesses re-verified exactly: {nw - bad}/{nw}")
        ok &= bad == 0
        print(f"time {time.time() - t0:.0f} s")
        sys.exit(0 if ok else 1)
    qs = [int(x) for x in os.environ.get("QS", "4,5,6,7,8").split(",")]
    ks = [int(x) for x in os.environ.get("KS", "1,2,3,4,6,8").split(",")]
    n_rules = int(os.environ.get("NRULES", "3000"))
    cell_dir = os.environ.get("CELL_DIR", os.path.join(HERE, "rule_ensemble_cells"))
    os.makedirs(cell_dir, exist_ok=True)
    if "--merge" not in sys.argv:
        if not run_controls(rng):
            sys.exit(1)
        for q in qs:
            for k in ks:
                path = os.path.join(cell_dir, f"q{q}_k{k}.json")
                if os.path.exists(path):
                    continue
                t1 = time.time()
                cells = run_ensemble([q], [k], n_rules)
                json.dump(cells, open(path + ".tmp", "w"))
                os.replace(path + ".tmp", path)
                print(f"cell q={q} k={k} done in {time.time() - t1:.0f} s", flush=True)
    cells = {}
    for q in qs:
        for k in ks:
            cells.update(json.load(open(os.path.join(cell_dir, f"q{q}_k{k}.json"))))
    summ = summarise(cells)
    for key, s_ in summ.items():
        print(key, json.dumps(s_))
    noncp = {key: [{k_: r[k_] for k_ in ("seed", "K", "T", "B", "S", "witness", "T_rank", "T_primitive", "n")}
                   for r in recs if r["cls"] == "noncp"] for key, recs in cells.items()}
    unclass = {key: [{k_: r[k_] for k_ in ("seed", "K", "T", "B", "C", "S", "T_rank", "T_primitive", "n")}
                     for r in recs if r["cls"] == "unclass"] for key, recs in cells.items()}
    certs = {key: {} for key in cells}
    for key, recs in cells.items():
        for r in recs:
            if r["cls"] == "cp":
                tag = r["cert"].split(" ")[0]
                certs[key][tag] = certs[key].get(tag, 0) + 1
    json.dump({"n_rules": n_rules, "summary": summ, "cp_certificates": certs, "noncp_rules": noncp,
               "unclassified": unclass}, open(os.path.join(HERE, "rule_ensemble.json"), "w"))
    print(f"time {time.time() - t0:.0f} s")
