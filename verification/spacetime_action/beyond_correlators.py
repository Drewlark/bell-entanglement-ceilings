"""Does the reflection-positive mirror class stay quantum beyond correlation inequalities? I3322 and CGLMP3.

Class. Mirror-symmetric positive laws with a positive semidefinite, entrywise non-negative crossing kernel and flat
setting frequencies on a common setting set (NOTE_reflection_positivity.md). With M = identity, every symmetric doubly
non-negative W with flat Z is a member, and every member's W = M K M^T is doubly non-negative. W((x,a),(y,b)) is the
weight of lab A reading (x, a) and lab B reading (y, b); P(a, b | x, y) = n^2 W with n settings in the common set.

Two versions:
  (i)  shared: both labs draw from the inequality's own settings (3 for I3322, 2 for CGLMP3);
  (ii) union: both labs draw from the union of A's and B's settings (6 and 4), and the inequality is read on the
       cross block, as for CHSH on the four canonical angles. (ii) contains (i).

Comparison. NPA hierarchy (projective measurements, Collins-Gisin form) at levels 1, 1+AB and 2, and see-saw lower
bounds in dimensions 2 and 3. Level 1 includes P(a, b | x, y) >= 0, which the 7- or 9-row moment matrix does not imply;
at the higher levels it is implied.

Requires cvxpy with Clarabel, numpy. Runtime: about 30 s. Pre-registered: with union settings the class exceeds the
quantum maximum on both inequalities (confirmed; it equals NPA level 1).
"""
import itertools
import math

import cvxpy as cp
import numpy as np


# ---------------------------------------------------------------- inequalities, on full tables P[x, y, a, b]
def i3322(P):
    """Collins-Gisin I3322 (<= 0 locally): -2 pA(0|1) - pA(0|2) - pB(0|1) + sum c_xy P(0,0|x,y)."""
    c = [[1, 1, 1], [1, 1, -1], [1, -1, 0]]
    pA = lambda x: sum(P[x, 0, 0, b] for b in range(2))
    pB = lambda y: sum(P[0, y, a, 0] for a in range(2))
    return (-2 * pA(0) - pA(1) - pB(0)
            + sum(c[x][y] * P[x, y, 0, 0] for x in range(3) for y in range(3)))


def cglmp3(P):
    """CGLMP for d = 3 (<= 2 locally): settings A1 = 0, A2 = 1, B1 = 0, B2 = 1."""
    d = 3
    pr = lambda x, y, f: sum(P[x, y, a, b] for a in range(d) for b in range(d) if f(a, b))
    return (pr(0, 0, lambda a, b: a == b) + pr(1, 0, lambda a, b: b == (a + 1) % d)
            + pr(1, 1, lambda a, b: a == b) + pr(0, 1, lambda a, b: b == a)
            - pr(0, 0, lambda a, b: a == (b - 1) % d) - pr(1, 0, lambda a, b: b == a)
            - pr(1, 1, lambda a, b: a == (b - 1) % d) - pr(0, 1, lambda a, b: b == (a - 1) % d))


INEQ = {"I3322": (i3322, 3, 2, 0.0), "CGLMP3": (cglmp3, 2, 3, 2.0)}  # functional, settings, outcomes, local bound


# ---------------------------------------------------------------- the class
def class_max(name, version):
    f, m, d, _ = INEQ[name]
    n = m if version == "shared" else 2 * m
    W = cp.Variable((n * d, n * d), symmetric=True)
    cons = [W >> 0, W >= 0]
    blk = lambda x, y: W[x * d:(x + 1) * d, y * d:(y + 1) * d]
    for x, y in itertools.product(range(n), repeat=2):
        cons.append(cp.sum(blk(x, y)) == 1 / n ** 2)
    for x, y in itertools.product(range(n), range(1, n)):  # no-signalling (automatic; imposed as a check)
        cons.append(cp.sum(blk(x, y), axis=1) == cp.sum(blk(x, 0), axis=1))
    off = 0 if version == "shared" else m
    P = {(x, y, a, b): n ** 2 * W[x * d + a, (off + y) * d + b]
         for x in range(m) for y in range(m) for a in range(d) for b in range(d)}
    Pa = np.empty((m, m, d, d), dtype=object)
    for k, v in P.items():
        Pa[k] = v
    prob = cp.Problem(cp.Maximize(f(Pa)), cons)
    prob.solve(solver="CLARABEL")
    assert prob.status == "optimal", prob.status
    # check the optimum directly: a doubly non-negative W with flat Z, and the value recomputed from it
    Wv = (W.value + W.value.T) / 2
    Pv = np.array([[[[n ** 2 * Wv[x * d + a, (off + y) * d + b] for b in range(d)] for a in range(d)]
                    for y in range(m)] for x in range(m)])
    sums = Wv.reshape(n, d, n, d).sum(axis=(1, 3))
    assert np.linalg.eigvalsh(Wv).min() > -1e-7 and Wv.min() > -1e-8 and np.abs(sums - 1 / n ** 2).max() < 1e-8
    assert abs(f(Pv) - prob.value) < 1e-6
    return prob.value


# ---------------------------------------------------------------- NPA (projectors, Collins-Gisin outcomes 0..d-2)
def reduce_word(w):
    """Letters (party, x, a); parties commute; same-setting projectors are idempotent and mutually orthogonal."""
    A = [l for l in w if l[0] == 0]
    B = [l for l in w if l[0] == 1]
    out = []
    for seq in (A, B):
        red = []
        for l in seq:
            if red and red[-1][1] == l[1]:
                if red[-1][2] != l[2]:
                    return None
                continue
            red.append(l)
        out.append(tuple(red))
    return tuple(out)


def key(w):
    r = reduce_word(w)
    if r is None:
        return None
    conj = (tuple(reversed(r[0])), tuple(reversed(r[1])))
    return min(r, conj)


def npa_max(name, level):
    f, m, d, _ = INEQ[name]
    letters = [(p, x, a) for p in (0, 1) for x in range(m) for a in range(d - 1)]
    words = [()] + [(l,) for l in letters]
    if level in ("1+AB", "2"):
        words += [(la, lb) for la in letters if la[0] == 0 for lb in letters if lb[0] == 1]
    if level == "2":
        words += [(l1, l2) for l1 in letters for l2 in letters if l1[0] == l2[0] and l1[1] != l2[1]]
    seen, rows = set(), []
    for w in words:
        r = reduce_word(w)
        if r is not None and r not in seen:
            seen.add(r)
            rows.append(w)
    N = len(rows)
    G = cp.Variable((N, N), symmetric=True)
    var = {}
    cons = [G >> 0]
    for i in range(N):
        for j in range(i, N):
            k = key(tuple(reversed(rows[i])) + rows[j])
            if k is None:
                cons.append(G[i, j] == 0)
            elif k == ((), ()):
                cons.append(G[i, j] == 1)
            elif k in var:
                cons.append(G[i, j] == G[var[k]])
            else:
                var[k] = (i, j)
    mom = lambda *ls: G[var[key(ls)]] if key(ls) != ((), ()) else 1
    P = np.empty((m, m, d, d), dtype=object)
    for x, y in itertools.product(range(m), repeat=2):
        for a, b in itertools.product(range(d), repeat=2):
            if a < d - 1 and b < d - 1:
                P[x, y, a, b] = mom((0, x, a), (1, y, b))
    for x, y in itertools.product(range(m), repeat=2):
        for a in range(d - 1):
            P[x, y, a, d - 1] = mom((0, x, a)) - sum(P[x, y, a, b] for b in range(d - 1))
        for b in range(d - 1):
            P[x, y, d - 1, b] = mom((1, y, b)) - sum(P[x, y, a, b] for a in range(d - 1))
        P[x, y, d - 1, d - 1] = 1 - sum(P[x, y, a, b] for a in range(d) for b in range(d) if (a, b) != (d - 1, d - 1))
    if level == "1":  # at higher levels P >= 0 is implied: each probability is a squared norm of a row combination
        cons += [P[x, y, a, b] >= 0 for x, y, a, b in itertools.product(range(m), range(m), range(d), range(d))]
    prob = cp.Problem(cp.Maximize(f(P)), cons)
    prob.solve(solver="CLARABEL")
    assert prob.status == "optimal", prob.status
    return prob.value, N


# ---------------------------------------------------------------- local bound and see-saw
def local_max(name):
    f, m, d, _ = INEQ[name]
    best = -1e9
    for sa in itertools.product(range(d), repeat=m):
        for sb in itertools.product(range(d), repeat=m):
            P = np.zeros((m, m, d, d))
            for x, y in itertools.product(range(m), repeat=2):
                P[x, y, sa[x], sb[y]] = 1
            best = max(best, f(P))
    return best


def seesaw(name, dim, restarts=30, iters=200, seed=0):
    """Lower bound: alternate optimal measurements (POVMs, by SDP for d > 2) and the best state."""
    f, m, d, _ = INEQ[name]
    rng = np.random.default_rng(seed)
    zero = np.zeros((m, m, d, d))
    const = f(zero)
    coef = np.zeros((m, m, d, d))
    for idx in itertools.product(range(m), range(m), range(d), range(d)):
        e = zero.copy()
        e[idx] = 1
        coef[idx] = f(e) - const

    def best_povm(O):
        """max sum_a tr(P_a O_a) over POVMs {P_a} on C^dim."""
        H = [(o + o.conj().T) / 2 for o in O]
        if d == 2:
            ev, V = np.linalg.eigh(H[0] - H[1])
            P0 = V[:, ev > 0] @ V[:, ev > 0].conj().T
            return [P0, np.eye(dim) - P0]
        Ps = [cp.Variable((dim, dim), hermitian=True) for _ in range(d)]
        prob = cp.Problem(cp.Maximize(cp.real(sum(cp.trace(H[a] @ Ps[a]) for a in range(d)))),
                          [P >> 0 for P in Ps] + [sum(Ps) == np.eye(dim)])
        prob.solve(solver="CLARABEL")
        return [np.array(P.value) for P in Ps]

    def rand_povm():
        return [best_povm([rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim)) for _ in range(d)])
                for _ in range(m)]

    def bell(A, B):
        return sum(coef[x, y, a, b] * np.kron(A[x][a], B[y][b])
                   for x in range(m) for y in range(m) for a in range(d) for b in range(d))

    best = -1e9
    for _ in range(restarts):
        A, B = rand_povm(), rand_povm()
        val = -1e9
        for _ in range(iters):
            Bop = bell(A, B)
            ev, V = np.linalg.eigh((Bop + Bop.conj().T) / 2)
            Psi = V[:, -1].reshape(dim, dim)  # psi[i dim + j] = Psi[i, j]; <X (x) Y> = tr(X Psi Y^T Psi^dag)
            A = [best_povm([sum(coef[x, y, a, b] * Psi @ B[y][b].T @ Psi.conj().T
                                for y in range(m) for b in range(d)) for a in range(d)]) for x in range(m)]
            B = [best_povm([sum(coef[x, y, a, b] * (Psi.conj().T @ A[x][a] @ Psi).T
                                for x in range(m) for a in range(d)) for b in range(d)]) for y in range(m)]
            Bop = bell(A, B)
            new = float(np.linalg.eigvalsh((Bop + Bop.conj().T) / 2)[-1]) + const
            if new < val + 1e-10:
                val = max(val, new)
                break
            val = new
        best = max(best, val)
    return best


def main():
    for name in ("I3322", "CGLMP3"):
        f, m, d, loc = INEQ[name]
        print(f"{name}: local max {local_max(name):.6f} (expected {loc})")
        for lv in ("1", "1+AB", "2"):
            v, N = npa_max(name, lv)
            print(f"  NPA level {lv:<4} ({N:>2} rows): {v:.6f}")
        for dim in (2, 3):
            print(f"  see-saw, dimension {dim}: {seesaw(name, dim):.6f}")
        q_upper, _ = npa_max(name, "2")
        npa1, _ = npa_max(name, "1")
        for version in ("shared", "union"):
            v = class_max(name, version)
            tag = "exceeds the quantum maximum" if v > q_upper + 1e-6 else "within the quantum maximum"
            if version == "union":
                tag += f"; NPA level 1 - class = {npa1 - v:+.1e}"
            print(f"  reflection-positive class, {version} settings: {v:.6f}  ({tag})")
        if name == "I3322":
            assert abs(local_max(name)) < 1e-12 and abs(q_upper - 0.25094) < 1e-4
            assert class_max(name, "union") > q_upper + 0.1 and abs(class_max(name, "union") - npa1) < 1e-5
        else:
            assert abs(local_max(name) - 2) < 1e-12 and abs(npa_max(name, "1+AB")[0] - 2.914854) < 1e-5
            assert class_max(name, "union") > q_upper + 0.2 and abs(class_max(name, "union") - npa1) < 1e-5
    print("OK")


if __name__ == "__main__":
    main()
