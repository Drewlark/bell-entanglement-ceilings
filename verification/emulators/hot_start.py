"""Noisy Newman–Moore starts for the four-channel rule of PROOF_feasibility.md, Theorem F1.1 (notes/NOTE_emulators.md, class B).

The start is generated row by row from an i.i.d. top row, s(y+1, x) = s(y, x) XOR s(y, x+1), with
  thermal defects: each new cell flipped with probability (1 - eta)/2 (thermal Newman–Moore, eta = tanh(beta J));
  site flips: after the start is built, each cell flipped with probability p.
At scale s = 2^k: t = 2s, outcome cells A = (2s, 4s), B = (2s, 2s), settings X = (2s, 6s), Y = (4s, 2s) (row, column);
each outcome cell c reads (c, c - t e_x, c - t e_y, c + t e_x) and outputs f = 0000111111010010. Distance d = 6s.
Error correction: r layers built from the same top row with independent noise, majority per cell; or (the idealised
decoder of Theorem F1.3) majority over layers of each relation's defect parity.

Predictions of F1.1: thermal S = (3/2) mu (1 + mu), mu = eta^(3^(k+1)); site flips S = (3/2) q^3 (1 + q), q = 1 - 2 p_eff.

Usage: python3 hot_start.py [--trials 100000]"""
import argparse
from math import comb, log2
import numpy as np

rng = np.random.default_rng(31)
SG = np.array([[1, 1, 1, -1], [1, 1, -1, 1], [1, -1, 1, 1], [-1, 1, 1, 1]])
F = np.array([int(c) for c in '0000111111010010'])


def build(n, rows, width, cells, p, eta, r, top):
    """values of the requested cells (dict cell -> array over n universes), majority over r layers"""
    q = (1 - eta)/2; need = {}
    for c in cells: need.setdefault(c[0], []).append(c[1])
    layers = []
    for _ in range(r):
        cur = top.copy(); vals = {}
        for y in range(rows + 1):
            for x in need.get(y, ()): vals[(y, x)] = cur[:, x].copy()
            if y == rows: break
            nxt = cur[:, :-1] ^ cur[:, 1:]
            if q > 0: nxt = nxt ^ (rng.random(nxt.shape, dtype=np.float32) < q).astype(np.int8)
            cur = nxt
        if p > 0:
            for c in vals: vals[c] = vals[c] ^ (rng.random(n) < p).astype(np.int8)
        layers.append(vals)
    if r == 1: return layers[0]
    return {c: (sum(L[c] for L in layers) > r//2).astype(np.int8) for c in cells}


def chsh(x, y, a, b):
    x, y, a, b = (np.asarray(v, np.int64) for v in (x, y, a, b)); k = 2*x + y; s = (1 - 2*a)*(1 - 2*b)
    E = np.array([s[k == i].mean() for i in range(4)]); return float(np.abs(SG @ E).max())


def run(s, p, eta, r, n, per_check=False):
    t = 2*s; A, B, X, Y = (2*s, 4*s), (2*s, 2*s), (2*s, 6*s), (4*s, 2*s)
    rd = lambda c: [c, (c[0], c[1] - t), (c[0] - t, c[1]), (c[0], c[1] + t)]
    cells = sorted(set([X, Y] + rd(A) + rd(B))); width = 10*s + 2
    top = rng.integers(0, 2, (n, width), dtype=np.int8)
    if per_check:
        lays = [build(n, 4*s, width, cells, p, eta, 1, top) for _ in range(r)]
        c3, c2, c4, c5 = (2*s, 2*s), (0, 2*s), (0, 4*s), (2*s, 4*s)
        m1 = (sum(L[c3] ^ L[c2] ^ L[c4] for L in lays) > r//2).astype(int)
        m2 = (sum(L[Y] ^ L[c3] ^ L[c5] for L in lays) > r//2).astype(int)
        return float(1.5*np.mean((1 - 2*m1)*(1 + (1 - 2*m2))))
    v = build(n, 4*s, width, cells, p, eta, r, top)
    out = lambda c: F[sum(v[qq].astype(np.int64) << i for i, qq in enumerate(rd(c)))]
    return chsh(v[X], v[Y], out(A), out(B))


def pred_thermal(s, eta):
    mu = eta**(3**(int(log2(s)) + 1)); return 1.5*mu*(1 + mu)


def pred_site(p, r):
    pe = sum(comb(r, j)*p**j*(1 - p)**(r - j) for j in range((r + 1)//2, r + 1)); q = 1 - 2*pe
    return 1.5*q**3*(1 + q)


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--trials', type=int, default=100000); n = ap.parse_args().trials
    print("thermal start, eta = 0.99 (measured / predicted):")
    for s in (1, 2, 4, 8, 16):
        print(f"  d = {6*s:3d}: S = {run(s, 0.0, 0.99, 1, n):.3f} / {pred_thermal(s, 0.99):.3f}")
    print("site flips after formation, d = 6 and 24, majority over r layers (measured / predicted):")
    for p in (0.02, 0.05, 0.10):
        for r in (1, 3, 5):
            vals = [run(s, p, 1.0, r, n) for s in (1, 4)]
            print(f"  p = {p:.2f}, r = {r}: S = {vals[0]:.3f}, {vals[1]:.3f} / {pred_site(p, r):.3f}")
    print("thermal start, eta = 0.99, r = 1, 3, 5 layers: per-cell majority | per-check majority (idealised decoder):")
    for s in (4, 8):
        pc = [run(s, 0.0, 0.99, r, n) for r in (1, 3, 5)]; ck = [run(s, 0.0, 0.99, r, n, per_check=True) for r in (1, 3, 5)]
        print(f"  d = {6*s:3d}: {', '.join(f'{v:.3f}' for v in pc)} | {', '.join(f'{v:.3f}' for v in ck)}")


if __name__ == "__main__":
    main()
