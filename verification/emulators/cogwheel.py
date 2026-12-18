"""Cogwheel emulator of the T6 automaton (notes/NOTE_emulators.md, class D, nonlocal readout).

The T6 rule on N sites (bit j of a basis index is site j; one step is the even sites, then the odd sites): a site is
rotated by Ry(a) = [[c, -s], [s, c]] (c, s = cos, sin of a/2) with a = theta if exactly one neighbour is live and
a = phi if both are; missing neighbours at the ends are dead. phi = 0 is the free rule.

Round every eigenphase of the one-step unitary U to a multiple of 2 pi/L, with the best global offset. The rounded
U~ is a permutation on D*L ontic states (each eigenvector becomes one Fourier mode of its own L-cycle). The smallest
L with ||U^t - U~^t|| <= eps for all t <= T (operator norm, so any initial state) is found exactly. The ontic states
project onto eigenvectors of U; their spread in the site basis (participation ratio / D) is the readout's locality.

Usage: python3 cogwheel.py [--N 12]"""
import argparse, time
import numpy as np, scipy.sparse as sp

PI = np.pi


def site_op(N, j, th, ph):
    D = 1 << N; x = np.arange(D, dtype=np.int64)
    n = (((x >> (j-1)) & 1) if j > 0 else 0) + (((x >> (j+1)) & 1) if j < N-1 else 0)
    cs = [(1., 0.), (np.cos(th/2), np.sin(th/2)), (np.cos(ph/2), np.sin(ph/2))]
    c = np.array([q[0] for q in cs])[n]; s = np.array([q[1] for q in cs])[n]; b = (x >> j) & 1
    M = sp.csr_matrix((np.r_[c, np.where(b == 0, s, -s)], (np.r_[x, x ^ (1 << j)], np.r_[x, x])), shape=(D, D))
    M.eliminate_zeros(); return M


def floquet(N, th, ph):
    M = sp.identity(1 << N, format='csr')
    for par in (0, 1):
        for j in range(par, N, 2): M = site_op(N, j, th, ph) @ M
    return M.toarray().astype(complex)


def cayley(U):
    """eigenphases and orthonormal eigenvectors of a unitary via its Hermitian Cayley transform (accurate to ~1e-15)"""
    g = 0.6180339887*PI; V = np.exp(1j*g)*U; n = len(U); I = np.eye(n)
    H = 1j*np.linalg.solve((I+V).T, (I-V).T).T; H = (H + H.conj().T)/2
    h, Q = np.linalg.eigh(H)
    return np.mod(2*np.arctan(h) - g + PI, 2*PI) - PI, Q


def max_rounding_error(ph, L):
    """min over the global offset of max_k |rounding error| on the grid 2 pi/L"""
    cell = 2*PI/L; x = np.sort(np.mod(ph, cell)); gaps = np.r_[np.diff(x), x[0] + cell - x[-1]]
    k = int(np.argmax(gaps)); a = np.mod(x[k] + gaps[k]/2 + cell/2, cell)
    return float(np.abs(np.mod(ph - a + cell/2, cell) - cell/2).max())


def smallest_L(ph, T, eps, scan=2000):
    """smallest L with T * max|err| <= 2 arcsin(eps/2), i.e. ||U^t - U~^t|| <= eps for every t <= T"""
    bound = 2*np.arcsin(eps/2)/T; works = lambda L: max_rounding_error(ph, L) <= bound
    for L in range(1, scan + 1):
        if works(L): return L
    lo, hi = scan, int(np.ceil(PI/bound)) + 1
    while hi - lo > 1:
        mid = (lo + hi)//2
        if works(mid): hi = mid
        else: lo = mid
    assert works(hi) and not works(hi - 1)
    return hi


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--N', type=int, default=12); N = ap.parse_args().N; D = 1 << N
    cases = [(10, 0.1), (100, 0.01), (1000, 0.01), (1000, 0.001)]
    print(f"N = {N}, D = {D}, theta = pi/2. Smallest L for worst-case error eps over T steps (pi T/eps for comparison):")
    for name, ph in (('free T6 (phi = 0)', 0.0), ('interacting, phi = 0.2', 0.2), ('classical, theta = pi', None)):
        t0 = time.time(); U = floquet(N, PI if ph is None else PI/2, 0.0 if ph is None else ph)
        e, Q = cayley(U); P = np.abs(Q)**2; pr = float((1/(P**2).sum(0)).mean()/D)
        Ls = [smallest_L(e, T, eps) for T, eps in cases]
        if ph == 0.0: L_free = Ls[2]
        print(f"  {name:24s}: " + ', '.join(f"T={T}, eps={eps}: L={L}" for (T, eps), L in zip(cases, Ls))
              + f"; eigenvector PR/D = {pr:.3f}  ({time.time() - t0:.0f} s)")
    print("  pi T/eps: " + ', '.join(f"{PI*T/eps:.0f}" for T, eps in cases))
    print(f"  ontic memory, free T6, T = 1000, eps = 0.01: log2(D L) = {np.log2(D*L_free):.1f} bits against {N} qubits")
    print("  (the free rule's spectrum is highly degenerate, so its eigenvector spread depends on the basis chosen inside\n"
          "   degenerate eigenspaces; the interacting rule's does not)")


if __name__ == "__main__":
    main()
