"""Near the classical point: one T6 wall emulated by a cyclic shift (notes/NOTE_emulators.md, class D).

One wall moves on the N + 1 bonds by the brickwork matrix W(theta), theta = pi + 2 pi c/(N + 1). At theta = pi the step
is a permutation of bonds. Near it, the eigenphases of W are matched (order-preserving, free global offset, exact
over all cyclic shifts) to one complete ladder 2 pi m/(N + 1); replacing each eigenphase by its ladder point gives an
exact cyclic shift in the eigenbasis. The horizon is the first step at which the fidelity drops below 0.9:
  operator:  |mean_k exp(i t d_k)|^2           (d_k = residual of level k)
  one wall:  |sum_k |<b0|e_k>|^2 exp(i t d_k)|^2  (a wall starting on the middle bond b0)

Usage: python3 near_pi.py"""
import numpy as np

PI = np.pi


def walk(N, th):
    c, s = np.cos(th/2), np.sin(th/2); n = N + 1; W = np.eye(n)
    for par in (0, 1):
        G = np.eye(n)
        for j in range(par, N, 2): G[j:j+2, j:j+2] = [[c, s], [-s, c]]
        W = G @ W
    return W


def cayley(U):
    g = 0.6180339887*PI; V = np.exp(1j*g)*U; n = len(U); I = np.eye(n)
    H = 1j*np.linalg.solve((I+V).T, (I-V).T).T; H = (H + H.conj().T)/2
    h, Q = np.linalg.eigh(H)
    return np.mod(2*np.arctan(h) - g + PI, 2*PI) - PI, Q


def match_residuals(e, t):
    """best order-preserving matching of sorted phases e to targets t on the circle, free global offset (by FFT)"""
    e = np.sort(np.mod(e, 2*PI)); t = np.sort(np.mod(t, 2*PI)); n = len(e)
    tt = np.r_[t, t + 2*PI]; c1 = np.r_[0, np.cumsum(tt)]; c2 = np.r_[0, np.cumsum(tt**2)]
    s = np.arange(n); St = c1[s+n] - c1[s]; St2 = c2[s+n] - c2[s]
    L = 1 << int(np.ceil(np.log2(3*n))); corr = np.fft.irfft(np.conj(np.fft.rfft(e, L))*np.fft.rfft(tt, L), L)[:n]
    tot = (e**2).sum() + St2 - 2*corr; mean = (e.sum() - St)/n; cost = tot/n - mean**2
    k = int(np.argmin(cost)); r = e - tt[k:k+n]; return r - r.mean()


def horizon(f, tmax=1e12, level=0.9):
    """first t with f(t) < level: log grid, then bisection"""
    ts = np.unique(np.floor(np.logspace(0, np.log10(tmax), 600))); prev = 0
    for t in ts:
        if f(t) < level:
            lo, hi = prev, int(t)
            while hi - lo > 1:
                mid = (lo + hi)//2
                if f(mid) < level: hi = mid
                else: lo = mid
            return int(hi)
        prev = int(t)
    return float('inf')


def run(N, c):
    D = N + 1; ph, V = cayley(walk(N, PI + 2*PI*c/D).astype(complex))
    order = np.argsort(np.mod(ph, 2*PI)); ph, V = ph[order], V[:, order]
    d = match_residuals(ph, 2*PI*np.arange(D)/D)
    w0 = np.abs(V[N//2])**2
    op = horizon(lambda t: abs(np.mean(np.exp(1j*t*d)))**2)
    one = horizon(lambda t: abs(np.sum(w0*np.exp(1j*t*d)))**2)
    return op, one


def main():
    print("one wall near theta = pi: horizon (steps to fidelity 0.9) of the cyclic-shift emulator")
    rows = []
    for c in (2/PI, 0.5):
        for N in (128, 256, 512):
            op, one = run(N, c); rows.append((c, N, one))
            print(f"  c = {c:.4f}, N = {N:4d}: operator {op}, one wall {one}")
    for c in (2/PI, 0.5):
        Ns = np.array([N for cc, N, _ in rows if cc == c]); hs = np.array([h for cc, _, h in rows if cc == c], float)
        print(f"  c = {c:.4f}: fitted exponent of the one-wall horizon in N = {np.polyfit(np.log(Ns), np.log(hs), 1)[0]:.2f}")


if __name__ == "__main__":
    main()
