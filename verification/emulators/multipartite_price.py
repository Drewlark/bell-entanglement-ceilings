"""Multipartite Bell-trial prices (notes/NOTE_bell_trial_prices.md, Section 6).

Superdeterministic price as a rate-distortion function. Coarse-grain the hidden variable to local deterministic
strategies lambda (this does not raise I). Let the settings x be uniform over the support X of the Bell
functional's coefficients, and write the value as B = |X| E[c_x o_x(lambda)]. Then
    I_min(B) = min I(X; Lambda) at fixed expected score
is a rate-distortion function: source uniform on X, reconstruction alphabet = strategies, distortion -|X| c_x
o_x(lambda). Blahut-Arimoto reaches the global minimum. For CHSH this is Hall and Branciard's I_R(S).

Quantum price of a pure n-party state above the biseparable threshold: by Theorem 1 every single-party cut has
lambda_max(rho_i) <= 1 - p_GME(B), so the total correlation is sum_i S(rho_i) >= n h(p_GME(B)) (GHZ: n bits, tight).

Usage: python3 multipartite_price.py"""
import itertools
import numpy as np


def h2(x):
    return 0.0 if x <= 0 or x >= 1 else float(-(x*np.log2(x) + (1 - x)*np.log2(1 - x)))


def coefficients(n, kind):
    """coefficients c_x of A_{x_1} ... A_{x_n} in M_n = 2 K_n or S_n = 2 (K_n + K'_n),
    from K_n + i K'_n = ((1 - i)/2)^(n-1) prod_j (A_0 + i A_1)"""
    w = ((1 - 1j)/2)**(n - 1); out = {}
    for x in itertools.product((0, 1), repeat=n):
        z = w*(1j)**sum(x)
        c = 2*z.real if kind == 'M' else 2*(z.real + z.imag)
        if abs(c) > 1e-12: out[x] = c
    return out


def strategies(n):
    """all local deterministic strategies: outcome bit a_j(x_j) for each party and setting"""
    return np.array(list(itertools.product((0, 1), repeat=2*n))).reshape(-1, n, 2)


def score_matrix(n, kind):
    co = coefficients(n, kind); X = list(co); lam = strategies(n)
    sc = np.zeros((len(X), len(lam)))
    for a, x in enumerate(X):
        bits = lam[:, np.arange(n), list(x)]                       # outcome bits at this setting tuple
        sc[a] = len(X)*co[x]*(-1.0)**bits.sum(1)
    return sc


def ba(sc, beta, iters=3000):
    """Blahut-Arimoto at multiplier beta: returns (expected score B, I in bits)"""
    nx, nl = sc.shape; r = np.full(nl, 1/nl); E = np.exp(beta*(sc - sc.max(1, keepdims=True)))
    for _ in range(iters):
        q = r*E; q /= q.sum(1, keepdims=True); r = q.mean(0)
    B = float((q*sc).sum(1).mean())
    m = q > 0; R = np.broadcast_to(r, q.shape); I = float((q[m]*np.log2(q[m]/R[m])).sum()/nx)
    return B, I


def I_min(sc, target, iters=3000):
    lo, hi = 0.0, 60.0
    for _ in range(45):
        mid = (lo + hi)/2; B, _ = ba(sc, mid, iters)
        if B < target: lo = mid
        else: hi = mid
    return ba(sc, hi, iters)


def I_R(S):
    return 2 - h2((4 - S)/8) - (4 + S)/8*np.log2(3)


def main():
    sc = score_matrix(2, 'M')
    err = max(abs(I_min(sc, S)[1] - I_R(S)) for S in (2.2, 2.5, 2*np.sqrt(2), 3.0, 3.5))
    print(f"1. CHSH: largest difference between Blahut-Arimoto and Hall-Branciard I_R: {err:.1e} bits")
    sc3 = score_matrix(3, 'M')
    err3 = max(abs(I_min(sc3, M)[1] - I_R(M)) for M in (2.5, 3.0, 3.5, 3.999))
    print(f"2. Mermin M3 (4 setting combinations): largest difference from I_R with S -> M3: {err3:.1e} bits; "
          f"I_min(4) -> log2(4/3) = {np.log2(4/3):.4f}")
    print("3./4. price at the quantum maximum and above the biseparable threshold (bits per trial)")
    print(f"  {'inequality':16s} {'|X|':>4s} {'value':>8s} {'quantum n h(p_GME)':>19s} {'superdet. I_min':>16s} {'ratio':>7s}")
    for n, kind in ((2, 'M'), (3, 'M'), (4, 'M'), (5, 'M'), (3, 'S'), (4, 'S')):
        sc = score_matrix(n, kind); nX = sc.shape[0]
        bisep = 2**(n/2) if kind == 'M' else 2**((n + 1)/2)
        qmax = 2**((n + 1)/2) if kind == 'M' else 2**((n + 2)/2)
        for frac in (0.5, 0.9, 1.0):
            B = bisep + frac*(qmax - bisep)
            if frac == 1.0: B = qmax - 1e-9
            p = (1 - np.sqrt(max(0.0, 2 - (B/bisep)**2)))/2
            qp = n*h2(p) if frac < 1 else float(n); _, Isd = I_min(sc, B)
            name = ('CHSH' if n == 2 else f'MABK n={n}') if kind == 'M' else f'Svetlichny n={n}'
            print(f"  {name:16s} {nX:4d} {B:8.4f} {qp:19.4f} {Isd:16.5f} {qp/Isd:7.1f}")


if __name__ == "__main__":
    main()
