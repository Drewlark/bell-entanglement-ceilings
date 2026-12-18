"""The quantum price of a Bell trial, in bits of correlation (notes/NOTE_bell_trial_prices.md).

For a pure pair, the CHSH ceiling (notes/NOTE_ceiling_theorem.md) caps every Schmidt weight at 1 - p_min(S),
p_min(S) = (1 - sqrt(2 - S^2/4))/2, so the entanglement entropy is at least h(p_min(S)) and the pair's quantum
mutual information I(A:B) = 2 S(rho_A) is at least 2 h(p_min(S)).

N1. Random pure states in d x d, d = 2, 3, 4: the see-saw CHSH value S and the check 2 S(rho_A) >= 2 h(p_min(S)).
N2. Two-qubit mixed states: the least I(A:B) with S_max(rho) >= S0 (Horodecki formula), against the pure-state price.
N3. Prices per trial: quantum (pure pairs) against the superdeterministic minima I_R, I_C (Hall and Branciard).

Usage: python3 quantum_price.py"""
import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(7)
X = np.array([[0, 1], [1, 0]], complex); Y = np.array([[0, -1j], [1j, 0]]); Z = np.diag([1., -1.]).astype(complex)


def h2(x):
    x = np.clip(x, 1e-300, 1); y = np.clip(1 - x, 1e-300, 1)
    return float(-(x*np.log2(x) + y*np.log2(y))) if 0 < x < 1 else 0.0


def vn(r):
    w = np.linalg.eigvalsh(r); w = w[w > 1e-14]; return float(-(w*np.log2(w)).sum())


def p_min(S):
    return (1 - np.sqrt(max(0.0, 2 - S*S/4)))/2 if S > 2 else 0.0


def sgn(M):
    w, V = np.linalg.eigh((M + M.conj().T)/2); s = np.where(w >= 0, 1.0, -1.0); return (V*s) @ V.conj().T


def seesaw(M, starts=20, iters=60):
    """best CHSH value of the pure state with amplitude matrix M (|psi> = sum M_ij |i>|j>) over +-1 observables;
    <OA x OB> = Tr(M^H OA M OB^T). A lower bound on the maximum."""
    dA, dB = M.shape; MH = M.conj().T
    val = lambda OA, OB: np.trace(MH @ OA @ M @ OB.T).real
    best = -9
    for _ in range(starts):
        A = [sgn(rng.normal(size=(dA, dA)) + 1j*rng.normal(size=(dA, dA))) for _ in range(2)]
        for _ in range(iters):
            B0 = sgn((MH @ (A[0] + A[1]) @ M).T); B1 = sgn((MH @ (A[0] - A[1]) @ M).T)
            A = [sgn(M @ (B0 + B1).T @ MH), sgn(M @ (B0 - B1).T @ MH)]
        best = max(best, val(A[0], B0 + B1) + val(A[1], B0 - B1))
    return best


def n1():
    print("N1. pure states: worst margin 2 S(rho_A) - 2 h(p_min(S)) over random states (bits; must be >= 0)")
    for d in (2, 3, 4):
        worst = 9.0
        for _ in range(300):
            M = rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d)); M /= np.linalg.norm(M)
            S = seesaw(M, starts=6)
            sv = np.linalg.svd(M, compute_uv=False)**2; ent = float(-(sv[sv > 1e-15]*np.log2(sv[sv > 1e-15])).sum())
            worst = min(worst, 2*ent - 2*h2(p_min(S)))
        print(f"  d = {d}: worst margin {worst:+.2e}")
    gap = 0.0
    for p in np.linspace(0.01, 0.5, 12):
        M = np.diag([np.sqrt(1 - p), np.sqrt(p)]).astype(complex)
        S = seesaw(M); gap = max(gap, abs(2*h2(p) - 2*h2(p_min(S))))
    print(f"  two-qubit Schmidt states sqrt(1-p)|00> + sqrt(p)|11>: largest gap to equality {gap:.1e}")


def horodecki(rho):
    P = [X, Y, Z]; T = np.array([[np.trace(rho @ np.kron(a, b)).real for b in P] for a in P])
    m = np.sort(np.linalg.eigvalsh(T.T @ T))[::-1]; return 2*np.sqrt(m[0] + m[1])


def mutual_info(rho):
    R = rho.reshape(2, 2, 2, 2); ra = np.einsum('ijkj->ik', R); rb = np.einsum('ijil->jl', R)
    return vn(ra) + vn(rb) - vn(rho)


def rho_of(x):
    L = np.zeros((4, 4), complex); idx = np.tril_indices(4)
    L[idx] = x[:10] + 1j*np.r_[x[10:16], np.zeros(4)][:10]
    r = L @ L.conj().T; return r/np.trace(r).real


def x_of_pure(vec):
    """Cholesky-type parameters of the pure state |vec><vec| (first column of L), for seeding the search"""
    L = np.zeros((4, 4), complex); L[:, 0] = vec; idx = np.tril_indices(4)
    v = L[idx]; return np.r_[v.real, v.imag[:6]]


def n2(starts=40):
    print("N2. two-qubit mixed states: least I(A:B) (bits) with S_max >= S0, against the pure-state price 2 h(p_min(S0))")
    for S0 in (2.1, 2.2, 2.4, 2.6, 2.8, 2.82):
        cons = [dict(type='ineq', fun=lambda x, S0=S0: horodecki(rho_of(x)) - S0)]
        best = (9.0, None)
        pm = p_min(S0)
        for s in range(starts):
            if s < starts//2:     # seeds near the Schmidt state with the right weight, mixed with noise
                vec = np.zeros(4, complex); vec[0], vec[3] = np.sqrt(1 - pm), np.sqrt(pm)
                x0 = x_of_pure(vec) + 0.05*rng.normal(size=16)
            else:
                x0 = rng.normal(size=16)
            r = minimize(lambda x: mutual_info(rho_of(x)), x0, method='SLSQP', constraints=cons,
                         options=dict(maxiter=500, ftol=1e-10))
            rho = rho_of(r.x)
            if horodecki(rho) >= S0 - 1e-6 and mutual_info(rho) < best[0]: best = (mutual_info(rho), rho)
        Imin, rho = best
        purity = np.trace(rho @ rho).real if rho is not None else float('nan')
        print(f"  S0 = {S0:.2f}: least I = {Imin:.4f} (purity {purity:.4f}); pure-state price {2*h2(p_min(S0)):.4f}")


def n3():
    print("N3. price per trial, bits: quantum pure pair 2 h(p_min) | superdeterministic I_R (unrestricted), I_C (causal)")
    for S in (2.05, 2.1, 2.2, 2.4, 2.6, 2.8, 2*np.sqrt(2)):
        q = 2*h2(p_min(S)); IR = 2 - h2((4 - S)/8) - (4 + S)/8*np.log2(3); IC = 2 - 2*h2(np.sqrt((4 - S)/8))
        print(f"  S = {S:.4f}: quantum {q:.4f} | I_R {IR:.5f} ({q/IR:5.0f}x) | I_C {IC:.5f} ({q/IC:5.0f}x)")


if __name__ == "__main__":
    n1(); n2(); n3()
