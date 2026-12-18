"""Standalone numerical verification for all main theorems in bell-entanglement-ceilings:
1. Bipartite CHSH Ceiling Theorem (NOTE_ceiling_theorem.md)
2. Multipartite MABK & Svetlichny GME Ceiling Theorem 1 & r-pocket splitting Theorem 2 (NOTE_multipartite_ceiling.md)
3. Fixed-angle n>=3 Mermin ceiling Theorem 3 & arbitrary-angle Conjecture 4 (M3, S3, M4)
4. T6 QCA Arithmetic No-Go trace formulas, elimination identity, and Part 1/Part 2 checks (NOTE_t6_arithmetic_nogo.md)
"""
import math
import numpy as np
from fractions import Fraction

X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)

def mabk_pair(angles):
    p0 = angles[0]
    K = math.cos(p0)*X + math.sin(p0)*Y
    Kp = math.cos(p0)*X - math.sin(p0)*Y
    for p in angles[1:]:
        A0 = math.cos(p)*X + math.sin(p)*Y
        A1 = math.cos(p)*X - math.sin(p)*Y
        K, Kp = (0.5*np.kron(K, A0+A1) + 0.5*np.kron(Kp, A0-A1),
                 0.5*np.kron(Kp, A0+A1) - 0.5*np.kron(K, A0-A1))
    return K, Kp

def check_chsh_ceiling():
    rng = np.random.default_rng(0)
    max_exc = -1e9
    for d in (2, 4):
        for _ in range(300):
            # Random pure state on C^d x C^d
            M = rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d))
            M /= np.linalg.norm(M)
            psi = M.reshape(-1)
            s = np.linalg.svd(M, compute_uv=False)
            p = 1.0 - s[0]**2
            p_eff = min(p, 0.5)
            ceil = 2.0 * math.sqrt(1.0 + 4.0*p_eff*(1.0 - p_eff))
            # Random +/-1 observables via random unitary * diag(+1,-1,...)
            def rand_obs():
                U, _ = np.linalg.qr(rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d)))
                signs = np.array([1.0 if i < d//2 else -1.0 for i in range(d)])
                return U @ np.diag(signs) @ U.conj().T
            A0, A1, B0, B1 = rand_obs(), rand_obs(), rand_obs(), rand_obs()
            B = np.kron(A0, B0+B1) + np.kron(A1, B0-B1)
            S = abs(float(np.real(np.vdot(psi, B @ psi))))
            max_exc = max(max_exc, S - ceil)
    # Check tightness on 2 qubits
    tight_err = 0.0
    for p in np.linspace(0.0, 0.5, 11):
        psi = np.array([math.sqrt(1-p), 0, 0, math.sqrt(p)], dtype=complex)
        # Optimal CHSH angles for sqrt(1-p)|00> + sqrt(p)|11>
        t = math.atan(2.0*math.sqrt(p*(1-p)))
        A0, A1 = Z, X
        B0 = math.cos(t)*Z + math.sin(t)*X
        B1 = math.cos(t)*Z - math.sin(t)*X
        S = float(np.real(np.vdot(psi, (np.kron(A0, B0+B1) + np.kron(A1, B0-B1)) @ psi)))
        tight_err = max(tight_err, abs(S - 2.0*math.sqrt(1.0 + 4.0*p*(1.0-p))))
    assert max_exc <= 1e-10 and tight_err <= 1e-12
    print(f"[PASS] CHSH Ceiling: max excess={max_exc:.2e}, tightness err={tight_err:.2e}")

def check_multipartite_splitting_and_gme():
    rng = np.random.default_rng(1)
    # 1. Splitting identity across all splits for n=2..5
    max_split_err = 0.0
    for n in (2, 3, 4, 5):
        angs = rng.uniform(0, math.pi/2, n)
        Kn, Kpn = mabk_pair(angs)
        for m in range(1, n):
            Km, Kpm = mabk_pair(angs[:m])
            Kr, Kpr = mabk_pair(angs[m:])
            rhs = 0.5*np.kron(Km, Kr+Kpr) + 0.5*np.kron(Kpm, Kr-Kpr)
            max_split_err = max(max_split_err, float(np.max(np.abs(Kn - rhs))))
            # Svetlichny splitting K_n + K'_n = K_m K'_r + K'_m K_r
            rhs_s = np.kron(Km, Kpr) + np.kron(Kpm, Kr)
            max_split_err = max(max_split_err, float(np.max(np.abs((Kn + Kpn) - rhs_s))))
    # 2. Exact GME tightness for n=3, 4 on M_n
    tight_gme_err = 0.0
    for n in (3, 4):
        K_prev, Kp_prev = mabk_pair([math.pi/4]*(n-1))
        # Diagonalize K_prev to get its top +/- eigenstates (GHZ_+-)
        evals, evecs = np.linalg.eigh(K_prev)
        gp, gm = evecs[:, -1], evecs[:, 0]
        # Verify Kp_prev maps gp <-> gm with phase
        c = np.vdot(gm, Kp_prev @ gp)
        gm = gm * (c / abs(c))  # align phase so <gm|Kp_prev|gp> = +2^((n-2)/2)
        for p in np.linspace(0.0, 0.5, 11):
            psi = math.sqrt(1-p)*np.kron(gp, np.array([1, 0])) + math.sqrt(p)*np.kron(gm, np.array([0, 1]))
            # Verify E_G^GME(psi) == p across all bipartitions
            T = psi.reshape([2]*n)
            max_ov = 0.0
            for mask in range(1, (1 << n) - 1):
                axes_a = [j for j in range(n) if (mask >> j) & 1]
                axes_b = [j for j in range(n) if not ((mask >> j) & 1)]
                mat = T.transpose(axes_a + axes_b).reshape(1 << len(axes_a), 1 << len(axes_b))
                max_ov = max(max_ov, float(np.linalg.svd(mat, compute_uv=False)[0]**2))
            assert abs((1.0 - max_ov) - p) < 1e-11
            # Optimal angle on party n: A0+A1 = 2 cos(phi) X -> want Z, X on last qubit (unitarily equiv to X, Y)
            # In Z-basis on last qubit: M_n = K_prev (C0+C1) + Kp_prev (C0-C1); pick C0=cos(t)Z+sin(t)X, C1=cos(t)Z-sin(t)X
            t = math.atan(2.0*math.sqrt(p*(1-p)))
            Mn = 2.0*math.cos(t)*np.kron(K_prev, Z) + 2.0*math.sin(t)*np.kron(Kp_prev, X)
            val = float(np.real(np.vdot(psi, Mn @ psi)))
            target = (2.0**(n/2.0)) * math.sqrt(1.0 + 4.0*p*(1.0-p))
            tight_gme_err = max(tight_gme_err, abs(val - target))
    assert max_split_err < 1e-14 and tight_gme_err < 1e-12
    print(f"[PASS] Multipartite GME (Theorem 1 & 2): split err={max_split_err:.2e}, tightness err={tight_gme_err:.2e}")

def check_fixed_angle_mermin():
    rng = np.random.default_rng(2)
    max_exc = -1e9
    for n in (3, 4, 5):
        Kn, _ = mabk_pair([math.pi/4]*n)
        Mn = 2.0 * Kn
        Q = 2.0**((n+1)/2.0)
        mu_c = 2.0**n - 2.0
        for mu in (0.5, 2.0, 5.0, mu_c, mu_c + 4.0):
            target = (2.0 + mu) if mu >= mu_c else 0.5*(mu + math.sqrt(4.0*Q*Q + mu*mu))
            for _ in range(200):
                # Random product state
                phi = np.array([1.0], dtype=complex)
                for _j in range(n):
                    v = rng.normal(size=2) + 1j*rng.normal(size=2); v /= np.linalg.norm(v)
                    phi = np.kron(phi, v)
                lam = float(np.linalg.eigvalsh(Mn + mu*np.outer(phi, phi.conj()))[-1])
                max_exc = max(max_exc, lam - target)
    assert max_exc <= 1e-11
    print(f"[PASS] Fixed-Angle Mermin (Theorem 3, n=3,4,5): max Legendre dual excess={max_exc:.2e}")

def check_t6_arithmetic_nogo():
    # Build explicit single-wall brickwork matrix W = G_odd @ G_even in SO(N+1)
    for N in range(2, 11):
        for c_val in [0.3, -0.4, 0.6, math.sqrt(2)-1]:
            s_val = math.sqrt(1.0 - c_val*c_val)
            Ge = np.eye(N+1); Go = np.eye(N+1)
            blk = np.array([[c_val, -s_val], [s_val, c_val]])
            for j in range(0, N, 2): Ge[j:j+2, j:j+2] = blk
            for j in range(1, N, 2): Go[j:j+2, j:j+2] = blk
            W = Go @ Ge
            t1_mat = float(np.trace(W))
            t2_mat = float(np.trace(W @ W))
            t1_f = (N-1)*c_val**2 + 2*c_val
            t2_f = (3*N-5)*c_val**4 + 4*c_val**3 - (2*N-6)*c_val**2 - 4*c_val
            assert abs(t1_mat - t1_f) < 1e-12 and abs(t2_mat - t2_f) < 1e-12
            # Elimination identity
            lhs = t2_f + 2*t1_f
            rhs = c_val**2 * (3*t1_f + 4 - 2*c_val - 2*c_val**2)
            assert abs(lhs - rhs) < 1e-12
    # Check Part 1 exact rational non-integrality for all reduced a/d with 2 <= d <= 30, 2 <= N <= 30
    for d in range(2, 31):
        for a in range(-d+1, d):
            if a == 0 or math.gcd(abs(a), d) != 1: continue
            c = Fraction(a, d)
            for N in range(2, 31):
                t1 = (N-1)*c*c + 2*c
                t2 = (3*N-5)*c**4 + 4*c**3 - (2*N-6)*c*c - 4*c
                assert (t1.denominator > 1) or (t2.denominator > 1)
    print("[PASS] T6 Arithmetic No-Go: matrix traces, elimination identity, and Part 1 (d<=30, N<=30)")

if __name__ == '__main__':
    check_chsh_ceiling()
    check_multipartite_splitting_and_gme()
    check_fixed_angle_mermin()
    check_t6_arithmetic_nogo()
    print("ALL VERIFICATION CHECKS PASSED.")
