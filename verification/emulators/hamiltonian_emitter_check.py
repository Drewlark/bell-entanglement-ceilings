"""Second reversible dynamics check (Reviewer Claude's universality test):
1D Symplectic Hamiltonian Coupled-Rotor Lattice (classical XY chain, Störmer-Verlet).

Hamiltonian:
    H = sum_i (p_i^2 / 2) - sum_i cos(theta_{i+1} - theta_i)   (periodic ring of L rotors)
Integrator: exact time-reversible, symplectic leapfrog (Störmer-Verlet, dt = 0.25):
  - Strictly local, continuous phase space (theta_i in S^1, p_i in R),
  - Exact time-reversal symmetry: (theta, p) -> (theta, -p) reverses the trajectory to ~1e-13!
  - Conserves total energy (symplectic shadow H) and EXACT total angular momentum sum_i p_i!
  - Chaotic at energy density e ~ 0.5-2.0, near-integrable/frozen (harmonic spin waves) at e << 1.

Tests the exact same three-way split as 2D Q2R:
  1. Single-universe (within-run, W_run = 256) calibrated local-energy MI across temperatures
     T in {0.03 (low-T ordered/near-harmonic), 0.25, 0.70, 1.50 (hot chaotic)}, using the
     autocorrelation-preserving cross-universe null (A[u] vs B[(u+1)%Nu]).
  2. Emitter size L in {16, 32, 64, 128} vs fixed calibration window W_run = 256 for a centered
     k = 1 energy dipole (testing whether fast modes scramble, slow modes calibrate away, and
     intermediate modes show up only as a visible transient shared drift removed by high-pass!).
  3. Back-propagated Tsirelson start through the chaotic Hamiltonian emitter (T = 1.0, L = 32):
     measure tolerated initial-slice phase perturbation delta_theta_*(t_emit) vs t_emit, checking
     for exponential Lyapunov decay delta_theta_*(t) ~ exp(-lambda * t) (continuous-state analogue
     of Q2R's inverse light-cone volume law).

Usage: python3 hamiltonian_emitter_check.py
"""
import math
import time
import numpy as np


def verlet_step(th, p, dt=0.25, steps=1):
    """Exact symplectic, time-reversible Störmer-Verlet steps for H = sum p^2/2 - sum cos(th_{i+1}-th_i)."""
    # Force F_i = -dV/dth_i = sin(th_{i+1} - th_i) - sin(th_i - th_{i-1})
    for _ in range(steps):
        d = np.roll(th, -1, axis=1) - th
        f = np.sin(d) - np.roll(np.sin(d), 1, axis=1)
        p = p + 0.5 * dt * f
        th = (th + dt * p) % (2.0 * math.pi)
        d = np.roll(th, -1, axis=1) - th
        f = np.sin(d) - np.roll(np.sin(d), 1, axis=1)
        p = p + 0.5 * dt * f
    return th, p


def local_energy(th, p, idx, w=4):
    """Local energy density on sites [idx : idx + w]."""
    L = th.shape[1]
    js = (np.arange(w) + idx) % L
    ke = 0.5 * (p[:, js] ** 2).sum(axis=1)
    pe = -(np.cos(th[:, (js + 1) % L] - th[:, js])).sum(axis=1)
    return ke + pe


def h2(x):
    return 0.0 if x <= 0.0 or x >= 1.0 else -(x * math.log2(x) + (1.0 - x) * math.log2(1.0 - x))


def binary_mi(a, b):
    n = len(a)
    c = np.bincount(2 * a.astype(np.int64) + b.astype(np.int64), minlength=4).astype(np.float64)
    p = c / n
    pa = np.array([p[0] + p[1], p[2] + p[3]])
    pb = np.array([p[0] + p[2], p[1] + p[3]])
    mi = 0.0
    for i in (0, 1):
        for j in (0, 1):
            pij = p[2 * i + j]
            if pij > 0 and pa[i] > 0 and pb[j] > 0:
                mi += pij * math.log2(pij / (pa[i] * pb[j]))
    return mi


def run_test1_within_run_temp():
    """Single-universe within-run calibrated MI across T = 0.03 (low-T ordered) to T = 1.50 (chaotic)."""
    L, Nu, W = 32, 100, 256
    dt = 0.25
    stride = 4  # 1 physical time unit per emission sample
    rng = np.random.default_rng(2026)
    Ts = [0.03, 0.25, 0.70, 1.50]
    rows = []

    for T in Ts:
        # Equal-mean hot-spot swap: swap hot (1.8 T) and cold (0.2 T) 4-site patches at 0:4 and 16:20
        theta = rng.integers(0, 2, size=Nu)
        m0 = theta == 0; m1 = ~m0
        sigA = np.full((Nu, L), math.sqrt(T))
        sigB = np.full((Nu, L), math.sqrt(T))
        s_hi, s_lo = math.sqrt(1.8 * T), math.sqrt(0.2 * T)
        sigA[m0, 0:4] = s_hi; sigA[m0, 16:20] = s_lo
        sigA[m1, 0:4] = s_lo; sigA[m1, 16:20] = s_hi
        sigB[m0, 0:4] = s_hi; sigB[m0, 16:20] = s_lo
        sigB[m1, 0:4] = s_lo; sigB[m1, 16:20] = s_hi

        # Start ordered in angle (small thermal angle spread) + thermal momenta (zero total momentum per emitter)
        thA = (rng.normal(0.0, np.minimum(1.0, 0.5 * sigA))) % (2.0 * math.pi)
        thB = (rng.normal(0.0, np.minimum(1.0, 0.5 * sigB))) % (2.0 * math.pi)
        pA = rng.normal(0.0, sigA); pA -= pA.mean(axis=1, keepdims=True)
        pB = rng.normal(0.0, sigB); pB -= pB.mean(axis=1, keepdims=True)

        # Verify exact time reversibility on first 4 universes
        th_f, p_f = verlet_step(thA[:4].copy(), pA[:4].copy(), dt=dt, steps=20)
        th_b, p_b = verlet_step(th_f, -p_f, dt=dt, steps=20)
        rev_err = float(np.max(np.abs(((th_b - thA[:4] + math.pi) % (2 * math.pi)) - math.pi)))
        assert rev_err < 1e-11, f"Reversibility failed: {rev_err}"

        # Burn in 128 time units, then record W = 256 samples
        thA, pA = verlet_step(thA, pA, dt=dt, steps=128 * stride)
        thB, pB = verlet_step(thB, pB, dt=dt, steps=128 * stride)
        EA = np.empty((Nu, W)); EB = np.empty((Nu, W))
        for k in range(W):
            EA[:, k] = local_energy(thA, pA, 0, w=4)
            EB[:, k] = local_energy(thB, pB, 0, w=4)
            thA, pA = verlet_step(thA, pA, dt=dt, steps=stride)
            thB, pB = verlet_step(thB, pB, dt=dt, steps=stride)

        XA = np.empty((Nu, W), dtype=np.uint8); XB = np.empty((Nu, W), dtype=np.uint8)
        for u in range(Nu):
            XA[u] = (EA[u] > np.median(EA[u])).astype(np.uint8)
            XB[u] = (EB[u] > np.median(EB[u])).astype(np.uint8)
        same_mi, cross_mi, rs = [], [], []
        for u in range(Nu):
            v = (u + 1) % Nu
            same_mi.append(binary_mi(XA[u], XB[u]))
            cross_mi.append(binary_mi(XA[u], XB[v]))
            rs.append(float(np.mean((2.0 * XA[u] - 1.0) * (2.0 * XB[u] - 1.0))))
        diff = np.array(same_mi) - np.array(cross_mi)
        rows.append({
            "T": T,
            "I_same": float(np.mean(same_mi)),
            "I_cross": float(np.mean(cross_mi)),
            "I_excess": float(np.mean(diff)),
            "I_excess_se": float(np.std(diff, ddof=1) / math.sqrt(Nu)),
            "r_same": float(np.mean(rs)),
            "r_se": float(np.std(rs, ddof=1) / math.sqrt(Nu)),
        })
    return rows


def run_test2_size_vs_window():
    """Sweep rotor chain size L in {16, 32, 64, 128} vs fixed window W = 256 (centered k = 1 dipole, T_hi=1.6, T_lo=0.4)."""
    Nu, W, dt, stride = 80, 256, 0.25, 4
    rng = np.random.default_rng(777)
    rows = []
    for L in (16, 32, 64, 128):
        half = L // 2; y0 = max(0, L // 4 - 2)
        theta = rng.integers(0, 2, size=Nu); m0 = theta == 0; m1 = ~m0
        sigA = np.empty((Nu, L)); sigB = np.empty((Nu, L))
        s_hi, s_lo = math.sqrt(1.6), math.sqrt(0.4)
        sigA[m0, :half] = s_hi; sigA[m0, half:] = s_lo; sigA[m1, :half] = s_lo; sigA[m1, half:] = s_hi
        sigB[m0, :half] = s_hi; sigB[m0, half:] = s_lo; sigB[m1, :half] = s_lo; sigB[m1, half:] = s_hi
        thA = rng.uniform(0, 2 * math.pi, size=(Nu, L))
        thB = rng.uniform(0, 2 * math.pi, size=(Nu, L))
        pA = rng.normal(0.0, sigA); pA -= pA.mean(axis=1, keepdims=True)
        pB = rng.normal(0.0, sigB); pB -= pB.mean(axis=1, keepdims=True)

        EA0 = np.empty((Nu, W)); EB0 = np.empty((Nu, W))
        EA1 = np.empty((Nu, W)); EB1 = np.empty((Nu, W))
        dip = np.empty(2 * W)
        for k in range(2 * W):
            la = local_energy(thA, pA, y0, w=4); lb = local_energy(thB, pB, y0, w=4)
            dip[k] = 0.5 * ((la[m0].mean() - la[m1].mean()) + (lb[m0].mean() - lb[m1].mean()))
            if k < W:
                EA0[:, k] = la; EB0[:, k] = lb
            else:
                EA1[:, k - W] = la; EB1[:, k - W] = lb
            thA, pA = verlet_step(thA, pA, dt=dt, steps=stride)
            thB, pB = verlet_step(thB, pB, dt=dt, steps=stride)

        below = np.where(dip <= dip[0] / math.e)[0]
        tau = int(below[0]) if len(below) > 0 else 2 * W

        def eval_w(A, B):
            rs, rhp = [], []
            for u in range(Nu):
                sa = np.where(A[u] > np.median(A[u]), 1.0, -1.0)
                sb = np.where(B[u] > np.median(B[u]), 1.0, -1.0)
                rs.append(float(np.mean(sa * sb)))
                da = np.where(np.diff(A[u]) > 0.0, 1.0, -1.0)
                db = np.where(np.diff(B[u]) > 0.0, 1.0, -1.0)
                rhp.append(float(np.mean(da * db)))
            rm = float(np.mean(rs)); rse = float(np.std(rs, ddof=1) / math.sqrt(Nu))
            return rm, rse, 1.0 - h2(0.5 * (1.0 + abs(rm))), float(np.mean(rhp))

        r0, s0, i0, h0 = eval_w(EA0, EB0)
        r1, s1, i1, h1 = eval_w(EA1, EB1)
        rows.append((L, tau, r0, s0, i0, h0, r1, s1, i1))
    return rows


def run_test3_lyapunov_backprop():
    """Back-propagated Tsirelson trial through chaotic Hamiltonian emitters (L=32, T=1.0):
    Plant (X, A) into sign(p_0), sign(p_1) of Emitter A and (Y, B) into sign(p_0), sign(p_1) of Emitter B,
    pull back t_emit time units via exact time-reversal, add Gaussian phase perturbation sigma_th to ALL sites,
    evolve forward t_emit, and find sigma_*(t_emit) where S crosses 2.1!"""
    L, N, dt, stride = 32, 1600, 0.25, 4
    rng = np.random.default_rng(999)
    thA = rng.uniform(0, 2 * math.pi, size=(N, L))
    thB = rng.uniform(0, 2 * math.pi, size=(N, L))
    pA = rng.normal(0.0, 1.0, size=(N, L))
    pB = rng.normal(0.0, 1.0, size=(N, L))
    thA, pA = verlet_step(thA, pA, dt=dt, steps=20 * stride)
    thB, pB = verlet_step(thB, pB, dt=dt, steps=20 * stride)

    # Plant Tsirelson table into sign(p[:, 0]) and sign(p[:, 1]) (keeping |p| >= 0.4 so zero-crossing is clean)
    X0 = rng.integers(0, 2, size=N); Y0 = rng.integers(0, 2, size=N); A0 = rng.integers(0, 2, size=N)
    win = (rng.random(N) < (2.0 + math.sqrt(2.0)) / 4.0).astype(int)
    B0 = A0 ^ (X0 & Y0) ^ (1 - win)

    def chsh(X, Y, A, B):
        pr = 1.0 - 2.0 * (A ^ B)
        return float(pr[(X == 0) & (Y == 0)].mean() + pr[(X == 0) & (Y == 1)].mean()
                     + pr[(X == 1) & (Y == 0)].mean() - pr[(X == 1) & (Y == 1)].mean())

    S_planted = chsh(X0, Y0, A0, B0)
    pA[:, 0] = np.where(X0 == 1, 1.0, -1.0) * np.maximum(np.abs(pA[:, 0]), 0.5)
    pA[:, 1] = np.where(A0 == 1, 1.0, -1.0) * np.maximum(np.abs(pA[:, 1]), 0.5)
    pB[:, 0] = np.where(Y0 == 1, 1.0, -1.0) * np.maximum(np.abs(pB[:, 0]), 0.5)
    pB[:, 1] = np.where(B0 == 1, 1.0, -1.0) * np.maximum(np.abs(pB[:, 1]), 0.5)

    # Fixed Gaussian noise directions for smooth bisection in log10(sigma)
    zA = rng.normal(size=(N, L)); zB = rng.normal(size=(N, L))
    rows = []
    for te in (0, 2, 5, 10, 15, 20, 25):
        # Pull back te time units via exact time-reversal: flip p -> evolve -> flip p
        thA0, pA0 = verlet_step(thA.copy(), -pA.copy(), dt=dt, steps=te * stride); pA0 = -pA0
        thB0, pB0 = verlet_step(thB.copy(), -pB.copy(), dt=dt, steps=te * stride); pB0 = -pB0
        # Verify exact recovery at sigma = 0
        fA_th, fA_p = verlet_step(thA0.copy(), pA0.copy(), dt=dt, steps=te * stride)
        fB_th, fB_p = verlet_step(thB0.copy(), pB0.copy(), dt=dt, steps=te * stride)
        S0 = chsh((fA_p[:, 0] > 0).astype(int), (fB_p[:, 0] > 0).astype(int),
                  (fA_p[:, 1] > 0).astype(int), (fB_p[:, 1] > 0).astype(int))
        assert abs(S0 - S_planted) < 1e-12

        # Bisection on log10(sigma_th) in [-10, 0]
        lo, hi = -10.0, 0.0
        for _ in range(18):
            mid = 0.5 * (lo + hi)
            sig = 10.0 ** mid
            fA_th, fA_p = verlet_step((thA0 + sig * zA) % (2 * math.pi), pA0.copy(), dt=dt, steps=te * stride)
            fB_th, fB_p = verlet_step((thB0 + sig * zB) % (2 * math.pi), pB0.copy(), dt=dt, steps=te * stride)
            Sm = chsh((fA_p[:, 0] > 0).astype(int), (fB_p[:, 0] > 0).astype(int),
                      (fA_p[:, 1] > 0).astype(int), (fB_p[:, 1] > 0).astype(int))
            if Sm >= 2.1:
                lo = mid
            else:
                hi = mid
        sig_star = 10.0 ** (0.5 * (lo + hi))
        rows.append((te, sig_star))
    return S_planted, rows


def main():
    t0 = time.time()
    print("=== 1. Symplectic XY rotor chain: within-run calibrated MI across T = 0.03..1.50 (W=256, Nu=100) ===")
    t1 = run_test1_within_run_temp()
    print(f"  {'T':>5s} | {'I_same':>7s} | {'I_cross':>7s} | {'I_excess':>15s} | {'r_same':>15s}")
    for r in t1:
        print(f"  {r['T']:5.2f} | {r['I_same']:7.4f} | {r['I_cross']:7.4f} | {r['I_excess']:+.4f}+/-{r['I_excess_se']:.4f} | {r['r_same']:+.4f}+/-{r['r_se']:.4f}")

    print("\n=== 2. Symplectic XY rotor chain: size L vs calibration window W = 256 (centered k=1 dipole, Nu=80) ===")
    t2 = run_test2_size_vs_window()
    print(f"  {'L':>3s} | {'tau':>4s} | {'[0,256) r_same':>16s} | {'I_drift':>8s} | {'HP r':>7s} | {'[256,512) r_same':>16s} | {'I_drift':>8s}")
    for L, tau, r0, s0, i0, h0, r1, s1, i1 in t2:
        print(f"  {L:3d} | {tau:4d} | {r0:+.4f}+/-{s0:.4f} | {i0:8.5f} | {h0:+7.4f} | {r1:+.4f}+/-{s1:.4f} | {i1:8.5f}")

    print("\n=== 3. Back-propagated Tsirelson trial through chaotic Hamiltonian emitter (L=32, T=1.0) ===")
    S_pl, t3 = run_test3_lyapunov_backprop()
    print(f"  Planted S = {S_pl:.4f}")
    for te, sig in t3:
        print(f"  t_emit = {te:2d}: tolerated phase perturbation sigma_*(t) = {sig:.3e} rad")
    # Fit exponential Lyapunov rate lambda on te = 5..25
    xs = np.array([r[0] for r in t3 if r[0] >= 5], float)
    ys = np.log(np.array([r[1] for r in t3 if r[0] >= 5], float))
    slope, _ = np.polyfit(xs, ys, 1)
    print(f"  Fitted Lyapunov decay (t=5..25): sigma_*(t) ~ exp({slope:.3f} * t)  (lambda_eff = {-slope:.3f} / time unit)")
    print(f"\nDone in {time.time() - t0:.1f} s.")


if __name__ == "__main__":
    main()
