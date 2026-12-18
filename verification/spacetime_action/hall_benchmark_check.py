"""Pre-registered Hall (2010/2011) benchmark checks on S^2 (sphere) and S^1 (great circle).

Checks fixed BEFORE running (from Reviewer Claude):
  1. Sphere S^2: Hall's piecewise-constant singlet model costs 0.028035 bits under uniform S^2
     settings. Certified random k x k lower bounds on S^2 MUST stay <= 0.028035 bits as k grows.
  2. Circle S^1: Hall's model restricted to a great circle S^1 costs 0.034936 bits under uniform
     S^1 settings. Certified offset-averaged regular N x N lower bounds on S^1 MUST stay <= 0.034936 bits.

Also compares exact Hall model mutual information on each regular N x N grid against our
certified Csiszar dual lower bound to test whether Hall's 0.034936 bits is tight on S^1.

Usage: python3 hall_benchmark_check.py
"""
import json
import math
import sys
import time
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize_scalar

sys.path.insert(0, str(Path(__file__).resolve().parent))
from random_grid_floor import certified_unrestricted_grid


def D_hall(phi):
    phi = float(abs(phi)) % (2.0 * math.pi)
    if phi > math.pi:
        phi = 2.0 * math.pi - phi
    if phi <= 1e-12 or phi >= math.pi - 1e-12:
        return 0.0
    p = 0.5 * (1.0 - math.cos(phi))
    q = phi / math.pi
    return p * math.log2(p / q) + (1.0 - p) * math.log2((1.0 - p) / (1.0 - q))


def hall_exact_mi_on_s1_grid(xs, ys, n_lam=2048):
    """Exact I(lam : X, Y) of Hall's piecewise-constant model on a finite S^1 grid (xs, ys)."""
    # Hidden variable lam uniform on [0, pi) (antipodal symmetry gives identical result on [0, 2pi))
    lam = (np.arange(n_lam) + 0.5) * (math.pi / n_lam)
    kx, ky = len(xs), len(ys)
    # p(lam | x, y) / p0(lam) for each (x, y)
    # Outcomes: A = sgn(cos(x - lam)), B = -sgn(cos(y - lam)) -> AB = -sgn(cos(x-lam) cos(y-lam))
    sA = np.where(np.cos(xs[:, None] - lam[None, :]) >= 0.0, 1.0, -1.0)  # (kx, n_lam)
    sB = np.where(np.cos(ys[:, None] - lam[None, :]) >= 0.0, 1.0, -1.0)  # (ky, n_lam)
    P_lam_xy = np.empty((kx, ky, n_lam))
    mean_D_ref = 0.0
    for i in range(kx):
        for j in range(ky):
            phi = abs(xs[i] - ys[j]) % (2.0 * math.pi)
            if phi > math.pi:
                phi = 2.0 * math.pi - phi
            mean_D_ref += D_hall(phi) / (kx * ky)
            prod = -(sA[i] * sB[j])  # +1 on S_+, -1 on S_-
            if phi <= 1e-12:
                w = np.ones(n_lam)
            elif phi >= math.pi - 1e-12:
                w = np.ones(n_lam)
            else:
                r_plus = math.pi * (1.0 - math.cos(phi)) / (2.0 * phi)
                r_minus = math.pi * (1.0 + math.cos(phi)) / (2.0 * (math.pi - phi))
                w = np.where(prod > 0, r_plus, r_minus)
            P_lam_xy[i, j] = w / np.sum(w)
    P_lam = P_lam_xy.mean(axis=(0, 1), keepdims=True)
    m = P_lam_xy > 1e-30
    mi = float(np.sum(P_lam_xy[m] * np.log2(P_lam_xy[m] / np.broadcast_to(P_lam, P_lam_xy.shape)[m])) / (kx * ky))
    return mi, mean_D_ref


def random_unit_vectors(rng, k):
    v = rng.normal(size=(k, 3))
    return v / np.linalg.norm(v, axis=1, keepdims=True)


def main():
    t0 = time.time()
    # 1. Exact Hall (2010/2011) benchmarks
    res = minimize_scalar(lambda phi: -D_hall(phi), bounds=(1e-6, math.pi / 2.0), method="bounded")
    hall_cap = float(-res.fun)
    hall_chsh = D_hall(math.pi / 4.0)
    hall_s2, _ = quad(lambda phi: D_hall(phi) * 0.5 * math.sin(phi), 0.0, math.pi, epsabs=1e-13, epsrel=1e-13)
    hall_s1, _ = quad(lambda phi: D_hall(phi) / math.pi, 0.0, math.pi, epsabs=1e-13, epsrel=1e-13)
    print("=== Hall (2010/2011) exact analytic benchmarks ===")
    print(f"  Capacity (worst-case):   {hall_cap:.6f} bits (at phi = {math.degrees(res.x):.3f} deg)")
    print(f"  4-setting CHSH:          {hall_chsh:.6f} bits")
    print(f"  Uniform on S^2 (sphere): {hall_s2:.6f} bits")
    print(f"  Uniform on S^1 (circle): {hall_s1:.6f} bits")

    # 2. Pre-registered Sphere S^2 check: certified random k x k lower bounds vs. 0.028035 bits
    rng = np.random.default_rng(2026)
    print("\n=== Sphere S^2: Certified random k x k lower bounds (must stay <= 0.028035 bits) ===")
    s2_rows = []
    for k, n_grids, iters in ((2, 400, 220), (4, 150, 280), (6, 80, 320), (8, 50, 340), (10, 30, 360), (12, 16, 380)):
        tk = time.time()
        lbs = []
        for _ in range(n_grids):
            ux = random_unit_vectors(rng, k)
            uy = random_unit_vectors(rng, k)
            E = ux @ uy.T  # exact singlet dot product (sign flip is symmetry of CHSH/local polytope)
            lbs.append(certified_unrestricted_grid(E, max_iter=iters))
        lbs = np.array(lbs)
        mean = float(lbs.mean())
        se = float(lbs.std(ddof=1) / math.sqrt(n_grids))
        passed = mean <= hall_s2
        s2_rows.append({"k": k, "n_grids": n_grids, "mean_cert_lb": mean, "se": se, "below_hall_s2": passed})
        print(f"  k={k:2d} (n={n_grids:3d}): mean cert LB = {mean:.6f} +/- {se:.5f} bits  [<= {hall_s2:.6f}: {'PASS' if passed else 'FAIL'}]  ({time.time()-tk:.1f}s)")

    # 3. Pre-registered Circle S^1 check: certified offset-averaged regular N x N lower bounds vs. Hall(G) and 0.034936
    print("\n=== Circle S^1: Certified regular N x N lower bounds vs. Hall(G) (must stay <= 0.034936 bits) ===")
    s1_rows = []
    for Ng, n_off, iters in ((4, 16, 320), (6, 12, 340), (8, 10, 360), (10, 8, 380), (12, 8, 400), (14, 4, 420)):
        tk = time.time()
        offs = (np.arange(n_off) + 0.5) * (math.pi / (Ng * n_off))
        base = np.arange(Ng) * (2.0 * math.pi / Ng)
        lbs, h_mis, h_refs = [], [], []
        for phi in offs:
            xs = base
            ys = base + phi
            E = np.cos(xs[:, None] - ys[None, :])
            lbs.append(certified_unrestricted_grid(E, max_iter=iters))
            h_mi, h_ref = hall_exact_mi_on_s1_grid(xs, ys, n_lam=2048)
            h_mis.append(h_mi)
            h_refs.append(h_ref)
        m_lb = float(np.mean(lbs))
        m_hall = float(np.mean(h_mis))
        m_ref = float(np.mean(h_refs))
        passed = m_lb <= hall_s1 and m_lb <= m_hall + 1e-4
        s1_rows.append({
            "N": Ng,
            "n_offsets": n_off,
            "mean_cert_lb": m_lb,
            "mean_hall_exact_mi": m_hall,
            "mean_hall_D_ref": m_ref,
            "ratio_lb_to_hall": m_lb / m_hall,
            "below_hall_s1": passed,
        })
        print(f"  N={Ng:2d} (offs={n_off:2d}): cert LB = {m_lb:.6f} | Hall(G) = {m_hall:.6f} (ratio {m_lb/m_hall:.4f}) | ref = {m_ref:.6f}  [{'PASS' if passed else 'FAIL'}]  ({time.time()-tk:.1f}s)")

    if "--save" in sys.argv:
        out = {
            "hall_analytic": {
                "capacity": hall_cap,
                "phi_cap_deg": float(math.degrees(res.x)),
                "chsh": hall_chsh,
                "uniform_S2": float(hall_s2),
                "uniform_S1": float(hall_s1),
            },
            "sphere_S2_random_grids": s2_rows,
            "circle_S1_regular_grids": s1_rows,
        }
        out_path = Path(__file__).resolve().parent / "hall_benchmark_check.json"
        with open(out_path, "w") as fp:
            json.dump(out, fp, indent=2)
        print(f"\nSaved {out_path} in {time.time() - t0:.1f} s.")
    else:
        print(f"\nDone in {time.time() - t0:.1f} s.")


if __name__ == "__main__":
    main()
