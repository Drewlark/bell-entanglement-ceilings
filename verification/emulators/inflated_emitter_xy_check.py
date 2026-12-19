"""Second Reversible Dynamics Check: Inflated Baxter-Wu Patch -> Continuous Symplectic 2D XY Emitters.

Replicates the integrated inflation -> chaotic emitter -> readout experiment of inflated_emitter_bell.py
on an independent reversible dynamics:
  - Continuous-time, continuous-state 2D classical Hamiltonian XY rotor lattice:
        H = sum_i (1/2) p_i^2 + sum_<i,j> (1 - cos(theta_i - theta_j))
    integrated by exact time-reversible Störmer-Verlet (symplectic leapfrog, dt = 0.12).
  - Reuses the exact same 16 pre-inflation 36x36 Baxter-Wu patches at T = 1.05 T_c
    (g = 2 strictly disjoint triangles, M = 324 trials/universe, H_patch/M = 2.694 bits/trial).

Includes both the primary endpoint single-source readout and the post-hoc diagnostics for the cold-XY
conserved-momentum zero-mode drift (mid-window sample, pinned P_tot = 0, aged burn-in, high-pass diff).

Usage:
    python3 verification/emulators/inflated_emitter_xy_check.py
    python3 verification/emulators/inflated_emitter_xy_check.py --save out.json
"""
import argparse
import json
import math
import sys
import time
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inflated_emitter_bell import (
    TC_BW,
    sample_baxter_wu,
    extract_triangles,
    single_universe_bell_stats,
    calibrate_per_wing,
    i_min_f14,
)


def xy_force(th):
    return (
        -np.sin(th - np.roll(th, -1, axis=-1))
        - np.sin(th - np.roll(th, 1, axis=-1))
        - np.sin(th - np.roll(th, -1, axis=-2))
        - np.sin(th - np.roll(th, 1, axis=-2))
    )


def xy_verlet_steps(th, p, n_steps, dt=0.12):
    th = th.copy()
    p = p.copy()
    if n_steps == 0:
        return th, p
    f = xy_force(th)
    p += 0.5 * dt * f
    for step in range(n_steps):
        th += dt * p
        f = xy_force(th)
        if step < n_steps - 1:
            p += dt * f
        else:
            p += 0.5 * dt * f
    return th, p


def xy_local_energy_field(th, p):
    pot = 0.5 * (
        (1.0 - np.cos(th - np.roll(th, -1, axis=-1)))
        + (1.0 - np.cos(th - np.roll(th, 1, axis=-1)))
        + (1.0 - np.cos(th - np.roll(th, -1, axis=-2)))
        + (1.0 - np.cos(th - np.roll(th, 1, axis=-2)))
    )
    return 0.5 * p * p + pot


def run_isolated_xy_model(X_p, Y_p, L_p, f, mode, steps_eval, W_cal, dt, rng):
    U, M = X_p.shape
    N = U * M
    Xf = X_p.reshape(N).astype(np.float64)
    Yf = Y_p.reshape(N).astype(np.float64)

    def init_wing(Pf):
        if mode == "spin_hot":
            base = np.where(Pf > 0, 0.0, math.pi)[:, None, None]
            th = base + rng.normal(0.0, 0.80, size=(N, f, f))
            p = rng.normal(0.0, math.sqrt(2.0), size=(N, f, f))
        elif mode == "spin_cold":
            base = np.where(Pf > 0, 0.0, math.pi)[:, None, None]
            th = base + rng.normal(0.0, 0.35, size=(N, f, f))
            p = rng.normal(0.0, math.sqrt(0.25), size=(N, f, f))
        elif mode == "energy_hot":
            th = rng.uniform(-math.pi, math.pi, size=(N, f, f))
            std_p = np.where(Pf > 0, math.sqrt(3.0), math.sqrt(1.2))[:, None, None]
            p = rng.normal(0.0, 1.0, size=(N, f, f)) * std_p
        else:
            raise ValueError(mode)
        return th, p

    thX, pX = init_wing(Xf)
    thY, pY = init_wing(Yf)

    def read_obs(th, p, full=False):
        if mode.startswith("spin"):
            c = np.cos(th)
            return c.mean(axis=(1, 2)) if full else c[:, :4, :4].mean(axis=(1, 2))
        ef = xy_local_energy_field(th, p)
        return ef.mean(axis=(1, 2)) if full else ef[:, :4, :4].mean(axis=(1, 2))

    E0 = float(xy_local_energy_field(thX[:32], pX[:32]).mean())
    steps_sorted = sorted(steps_eval)
    t_cur = 0
    rows = []
    for st in steps_sorted:
        if st > t_cur:
            thX, pX = xy_verlet_steps(thX, pX, st - t_cur, dt=dt)
            thY, pY = xy_verlet_steps(thY, pY, st - t_cur, dt=dt)
            t_cur = st
        rX_loc = read_obs(thX, pX, full=False).reshape(U, M)
        rY_loc = read_obs(thY, pY, full=False).reshape(U, M)
        st_loc = single_universe_bell_stats(calibrate_per_wing(rX_loc, rng), calibrate_per_wing(rY_loc, rng), L_p)

        rX_full = read_obs(thX, pX, full=True).reshape(U, M)
        rY_full = read_obs(thY, pY, full=True).reshape(U, M)
        st_full = single_universe_bell_stats(calibrate_per_wing(rX_full, rng), calibrate_per_wing(rY_full, rng), L_p)

        rows.append({
            "steps": st, "time": round(st * dt, 2),
            "S_per_wing_4x4": st_loc["S_mean"], "S_sd_4x4": st_loc["S_sd"], "frac_gt2_4x4": st_loc["frac_S_gt_2"],
            "S_per_wing_full": st_full["S_mean"], "S_sd_full": st_full["S_sd"], "frac_gt2_full": st_full["frac_S_gt_2"],
        })

    E1 = float(xy_local_energy_field(thX[:32], pX[:32]).mean())
    rel_dE = abs(E1 - E0) / max(abs(E0), 1e-12)

    ts_X = np.empty((N, W_cal), dtype=np.float64)
    ts_Y = np.empty((N, W_cal), dtype=np.float64)
    for w in range(W_cal):
        thX, pX = xy_verlet_steps(thX, pX, 4, dt=dt)
        thY, pY = xy_verlet_steps(thY, pY, 4, dt=dt)
        ts_X[:, w] = read_obs(thX, pX, full=False)
        ts_Y[:, w] = read_obs(thY, pY, full=False)

    medX = np.median(ts_X, axis=1)
    medY = np.median(ts_Y, axis=1)
    peX = np.where(ts_X[:, -1] > medX, 1, -1).astype(np.int8).reshape(U, M)
    peY = np.where(ts_Y[:, -1] > medY, 1, -1).astype(np.int8).reshape(U, M)
    st_pe = single_universe_bell_stats(peX, peY, L_p)
    return rows, st_pe, rel_dE


def run_cold_xy_posthoc_diagnostics(X_p, Y_p, L_p, f=8, dt=0.12):
    """Post-hoc diagnostic for the cold-XY single-source endpoint (2.157): tests symmetric mid-window
    readout, pinned zero-momentum (P_tot = 0), aged burn-in (800 steps), and high-pass differencing."""
    rng = np.random.default_rng(2026)
    U, M = X_p.shape
    N = U * M
    out = {}
    for label, zero_mom, t_burn in (
        ("default_burn200", False, 200),
        ("pinned_Ptot0_burn200", True, 200),
        ("aged_burn800", False, 800),
    ):
        def init(Pf):
            base = np.where(Pf > 0, 0.0, math.pi)[:, None, None]
            th = base + rng.normal(0.0, 0.35, size=(N, f, f))
            p = rng.normal(0.0, math.sqrt(0.25), size=(N, f, f))
            if zero_mom:
                p -= p.mean(axis=(1, 2), keepdims=True)
            return th, p

        thX, pX = init(X_p.reshape(N))
        thY, pY = init(Y_p.reshape(N))
        thX, pX = xy_verlet_steps(thX, pX, t_burn, dt=dt)
        thY, pY = xy_verlet_steps(thY, pY, t_burn, dt=dt)
        tsX = np.empty((N, 64)); tsY = np.empty((N, 64))
        for w in range(64):
            thX, pX = xy_verlet_steps(thX, pX, 4, dt=dt)
            thY, pY = xy_verlet_steps(thY, pY, 4, dt=dt)
            tsX[:, w] = np.cos(thX[:, :4, :4]).mean((1, 2))
            tsY[:, w] = np.cos(thY[:, :4, :4]).mean((1, 2))
        peX = np.where(tsX[:, -1] > np.median(tsX, axis=1), 1, -1).astype(np.int8)
        peY = np.where(tsY[:, -1] > np.median(tsY, axis=1), 1, -1).astype(np.int8)
        midX = np.where(tsX[:, 32] > np.median(tsX, axis=1), 1, -1).astype(np.int8)
        midY = np.where(tsY[:, 32] > np.median(tsY, axis=1), 1, -1).astype(np.int8)
        hpX = np.where(tsX[:, -1] - tsX[:, -2] > 0, 1, -1).astype(np.int8)
        hpY = np.where(tsY[:, -1] - tsY[:, -2] > 0, 1, -1).astype(np.int8)
        out[label] = {
            "corr_end_Xp": float(np.mean(peX * X_p.reshape(N))),
            "S_end": single_universe_bell_stats(peX.reshape(U, M), peY.reshape(U, M), L_p)["S_mean"],
            "S_mid": single_universe_bell_stats(midX.reshape(U, M), midY.reshape(U, M), L_p)["S_mean"],
            "S_hp": single_universe_bell_stats(hpX.reshape(U, M), hpY.reshape(U, M), L_p)["S_mean"],
        }
    return out


def run_contiguous_xy_model(P, f, gsp, steps_eval, dt, rng):
    U, k, _ = P.shape
    m_idx = np.arange(0, k - 1, gsp)
    m_side = len(m_idx)
    Px = P[:, m_idx][:, :, m_idx]
    Py = P[:, m_idx + 1][:, :, m_idx]
    Pl = P[:, m_idx][:, :, m_idx + 1]
    L_patch = Pl.reshape(U, m_side * m_side)
    Px_flat = Px.reshape(U, m_side * m_side).astype(np.float64)

    def make_sheet(P_sub):
        big = np.repeat(np.repeat(P_sub, f, axis=1), f, axis=2)
        th = rng.uniform(-math.pi, math.pi, size=big.shape)
        std_p = np.where(big > 0, math.sqrt(3.0), math.sqrt(1.2))
        p = rng.normal(0.0, 1.0, size=big.shape) * std_p
        return th, p

    thX, pX = make_sheet(Px)
    thY, pY = make_sheet(Py)
    thL, pL = make_sheet(Pl)

    def read_sheet(th, p):
        ef = xy_local_energy_field(th, p)
        blk = ef.reshape(U, m_side, f, m_side, f).mean(axis=(2, 4)).reshape(U, m_side * m_side)
        c0 = max(0, (f - 4) // 2)
        c1 = min(f, c0 + 4)
        loc = ef.reshape(U, m_side, f, m_side, f)[:, :, c0:c1, :, c0:c1].mean(axis=(2, 4)).reshape(U, m_side * m_side)
        return blk, loc

    rows = []
    t_cur = 0
    for st in sorted(steps_eval):
        if st > t_cur:
            thX, pX = xy_verlet_steps(thX, pX, st - t_cur, dt=dt)
            thY, pY = xy_verlet_steps(thY, pY, st - t_cur, dt=dt)
            thL, pL = xy_verlet_steps(thL, pL, st - t_cur, dt=dt)
            t_cur = st
        Xb, Xl = read_sheet(thX, pX)
        Yb, Yl = read_sheet(thY, pY)
        Lb, Ll = read_sheet(thL, pL)

        Xc = Xb - Xb.mean(axis=1, keepdims=True)
        corr_E = float(np.mean((Xc * Px_flat).mean(axis=1) / (Xc.std(axis=1) + 1e-12)))

        cXb, cYb, cLb = calibrate_per_wing(Xb, rng), calibrate_per_wing(Yb, rng), calibrate_per_wing(Lb, rng)
        cXl, cYl, _ = calibrate_per_wing(Xl, rng), calibrate_per_wing(Yl, rng), calibrate_per_wing(Ll, rng)

        st_xy_blk = single_universe_bell_stats(cXb, cYb, L_patch)
        st_all_blk = single_universe_bell_stats(cXb, cYb, cLb)
        st_xy_loc = single_universe_bell_stats(cXl, cYl, L_patch)
        rows.append({
            "steps": st, "time": round(st * dt, 2),
            "corr_E": corr_E,
            "S_XY_blk": st_xy_blk["S_mean"], "S_XY_blk_sd": st_xy_blk["S_sd"],
            "S_all3_blk": st_all_blk["S_mean"], "S_all3_blk_sd": st_all_blk["S_sd"],
            "S_XY_4x4": st_xy_loc["S_mean"], "S_XY_4x4_sd": st_xy_loc["S_sd"],
        })
    return rows


def main():
    parser = argparse.ArgumentParser(description="Inflated Baxter-Wu patch -> continuous symplectic 2D XY emitters.")
    parser.add_argument("--save", type=str, default=None, help="Optional path to save JSON summary.")
    args = parser.parse_args()

    t0 = time.time()
    rng = np.random.default_rng(2026)
    dt = 0.12

    th0 = rng.uniform(-math.pi, math.pi, size=(4, 16, 16))
    p0 = rng.normal(0.0, 1.5, size=(4, 16, 16))
    th1, p1 = xy_verlet_steps(th0, p0, 100, dt=dt)
    th2, p2 = xy_verlet_steps(th1, -p1, 100, dt=dt)
    rev_err_th = float(np.max(np.abs(th2 - th0)))
    rev_err_p = float(np.max(np.abs((-p2) - p0)))
    print(f"=== 1. 2D Hamiltonian XY Symplectic Reversibility Check (100 steps, dt={dt}) ===")
    print(f"  max|theta_back - theta_0| = {rev_err_th:.3e}, max|p_back - p_0| = {rev_err_p:.3e}")
    assert rev_err_th < 1e-10 and rev_err_p < 1e-10

    U, k = 16, 36
    P = sample_baxter_wu(U, k, T=1.05 * TC_BW, n_sweeps=2500, seed=2026)
    Xp, Yp, Lp = extract_triangles(P, gsp=2)
    M_disj = Xp.shape[1]
    h_disj = (k * k * 0.6736) / M_disj

    print(f"\n=== 2. Isolated f=8 Continuous 2D XY Emitters (g=2 disjoint, M={M_disj}/universe, U={U}) ===")
    steps_iso = [0, 10, 25, 50, 100, 200]
    W_cal = 64
    iso_res = {}
    for mode, desc in (
        ("spin_hot", "Orientation encoding, hot disordered XY (T=2.0 > T_BKT, non-conserved cos(theta))"),
        ("spin_cold", "Orientation encoding, cold quasi-ordered XY (T=0.25 < T_BKT, slow BKT order param.)"),
        ("energy_hot", "Energy encoding, hot chaotic XY (T=1.2 vs 3.0, both > T_BKT, CONSERVED energy)"),
    ):
        print(f"\n  -- {desc} --")
        rows, st_pe, rel_dE = run_isolated_xy_model(Xp, Yp, Lp, f=8, mode=mode, steps_eval=steps_iso, W_cal=W_cal, dt=dt, rng=rng)
        iso_res[mode] = {"per_wing": rows, "per_emitter_cal": st_pe, "rel_energy_drift": rel_dE}
        print(f"  {'t':>6s} | {'S (per-wing 4x4)':>18s} | {'P(S>2)':>6s} | {'S (per-wing full)':>18s} | {'I_min(S_full)':>13s} | {'H/M / I_min':>11s}")
        for r in rows:
            im = i_min_f14(r["S_per_wing_full"])
            ov = f"{h_disj/im:10.1f}x" if im > 1e-5 else "        inf"
            print(f"  {r['time']:6.1f} | {r['S_per_wing_4x4']:7.4f} +/- {r['S_sd_4x4']:6.4f} | {r['frac_gt2_4x4']:6.2f} | "
                  f"{r['S_per_wing_full']:7.4f} +/- {r['S_sd_full']:6.4f} | {im:13.5f} | {ov}")
        print(f"  Single-source per-emitter readout (endpoint, W_cal={W_cal}, |dE/E|={rel_dE:.2e}): "
              f"S = {st_pe['S_mean']:.4f} +/- {st_pe['S_sd']:.4f} (P(S>2) = {st_pe['frac_S_gt_2']:.2f}, gamma = {st_pe['gamma']:+.4f})")

    print("\n  -- Post-hoc diagnostic on cold-XY zero-mode drift (chosen after observing endpoint S=2.157) --")
    cold_diag = run_cold_xy_posthoc_diagnostics(Xp, Yp, Lp, f=8, dt=dt)
    for lbl, d in cold_diag.items():
        print(f"    {lbl:>22s}: corr(end, X_p)={d['corr_end_Xp']:+.4f} | S(end)={d['S_end']:.4f} | S(mid)={d['S_mid']:.4f} | S(hp)={d['S_hp']:.4f}")

    print(f"\n=== 3. Causally Separated Contiguous 2D XY Emitters (Energy-Encoded, T=1.2 vs 3.0, g=2) ===")
    steps_cont = [0, 10, 25, 50, 100, 200, 400]
    cont_res = {}
    for f in (4, 8):
        print(f"\n  -- Stretch f = {f} (3 separate {18*f}x{18*f} 2D XY sheets) --")
        rows = run_contiguous_xy_model(P, f=f, gsp=2, steps_eval=steps_cont, dt=dt, rng=rng)
        cont_res[f"f={f}"] = rows
        print(f"  {'t':>6s} | {'corr_E':>7s} | {'S_XY (blk)':>17s} | {'S_all3 (blk)':>17s} | {'S_XY (4x4)':>17s}")
        for r in rows:
            print(f"  {r['time']:6.1f} | {r['corr_E']:+7.4f} | {r['S_XY_blk']:7.4f} +/- {r['S_XY_blk_sd']:5.3f} | "
                  f"{r['S_all3_blk']:7.4f} +/- {r['S_all3_blk_sd']:5.3f} | {r['S_XY_4x4']:7.4f} +/- {r['S_XY_4x4_sd']:5.3f}")

    if args.save:
        out = {
            "reversibility": {"dt": dt, "steps": 100, "err_theta": rev_err_th, "err_p": rev_err_p},
            "isolated_xy_f8": iso_res,
            "cold_xy_posthoc_diagnostics": cold_diag,
            "contiguous_xy": cont_res,
        }
        with open(args.save, "w") as fp:
            json.dump(out, fp, indent=2)
        print(f"\nSaved {args.save} in {time.time() - t0:.1f} s.")
    else:
        print(f"\nCompleted in {time.time() - t0:.1f} s.")


if __name__ == "__main__":
    main()
