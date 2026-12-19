"""Integrated Experiment: Inflated Baxter-Wu Patch -> Chaotic 2D Q2R Emitters -> Readout.

Connects the forward inflation/Janus thread (Theorem F1.4 in notes/PROOF_feasibility.md and the
B2 Baxter-Wu stretch run) with the chaotic-emitter scrambling thread (notes/NOTE_scrambling_and_emitters.md).

All Bell values S are computed strictly INSIDE A SINGLE UNIVERSE over M trials (mean +/- SD across
U = 16 independent universes), with patch-entropy accounting against the Theorem F1.4 lower bound
I_min(S) = D_KL((4+S)/8 || 3/4) (0.04627 bits/trial at S = 2*sqrt(2)).

Tests:
  1. Thermodynamic integration of the 2D Baxter-Wu model from T = inf to T = 1.05 T_c to obtain
     the pre-inflation patch entropy per spin s_BW(1.05 T_c), with a T = 0.50 T_c ground-state check.
  2. Direct patch baseline (U = 16, 36x36 Baxter-Wu at T = 1.05 T_c): disjoint triangles (g = 2, M = 324)
     and overlapping triangles (g = 1, M = 1225).
  3. Isolated f = 8 chaotic 2D Q2R emitters under three encodings (hot non-conserved spin, cold ordered
     spin, hot conserved energy), comparing:
       - multi-source / per-wing readout (distinct stretched domain per trial, run-wide threshold),
       - single-source / per-emitter readout (many photons from one emitter per wing, W_cal = 64).
  4. Causally separated contiguous 2D Q2R emitters (Wing A, Wing B, Lambda on three separate sheets;
     stretch f in {4, 8, 16}; conserved energy encoding; multi-source per-wing readout).

Usage:
    python3 verification/emulators/inflated_emitter_bell.py
    python3 verification/emulators/inflated_emitter_bell.py --save out.json
"""
import argparse
import json
import math
import sys
import time
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from scrambling_q2r import q2r_step, local_bond_energy

TC_BW = 2.0 / math.log(1.0 + math.sqrt(2.0))


def bw_field(P):
    sh = lambda di, dj: np.roll(np.roll(P, -di, axis=1), -dj, axis=2)
    return (
        sh(1, 0) * sh(0, 1)
        + sh(-1, 0) * sh(-1, 1)
        + sh(0, -1) * sh(1, -1)
        + sh(-1, 1) * sh(0, 1)
        + sh(1, -1) * sh(1, 0)
        + sh(0, -1) * sh(-1, 0)
    )


def sample_baxter_wu(U, k, T, n_sweeps, seed=2026):
    assert k % 3 == 0
    rng = np.random.default_rng(seed)
    ii, jj = np.meshgrid(np.arange(k), np.arange(k), indexing="ij")
    sub = [((ii - jj) % 3 == q)[None, :, :] for q in range(3)]
    P = rng.choice(np.array([-1, 1], dtype=np.int8), size=(U, k, k))
    invT = 1.0 / T
    boltz = {dE: (1.0 if dE <= 0 else math.exp(-dE * invT)) for dE in range(-12, 13, 4)}
    lut = np.array([boltz.get(d, 0.0) for d in range(-12, 13)], dtype=np.float64)
    for _ in range(n_sweeps):
        for q in range(3):
            dE = 2 * P.astype(np.int32) * bw_field(P).astype(np.int32)
            probs = lut[dE + 12]
            acc = (rng.random(P.shape) < probs) & sub[q]
            P = np.where(acc, -P, P)
    return P


def baxter_wu_entropy_per_spin(T_target=1.05 * TC_BW, k=24, U=8):
    beta_target = 1.0 / T_target
    beta_cold = 1.0 / (0.50 * TC_BW)
    betas = np.unique(np.concatenate([
        np.linspace(0.0, 0.35, 8),
        np.linspace(0.35, beta_target, 10),
        np.linspace(beta_target, 0.55, 10),
        np.linspace(0.55, beta_cold, 8),
    ]))
    energies = []
    rng = np.random.default_rng(777)
    ii, jj = np.meshgrid(np.arange(k), np.arange(k), indexing="ij")
    sub = [((ii - jj) % 3 == q)[None, :, :] for q in range(3)]
    P = rng.choice(np.array([-1, 1], dtype=np.int8), size=(U, k, k))
    for b in betas:
        if b == 0.0:
            energies.append(0.0)
            continue
        lut = np.array([1.0 if d <= 0 else math.exp(-d * b) for d in range(-12, 13)], dtype=np.float64)
        n_eq = 600 if 0.38 <= b <= 0.52 else 250
        n_meas = 200
        for _ in range(n_eq):
            for q in range(3):
                dE = 2 * P.astype(np.int32) * bw_field(P).astype(np.int32)
                P = np.where((rng.random(P.shape) < lut[dE + 12]) & sub[q], -P, P)
        e_acc = 0.0
        for _ in range(n_meas):
            for q in range(3):
                dE = 2 * P.astype(np.int32) * bw_field(P).astype(np.int32)
                P = np.where((rng.random(P.shape) < lut[dE + 12]) & sub[q], -P, P)
            e_acc += -float((P.astype(np.int32) * bw_field(P).astype(np.int32)).mean()) / 3.0
        energies.append(e_acc / n_meas)
    energies = np.array(energies)
    cum_int = np.zeros_like(betas)
    for i in range(1, len(betas)):
        cum_int[i] = cum_int[i - 1] + 0.5 * (energies[i] + energies[i - 1]) * (betas[i] - betas[i - 1])
    s_bits = 1.0 + (betas * energies - cum_int) / math.log(2.0)
    idx_t = int(np.argmin(np.abs(betas - beta_target)))
    return float(s_bits[idx_t]), float(s_bits[-1]), float(energies[idx_t])


def i_min_f14(S):
    if S <= 2.0:
        return 0.0
    p = min(max((4.0 + S) / 8.0, 0.75), 1.0 - 1e-12)
    q = 0.75
    return float(p * math.log2(p / q) + (1.0 - p) * math.log2((1.0 - p) / (1.0 - q)))


def single_universe_bell_stats(X_pm1, Y_pm1, L_pm1):
    U, M = X_pm1.shape
    x = (X_pm1 < 0)
    y = (Y_pm1 < 0)
    S_u, gam_u, bias_u, leak_u, tcorr_u = [], [], [], [], []
    for u in range(U):
        xu, yu, lu = x[u], y[u], L_pm1[u].astype(np.float64)
        c01 = float(lu[(~xu) & yu].mean()) if ((~xu) & yu).any() else 0.0
        c11 = float(lu[xu & yu].mean()) if (xu & yu).any() else 0.0
        S_u.append(2.0 - c01 + c11)
        gam_u.append(float((X_pm1[u] * Y_pm1[u] * L_pm1[u]).mean()))
        bias_u.append(float(max(abs(X_pm1[u].mean()), abs(Y_pm1[u].mean()))))
        pxy = max(abs(((xu == a) & (yu == b)).mean() - 0.25) for a in (False, True) for b in (False, True))
        leak_u.append(float(pxy))
        tcorr_u.append(float(abs(np.mean(X_pm1[u, :-1] * X_pm1[u, 1:]))) if M > 1 else 0.0)
    S_u = np.array(S_u)
    return {
        "S_mean": float(S_u.mean()),
        "S_sd": float(S_u.std(ddof=1)) if U > 1 else 0.0,
        "S_se": float(S_u.std(ddof=1) / math.sqrt(U)) if U > 1 else 0.0,
        "frac_S_gt_2": float((S_u > 2.0).mean()),
        "gamma": float(np.mean(gam_u)),
        "bias": float(np.mean(bias_u)),
        "leak_pxy": float(np.mean(leak_u)),
        "trial_corr": float(np.mean(tcorr_u)),
        "M": int(M),
    }


def calibrate_per_wing(raw_vals, rng):
    U, M = raw_vals.shape
    out = np.empty((U, M), dtype=np.int8)
    for u in range(U):
        v = raw_vals[u].astype(np.float64) + rng.uniform(-1e-6, 1e-6, size=M)
        out[u] = np.where(v > np.median(v), 1, -1).astype(np.int8)
    return out


def extract_triangles(arr_3d, gsp):
    k = arr_3d.shape[1]
    ids = [(i, j) for i in range(0, k - 1, gsp) for j in range(0, k - 1, gsp)]
    X = np.stack([arr_3d[:, i, j] for i, j in ids], axis=1)
    Y = np.stack([arr_3d[:, i + 1, j] for i, j in ids], axis=1)
    L = np.stack([arr_3d[:, i, j + 1] for i, j in ids], axis=1)
    return X, Y, L


def total_bond_energy(grid):
    eh = (grid != np.roll(grid, -1, axis=2)).mean(axis=(1, 2))
    ev = (grid != np.roll(grid, -1, axis=1)).mean(axis=(1, 2))
    return 0.5 * (eh + ev)


def init_q2r_spin_blocks(P_flat, f, delta, rng):
    N = P_flat.shape[0]
    p_up = 0.5 + delta * P_flat[:, None, None]
    return (rng.random((N, f, f)) < p_up).astype(np.uint8)


def init_q2r_energy_blocks(P_flat, f, p0, delta, rng):
    N = P_flat.shape[0]
    p_occ = np.clip(p0 + delta * P_flat[:, None, None], 0.02, 0.49)
    return (rng.random((N, f, f)) < p_occ).astype(np.uint8)


def run_isolated_emitter_model(X_p, Y_p, L_p, f, mode, ts_eval, W_cal, rng, p0=0.25, delta=0.12):
    U, M = X_p.shape
    N = U * M
    Xf, Yf = X_p.reshape(N), Y_p.reshape(N)
    if mode == "spin_hot":
        _ = init_q2r_spin_blocks(Xf, f, delta=0.35, rng=rng)
        _ = init_q2r_spin_blocks(Yf, f, delta=0.35, rng=rng)
        eX = init_q2r_spin_blocks(Xf, f, delta=0.25, rng=rng)
        eY = init_q2r_spin_blocks(Yf, f, delta=0.25, rng=rng)
    elif mode == "spin_cold":
        eX = init_q2r_spin_blocks(Xf, f, delta=0.42, rng=rng)
        eY = init_q2r_spin_blocks(Yf, f, delta=0.42, rng=rng)
    elif mode == "energy_hot":
        eX = init_q2r_energy_blocks(Xf, f, p0=p0, delta=delta, rng=rng)
        eY = init_q2r_energy_blocks(Yf, f, p0=p0, delta=delta, rng=rng)
    else:
        raise ValueError(mode)

    def read_obs(e, full=False):
        if mode.startswith("spin"):
            return e.mean(axis=(1, 2)) if full else e[:, :4, :4].mean(axis=(1, 2))
        return total_bond_energy(e) if full else local_bond_energy(e, 0, 0, w=min(4, f))

    t_max = max(ts_eval)
    rows = []
    ts_X = np.empty((N, W_cal), dtype=np.float32)
    ts_Y = np.empty((N, W_cal), dtype=np.float32)
    t_cal_start = t_max - W_cal

    for t in range(t_max + 1):
        if t in ts_eval:
            rX_loc = read_obs(eX, full=False).reshape(U, M)
            rY_loc = read_obs(eY, full=False).reshape(U, M)
            st_loc = single_universe_bell_stats(calibrate_per_wing(rX_loc, rng), calibrate_per_wing(rY_loc, rng), L_p)

            rX_full = read_obs(eX, full=True).reshape(U, M)
            rY_full = read_obs(eY, full=True).reshape(U, M)
            st_full = single_universe_bell_stats(calibrate_per_wing(rX_full, rng), calibrate_per_wing(rY_full, rng), L_p)

            rows.append({
                "t": t,
                "S_per_wing_4x4": st_loc["S_mean"], "S_sd_4x4": st_loc["S_sd"], "frac_gt2_4x4": st_loc["frac_S_gt_2"],
                "S_per_wing_full": st_full["S_mean"], "S_sd_full": st_full["S_sd"], "frac_gt2_full": st_full["frac_S_gt_2"],
                "bias_4x4": st_loc["bias"], "leak_4x4": st_loc["leak_pxy"],
            })
        if t_cal_start <= t < t_max:
            ts_X[:, t - t_cal_start] = read_obs(eX, full=False)
            ts_Y[:, t - t_cal_start] = read_obs(eY, full=False)
        if t < t_max:
            eX = q2r_step(eX)
            eY = q2r_step(eY)

    medX = np.median(ts_X, axis=1)
    medY = np.median(ts_Y, axis=1)
    lastX = ts_X[:, -1] + rng.uniform(-1e-6, 1e-6, size=N)
    lastY = ts_Y[:, -1] + rng.uniform(-1e-6, 1e-6, size=N)
    peX = np.where(lastX > medX, 1, -1).astype(np.int8).reshape(U, M)
    peY = np.where(lastY > medY, 1, -1).astype(np.int8).reshape(U, M)
    st_pe = single_universe_bell_stats(peX, peY, L_p)
    return rows, st_pe


def run_contiguous_cosmos_model(P, f, gsp, ts_eval, rng, p0=0.25, delta=0.12):
    U, k, _ = P.shape
    m_idx = np.arange(0, k - 1, gsp)
    m_side = len(m_idx)
    Px = P[:, m_idx][:, :, m_idx]
    Py = P[:, m_idx + 1][:, :, m_idx]
    Pl = P[:, m_idx][:, :, m_idx + 1]
    L_patch = Pl.reshape(U, m_side * m_side)

    def make_sheet(P_sub):
        big = np.repeat(np.repeat(P_sub, f, axis=1), f, axis=2)
        p_occ = np.clip(p0 + delta * big, 0.02, 0.49)
        return (rng.random(big.shape) < p_occ).astype(np.uint8)

    gX = make_sheet(Px)
    gY = make_sheet(Py)
    gL = make_sheet(Pl)

    def read_sheet(g):
        eh = (g != np.roll(g, -1, axis=2)).astype(np.float32)
        ev = (g != np.roll(g, -1, axis=1)).astype(np.float32)
        ef = 0.5 * (eh + ev)
        blk = ef.reshape(U, m_side, f, m_side, f).mean(axis=(2, 4)).reshape(U, m_side * m_side)
        c0 = max(0, (f - 4) // 2)
        c1 = min(f, c0 + 4)
        loc = ef.reshape(U, m_side, f, m_side, f)[:, :, c0:c1, :, c0:c1].mean(axis=(2, 4)).reshape(U, m_side * m_side)
        return blk, loc

    rows = []
    t_max = max(ts_eval)
    for t in range(t_max + 1):
        if t in ts_eval:
            Xb, Xl = read_sheet(gX)
            Yb, Yl = read_sheet(gY)
            Lb, Ll = read_sheet(gL)
            cXb, cYb, cLb = calibrate_per_wing(Xb, rng), calibrate_per_wing(Yb, rng), calibrate_per_wing(Lb, rng)
            cXl, cYl, cLl = calibrate_per_wing(Xl, rng), calibrate_per_wing(Yl, rng), calibrate_per_wing(Ll, rng)

            st_xy_blk = single_universe_bell_stats(cXb, cYb, L_patch)
            st_all_blk = single_universe_bell_stats(cXb, cYb, cLb)
            st_xy_loc = single_universe_bell_stats(cXl, cYl, L_patch)
            st_all_loc = single_universe_bell_stats(cXl, cYl, cLl)

            rows.append({
                "t": t,
                "S_XY_blk": st_xy_blk["S_mean"], "S_XY_blk_sd": st_xy_blk["S_sd"], "Pgt2_XY_blk": st_xy_blk["frac_S_gt_2"],
                "S_all3_blk": st_all_blk["S_mean"], "S_all3_blk_sd": st_all_blk["S_sd"],
                "S_XY_4x4": st_xy_loc["S_mean"], "S_XY_4x4_sd": st_xy_loc["S_sd"],
                "S_all3_4x4": st_all_loc["S_mean"], "S_all3_4x4_sd": st_all_loc["S_sd"],
            })
        if t < t_max:
            gX = q2r_step(gX)
            gY = q2r_step(gY)
            gL = q2r_step(gL)
    return rows


def main():
    parser = argparse.ArgumentParser(description="Inflated Baxter-Wu patch -> chaotic 2D Q2R emitters -> readout.")
    parser.add_argument("--save", type=str, default=None, help="Optional path to save JSON summary.")
    args = parser.parse_args()

    t0 = time.time()
    rng = np.random.default_rng(2026)

    print("=== 1. Baxter-Wu Pre-Inflation Patch Entropy (Thermodynamic Integration) ===")
    s_bw_105, s_bw_cold, e_105 = baxter_wu_entropy_per_spin(T_target=1.05 * TC_BW, k=24, U=8)
    print(f"  T = 1.05 T_c ({1.05*TC_BW:.4f}): energy/spin = {e_105:.4f}, entropy s_BW = {s_bw_105:.4f} bits/spin")
    print(f"  Sanity check at T = 0.50 T_c: s_BW = {s_bw_cold:.4f} bits/spin (exact ground-state limit: 0.0000)")

    U, k = 16, 36
    print(f"\n=== 2. Sampling {U} Independent {k}x{k} Baxter-Wu Patches at T = 1.05 T_c (H_patch = {k*k*s_bw_105:.1f} bits) ===")
    P = sample_baxter_wu(U, k, T=1.05 * TC_BW, n_sweeps=2500, seed=2026)
    H_patch = k * k * s_bw_105

    baseline = {}
    for gsp, label in ((2, "disjoint g=2"), (1, "overlapping g=1")):
        Xp, Yp, Lp = extract_triangles(P, gsp)
        st = single_universe_bell_stats(Xp, Yp, Lp)
        h_per_trial = H_patch / st["M"]
        imin = i_min_f14(st["S_mean"])
        baseline[label] = {**st, "H_patch_bits": H_patch, "H_per_trial": h_per_trial,
                           "I_min_S": imin, "overhead_vs_Imin": h_per_trial / max(imin, 1e-9)}
        print(f"  Direct patch ({label:>15s}, M={st['M']:4d}): gamma={st['gamma']:+.4f} | "
              f"S={st['S_mean']:.4f} +/- {st['S_sd']:.4f} (P>2: {st['frac_S_gt_2']:.2f}) | "
              f"bias={st['bias']:.3f}, leak={st['leak_pxy']:.3f}, tcorr={st['trial_corr']:.3f} | "
              f"H/M={h_per_trial:.3f} bits vs I_min(S)={imin:.4f} ({h_per_trial/max(imin,1e-9):.1f}x)")

    Xp, Yp, Lp = extract_triangles(P, gsp=2)
    M_disj = Xp.shape[1]
    h_disj = H_patch / M_disj

    print(f"\n=== 3. Isolated f=8 Chaotic Q2R Emitters (g=2 disjoint, M={M_disj}/universe, U={U}, H/M={h_disj:.3f} bits/trial) ===")
    ts_iso = [0, 2, 5, 10, 20, 40, 80]
    W_cal = 64
    iso_results = {}
    for mode, desc in (
        ("spin_hot", "Spin encoding, ergodic hot Q2R (p=0.25/0.75, non-conserved magnetization)"),
        ("spin_cold", "Spin encoding, cold ordered Q2R (p=0.08/0.92, slow order parameter)"),
        ("energy_hot", "Energy encoding, ergodic hot Q2R (p=0.13 vs 0.37, CONSERVED energy density)"),
    ):
        print(f"\n  -- {desc} --")
        rows, st_pe = run_isolated_emitter_model(Xp, Yp, Lp, f=8, mode=mode, ts_eval=ts_iso, W_cal=W_cal, rng=rng)
        iso_results[mode] = {"per_wing": rows, "per_emitter_cal": st_pe}
        print(f"  {'t':>4s} | {'S (per-wing 4x4)':>18s} | {'P(S>2)':>6s} | {'S (per-wing full)':>18s} | {'I_min(S_full)':>13s} | {'H/M / I_min':>11s}")
        for r in rows:
            im = i_min_f14(r["S_per_wing_full"])
            ov = f"{h_disj/im:10.1f}x" if im > 1e-5 else "        inf"
            print(f"  {r['t']:4d} | {r['S_per_wing_4x4']:7.4f} +/- {r['S_sd_4x4']:6.4f} | {r['frac_gt2_4x4']:6.2f} | "
                  f"{r['S_per_wing_full']:7.4f} +/- {r['S_sd_full']:6.4f} | {im:13.5f} | {ov}")
        print(f"  Single-source per-emitter readout (W_cal={W_cal} steps, t={ts_iso[-1]}): "
              f"S = {st_pe['S_mean']:.4f} +/- {st_pe['S_sd']:.4f} (P(S>2) = {st_pe['frac_S_gt_2']:.2f}, gamma = {st_pe['gamma']:+.4f})")

    print(f"\n=== 4. Causally Separated Contiguous Q2R Emitters (Energy-Encoded, g=2, M={M_disj}/universe, H/M={h_disj:.3f} bits) ===")
    ts_cont = [0, 2, 5, 10, 20, 40, 80, 160, 320]
    cont_results = {}
    for f in (4, 8, 16):
        print(f"\n  -- Stretch f = {f} (3 separate {18*f}x{18*f} Q2R sheets, domain area = {f*f} cells) --")
        rows = run_contiguous_cosmos_model(P, f=f, gsp=2, ts_eval=ts_cont, rng=rng)
        cont_results[f"f={f}"] = rows
        print(f"  {'t':>4s} | {'S_XY (blk)':>17s} | {'S_all3 (blk)':>17s} | {'S_XY (4x4)':>17s} | {'S_all3 (4x4)':>17s} | {'H/M / I_min(XY_blk)':>19s}")
        for r in rows:
            im = i_min_f14(r["S_XY_blk"])
            ov = f"{h_disj/im:18.1f}x" if im > 1e-5 else "                inf"
            print(f"  {r['t']:4d} | {r['S_XY_blk']:7.4f} +/- {r['S_XY_blk_sd']:5.3f} | {r['S_all3_blk']:7.4f} +/- {r['S_all3_blk_sd']:5.3f} | "
                  f"{r['S_XY_4x4']:7.4f} +/- {r['S_XY_4x4_sd']:5.3f} | {r['S_all3_4x4']:7.4f} +/- {r['S_all3_4x4_sd']:5.3f} | {ov}")

    print(f"\n  -- Stretch f = 8, maximally packed overlapping triangles (g=1, M={(k-1)**2}/universe, H/M={H_patch/((k-1)**2):.3f} bits) --")
    rows_g1 = run_contiguous_cosmos_model(P, f=8, gsp=1, ts_eval=[0, 5, 20, 80, 160], rng=rng)
    cont_results["f=8_g=1"] = rows_g1
    h_g1 = H_patch / ((k - 1) ** 2)
    for r in rows_g1:
        im = i_min_f14(r["S_XY_blk"])
        ov = f"{h_g1/im:.1f}x" if im > 1e-5 else "inf"
        print(f"    t={r['t']:3d}: S_XY(blk)={r['S_XY_blk']:.4f}+/-{r['S_XY_blk_sd']:.3f}, "
              f"S_all3(blk)={r['S_all3_blk']:.4f}+/-{r['S_all3_blk_sd']:.3f}, H/M={h_g1:.3f} vs I_min={im:.4f} ({ov})")

    if args.save:
        out = {
            "baxter_wu_thermo": {
                "T_target": 1.05 * TC_BW, "s_bits_per_spin": s_bw_105,
                "s_cold_check": s_bw_cold, "energy_per_spin": e_105,
                "k": k, "H_patch_bits": H_patch,
            },
            "baseline_direct_patch": baseline,
            "isolated_emitters_f8": iso_results,
            "contiguous_cosmos": cont_results,
        }
        with open(args.save, "w") as fp:
            json.dump(out, fp, indent=2)
        print(f"\nSaved {args.save} in {time.time() - t0:.1f} s.")
    else:
        print(f"\nCompleted in {time.time() - t0:.1f} s.")


if __name__ == "__main__":
    main()
