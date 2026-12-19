"""Exact Reversible 2D Lattice Gas: Heritable Multi-Lineage Replicators vs. Plant-and-Reverse Conditions.

Compares three outcomes in ONE exact bijective 2D universe (7-state, 7^4 = 2401 Margolus 2x2 block CA,
verified F^{-1} o F = id to 0 bit errors; 48x48 torus, 24x24 pure-fuel cloud at rho_F = 0.20,
ZERO initial Seed, ZERO initial Replicators, ZERO initial Heat):
  - Outcome 1 ("Some lineage blooms"): sum_k R_k(60) >= 50 (heritable 3-lineage autocatalysis).
  - Outcome 2 ("This specific lineage wins"): initially dominant lineage w_0 retains plurality at t = 60.
  - Outcome 3 ("Plant-and-reverse final-slice tables pulled back via exact F^{-t}"):
        (a) Tsirelson Bell table (P(win) = (2+sqrt(2))/4, S ~ 2.90)
        (b) Local control table  (shared uniform random bit A = B, S = 2.00)
        (c) Random control table (i.i.d. uniform X, Y, A, B, S ~ 0.00)
    planted on four 4-fold symmetric 8x8 occupancy-parity blocks at t_boom = 60.

Scope: Outcome 3 tests plant-and-reverse starts specifically (not forward inflation/Janus starts,
which are tested separately in inflated_emitter_bell.py and inflated_emitter_xy_check.py).

Usage:
    python3 verification/emulators/reversible_heredity_vs_bell.py
    python3 verification/emulators/reversible_heredity_vs_bell.py --save out.json
"""
import argparse
import json
import math
import time
import numpy as np

N_STATES = 7
VOID, FUEL, HEAT, SEED = 0, 1, 2, 3
LINEAGES = (4, 5, 6)


def idx_of(a, b, c, d):
    return ((a * N_STATES + b) * N_STATES + c) * N_STATES + d


def tuple_of(idx):
    d = idx % N_STATES; idx //= N_STATES
    c = idx % N_STATES; idx //= N_STATES
    b = idx % N_STATES; idx //= N_STATES
    a = idx
    return (a, b, c, d)


def rot90(t):
    a, b, c, d = t
    return (c, a, d, b)


def build_margolus_perm(enable_autocatalysis=True):
    N_BLK = N_STATES ** 4  # 2401
    chem = np.arange(N_BLK, dtype=np.int32)
    used = set()

    def pair(t1, t2):
        i1, i2 = idx_of(*t1), idx_of(*t2)
        assert i1 not in used and i2 not in used and i1 != i2
        used.add(i1); used.add(i2)
        chem[i1] = i2
        chem[i2] = i1

    # 1. Rare 4-body spontaneous nucleation
    pair((FUEL, FUEL, FUEL, FUEL), (SEED, HEAT, HEAT, HEAT))

    # 2. Rotation-invariant 3-way lineage differentiation
    orbits = [
        ((SEED, FUEL, VOID, VOID), (LINEAGES[0], HEAT, HEAT, VOID)),  # Fuel CW of Seed -> R_1
        ((FUEL, SEED, VOID, VOID), (HEAT, LINEAGES[1], HEAT, VOID)),  # Fuel CCW of Seed -> R_2
        ((SEED, VOID, VOID, FUEL), (LINEAGES[2], HEAT, VOID, HEAT)),  # Fuel diag of Seed -> R_3
    ]
    for r0, p0 in orbits:
        r, p = r0, p0
        for _ in range(4):
            pair(r, p)
            r, p = rot90(r), rot90(p)

    # 3. Fast heritable 2-body autocatalysis per lineage
    if enable_autocatalysis:
        for Rk in LINEAGES:
            reac_reps = [
                (Rk, FUEL, VOID, VOID),
                (FUEL, Rk, VOID, VOID),
                (Rk, VOID, VOID, FUEL),
            ]
            prod_reps = [
                (Rk, Rk, HEAT, VOID),
                (Rk, Rk, VOID, HEAT),
                (Rk, HEAT, VOID, Rk),
            ]
            for r0, p0 in zip(reac_reps, prod_reps):
                r, p = r0, p0
                for _ in range(4):
                    pair(r, p)
                    r, p = rot90(r), rot90(p)

    assert np.array_equal(chem[chem], np.arange(N_BLK))

    # 4. Chaotic reversible transport & scattering
    trans = np.empty(N_BLK, dtype=np.int32)
    for idx in range(N_BLK):
        a, b, c, d = tuple_of(idx)
        nz = (a != 0) + (b != 0) + (c != 0) + (d != 0)
        if nz == 2 and ((a != 0 and d != 0) or (b != 0 and c != 0)):
            na, nb, nc, nd = c, a, d, b
        elif nz >= 3:
            na, nb, nc, nd = c, a, d, b
        else:
            na, nb, nc, nd = d, c, b, a
        trans[idx] = idx_of(na, nb, nc, nd)

    assert len(set(trans.tolist())) == N_BLK
    perm = trans[chem]
    assert len(set(perm.tolist())) == N_BLK
    inv = np.empty(N_BLK, dtype=np.int32)
    inv[perm] = np.arange(N_BLK, dtype=np.int32)
    assert np.array_equal(inv[perm], np.arange(N_BLK))

    def decode_table(lut):
        t_a = (lut // (N_STATES ** 3)).astype(np.uint8)
        t_b = ((lut // (N_STATES ** 2)) % N_STATES).astype(np.uint8)
        t_c = ((lut // N_STATES) % N_STATES).astype(np.uint8)
        t_d = (lut % N_STATES).astype(np.uint8)
        return (t_a, t_b, t_c, t_d)

    return decode_table(perm), decode_table(inv)


def margolus_substep(state, dec_lut, shift, count_nuc=False):
    if shift:
        s = np.roll(np.roll(state, -1, axis=1), -1, axis=2)
    else:
        s = state
    a = s[:, 0::2, 0::2].astype(np.int32)
    b = s[:, 0::2, 1::2].astype(np.int32)
    c = s[:, 1::2, 0::2].astype(np.int32)
    d = s[:, 1::2, 1::2].astype(np.int32)
    blk = ((a * N_STATES + b) * N_STATES + c) * N_STATES + d
    nuc_net = None
    if count_nuc:
        i_in = idx_of(FUEL, FUEL, FUEL, FUEL)
        i_out = idx_of(SEED, HEAT, HEAT, HEAT)
        nuc_net = (blk == i_in).sum(axis=(1, 2)) - (blk == i_out).sum(axis=(1, 2))
    ta, tb, tc, td = dec_lut
    res = np.empty_like(s)
    res[:, 0::2, 0::2] = ta[blk]
    res[:, 0::2, 1::2] = tb[blk]
    res[:, 1::2, 0::2] = tc[blk]
    res[:, 1::2, 1::2] = td[blk]
    if shift:
        res = np.roll(np.roll(res, 1, axis=1), 1, axis=2)
    return (res, nuc_net) if count_nuc else res


def evolve(state, steps, perm, inv, inverse=False, track_nuc=False):
    s = state.copy()
    tot_nuc = np.zeros(state.shape[0], dtype=np.int64) if track_nuc else None
    if not inverse:
        for _ in range(steps):
            if track_nuc:
                s, n0 = margolus_substep(s, perm, shift=0, count_nuc=True)
                s, n1 = margolus_substep(s, perm, shift=1, count_nuc=True)
                tot_nuc += n0 + n1
            else:
                s = margolus_substep(s, perm, shift=0)
                s = margolus_substep(s, perm, shift=1)
    else:
        for _ in range(steps):
            s = margolus_substep(s, inv, shift=1)
            s = margolus_substep(s, inv, shift=0)
    return (s, tot_nuc) if track_nuc else s


def make_compact_fuel_start(rng, N, L=48, cloud_w=24, rho_fuel=0.20):
    s = np.zeros((N, L, L), dtype=np.uint8)
    lo = (L - cloud_w) // 2
    hi = lo + cloud_w
    s[:, lo:hi, lo:hi] = (rng.random((N, cloud_w, cloud_w)) < rho_fuel).astype(np.uint8) * FUEL
    return s


def apply_non_replicator_flips(state, u_rand, shift_12, eps, mask_region=None):
    """Channel A: flips strictly inside {Void=0, Fuel=1, Heat=2}. NEVER creates Seed or R_k."""
    m = (u_rand < eps) & (state <= HEAT)
    if mask_region is not None:
        m = m & mask_region
    new_val = (state.astype(np.int32) + shift_12.astype(np.int32)) % 3
    return np.where(m, new_val, state).astype(np.uint8)


def apply_macrostate_resample(state, u_rand, fresh_cloud, cloud_mask, eps):
    """Channel B: macrostate-preserving resampling inside cloud (strictly {Void, Fuel} at rho_F)."""
    m = (u_rand < eps) & cloud_mask[None, :, :]
    return np.where(m, fresh_cloud, state).astype(np.uint8)


def lineage_counts(state):
    return np.stack([(state == Rk).sum(axis=(1, 2)) for Rk in LINEAGES], axis=1)


def sample_tsirelson_table(rng, N):
    X = rng.integers(0, 2, size=N, dtype=np.uint8)
    Y = rng.integers(0, 2, size=N, dtype=np.uint8)
    A = rng.integers(0, 2, size=N, dtype=np.uint8)
    win = (rng.random(N) < (2.0 + math.sqrt(2.0)) / 4.0).astype(np.uint8)
    B = A ^ (X & Y) ^ (1 - win)
    return X, Y, A, B


def sample_local_table(rng, N):
    """Local control: uniform X, Y and shared random bit A = B -> exact S = 2.0, zero marginal bias."""
    X = rng.integers(0, 2, size=N, dtype=np.uint8)
    Y = rng.integers(0, 2, size=N, dtype=np.uint8)
    A = rng.integers(0, 2, size=N, dtype=np.uint8)
    B = A.copy()
    return X, Y, A, B


def sample_random_table(rng, N):
    """Random control: i.i.d. uniform X, Y, A, B -> S ~ 0.0."""
    X = rng.integers(0, 2, size=N, dtype=np.uint8)
    Y = rng.integers(0, 2, size=N, dtype=np.uint8)
    A = rng.integers(0, 2, size=N, dtype=np.uint8)
    B = rng.integers(0, 2, size=N, dtype=np.uint8)
    return X, Y, A, B


def block_occ_parity(state, y, x, w=8):
    """Balanced 1-bit readout: occupancy parity (state != VOID) across a w x w block."""
    blk = (state[:, y:y + w, x:x + w] != VOID)
    return (blk.sum(axis=(1, 2)) & 1).astype(np.uint8)


def plant_block_bit(state, y, x, target_bit, w=8):
    """Set w x w occupancy parity to target_bit by toggling only the top-left cell (VOID <-> FUEL)."""
    cur = block_occ_parity(state, y, x, w=w)
    need = (cur != target_bit)
    v = state[:, y, x]
    flipped = np.where(v == VOID, FUEL, VOID).astype(np.uint8)
    state[:, y, x] = np.where(need, flipped, v)


def chsh_with_se(x, y, a, b):
    pr = 1.0 - 2.0 * (a ^ b).astype(np.float64)
    S = 0.0
    var_S = 0.0
    for xv in (0, 1):
        for yv in (0, 1):
            sgn = -1.0 if (xv == 1 and yv == 1) else 1.0
            vals = pr[(x == xv) & (y == yv)]
            m = float(vals.mean())
            S += sgn * m
            var_S += float(vals.var(ddof=1)) / max(len(vals), 1)
    return S, math.sqrt(var_S)


def background_diagnostics(st, pos_list, w=8):
    names = ("X", "Y", "A", "B")
    bits = {nm: block_occ_parity(st, p[0], p[1], w=w) for nm, p in zip(names, pos_list)}
    marginals = {nm: float(bits[nm].mean()) for nm in names}
    pair_corrs = {}
    for i in range(4):
        for j in range(i + 1, 4):
            ni, nj = names[i], names[j]
            pair_corrs[f"{ni}{nj}"] = float((1.0 - 2.0 * (bits[ni] ^ bits[nj]).astype(np.float64)).mean())
    S_bg, se_bg = chsh_with_se(bits["X"], bits["Y"], bits["A"], bits["B"])
    return {"marginals": marginals, "pair_corrs": pair_corrs, "S_bg": S_bg, "S_bg_se": se_bg}


def macrostate_check(s_init, s_bg, cloud_mask):
    """Check whether s_init stays inside the initial macrostate support:
       inside cloud: {Void, Fuel}; outside cloud: {Void}."""
    _, L, _ = s_init.shape
    cm = cloud_mask[None, :, :]
    non_void_out = (~cm) & (s_init != VOID)
    non_vf_in = cm & (s_init >= HEAT)
    viol = non_void_out | non_vf_in
    n_viol_per_u = viol.sum(axis=(1, 2))
    return {
        "total_cells": int(L * L),
        "mean_violating_cells": float(n_viol_per_u.mean()),
        "frac_universes_outside_macrostate": float((n_viol_per_u > 0).mean()),
        "mean_nonvoid_outside_cloud": float(non_void_out.sum(axis=(1, 2)).mean()),
        "mean_heat_seed_repl_inside_cloud": float(non_vf_in.sum(axis=(1, 2)).mean()),
        "mean_heat_total": float((s_init == HEAT).sum(axis=(1, 2)).mean()),
        "mean_seed_total": float((s_init == SEED).sum(axis=(1, 2)).mean()),
        "mean_repl_total": float((s_init >= LINEAGES[0]).sum(axis=(1, 2)).mean()),
        "mean_fuel_outside_cloud": float(((~cm) & (s_init == FUEL)).sum(axis=(1, 2)).mean()),
        "mean_hamming_from_s_bg": float((s_init != s_bg).sum(axis=(1, 2)).mean()),
    }


def main():
    parser = argparse.ArgumentParser(description="Reversible 7-state multi-lineage heredity vs. plant-and-reverse tables.")
    parser.add_argument("--save", type=str, default=None, help="Optional path to save JSON summary.")
    args = parser.parse_args()

    t0 = time.time()
    L = 48
    cloud_w = 24
    rho_fuel = 0.20
    t_boom = 60
    perm, inv = build_margolus_perm(enable_autocatalysis=True)
    perm_ctrl, inv_ctrl = build_margolus_perm(enable_autocatalysis=False)

    rng = np.random.default_rng(2026)
    chk = rng.integers(0, N_STATES, size=(8, L, L), dtype=np.uint8)
    assert np.array_equal(chk, evolve(evolve(chk, 25, perm, inv, False), 25, perm, inv, True))

    cloud_mask = np.zeros((L, L), dtype=bool)
    lo_c = (L - cloud_w) // 2
    cloud_mask[lo_c:lo_c + cloud_w, lo_c:lo_c + cloud_w] = True

    # =========================================================================
    # 1. Macrostate Typicality & Competitive Exclusion across 3 Lineages
    # =========================================================================
    print("=== 1. Macrostate Typicality & 3-Lineage Competitive Exclusion (48x48, rho_F=0.20, 0 initial R/I/W) ===")
    N_bio = 400
    s0 = make_compact_fuel_start(rng, N_bio, L=L, cloud_w=cloud_w, rho_fuel=rho_fuel)

    s_cur = s0.copy()
    t_first = np.full(N_bio, -1, dtype=np.int32)
    tot_nuc = np.zeros(N_bio, dtype=np.int64)
    ts_print = {0, 2, 5, 10, 20, 40, 60}
    bio_trace = []
    print(f"  {'t':>3s} | {'Fuel F':>6s} | {'net_nuc':>7s} | {'tot_R':>6s} | {'top_share':>9s} | {'P(tot>=50)':>10s} | {'winner frac (R1,R2,R3)':>23s}")
    for t in range(t_boom + 1):
        cnt = lineage_counts(s_cur)
        tot = cnt.sum(axis=1)
        newly = (t_first < 0) & (tot > 0)
        t_first[newly] = t
        if t in ts_print:
            nF = float((s_cur == FUEL).sum(axis=(1, 2)).mean())
            bloom = tot >= 50
            top = cnt.max(axis=1)
            share = np.where(tot > 0, top / np.maximum(tot, 1), 0.0)
            winners = cnt.argmax(axis=1)
            wfrac = [float(((winners == k) & (tot > 0)).mean()) for k in range(3)]
            mean_sh = float(share[tot > 0].mean()) if (tot > 0).any() else 0.0
            bio_trace.append({
                "t": t, "F": nF, "net_nuc": float(tot_nuc.mean()),
                "tot_R": float(tot.mean()), "top_share": mean_sh,
                "P_bloom": float(bloom.mean()), "winner_fracs": wfrac,
            })
            wf_str = " ".join(f"{x:.3f}" for x in wfrac)
            print(f"  {t:3d} | {nF:6.1f} | {float(tot_nuc.mean()):7.2f} | {float(tot.mean()):6.1f} | {mean_sh:9.3f} | {float(bloom.mean()):10.3f} | [{wf_str}]")
        if t < t_boom:
            s_cur, dn = evolve(s_cur, 1, perm, inv, False, track_nuc=True)
            tot_nuc += dn

    s_ctrl_f = evolve(s0, t_boom, perm_ctrl, inv_ctrl, False)
    tot_ctrl = lineage_counts(s_ctrl_f).sum(axis=1)
    cnt0 = lineage_counts(s_cur)
    tot0 = cnt0.sum(axis=1)
    w0 = cnt0.argmax(axis=1)
    share0 = cnt0.max(axis=1) / np.maximum(tot0, 1)
    decisive = (tot0 >= 50) & (share0 >= 0.60)
    print(f"  Control (autocatalysis OFF) at t=60: mean tot_R = {tot_ctrl.mean():.2f}, P(tot>=50) = {(tot_ctrl>=50).mean():.3f}")
    print(f"  Heritable bloom at t=60: P(tot>=50) = {(tot0>=50).mean():.3f}, P(decisive >=60% share) = {decisive.mean():.3f}, "
          f"median t_first = {float(np.median(t_first[t_first>=0])):.1f}, mean amplification = {tot0.mean()/max(tot_ctrl.mean(),1e-9):.1f}x")

    # =========================================================================
    # 2. Local Perturbation Sensitivity on Decisive Starts
    # =========================================================================
    idx_dec = np.where(decisive)[0]
    s0_dec = s0[idx_dec]
    w0_dec = w0[idx_dec]
    tf_dec = t_first[idx_dec]
    tot0_dec = tot0[idx_dec]
    N_dec = len(idx_dec)
    early_m = tf_dec <= 2
    late_m = tf_dec >= 6

    near_thresh_10pct = int(((tot0_dec >= 50) & (tot0_dec <= 55)).sum())
    print(f"\n=== 2. Perturbation Sensitivity on {N_dec} Decisive Starts (early t<=2: {int(early_m.sum())}, late t>=6: {int(late_m.sum())}; ZERO replicator injection!) ===")
    print(f"  Threshold-proximity diagnostic (tot0 in [50, 55], within 10% of 50): {near_thresh_10pct}/{N_dec} "
          f"(min={int(tot0_dec.min())}, p5={float(np.percentile(tot0_dec, 5)):.1f}, median={float(np.median(tot0_dec)):.1f})")

    u_a = rng.random((N_dec, L, L))
    sh_a = rng.integers(1, 3, size=(N_dec, L, L), dtype=np.uint8)
    u_b = rng.random((N_dec, L, L))
    fresh_b = make_compact_fuel_start(rng, N_dec, L=L, cloud_w=cloud_w, rho_fuel=rho_fuel)

    n_pr_bio, n_st_bio = min(40, N_dec), 128
    sy_b = rng.integers(0, L, size=n_st_bio); sx_b = rng.integers(0, L, size=n_st_bio)
    bloom_flips, winner_flips = 0, 0
    bloom_flip_by_u = np.zeros(n_pr_bio, dtype=np.int32)
    bloom_flip_pert_tots = []
    for j in range(n_st_bio):
        sp = s0_dec[:n_pr_bio].copy()
        c_val = sp[:, sy_b[j], sx_b[j]]
        sp[:, sy_b[j], sx_b[j]] = np.where(c_val <= HEAT, (c_val + 1) % 3, c_val).astype(np.uint8)
        sf = evolve(sp, t_boom, perm, inv, False)
        cnt = lineage_counts(sf)
        tot = cnt.sum(axis=1)
        win = cnt.argmax(axis=1)
        bf = (tot < 50)
        bloom_flips += int(bf.sum())
        bloom_flip_by_u += bf.astype(np.int32)
        if bf.any():
            bloom_flip_pert_tots.extend(tot[bf].tolist())
        winner_flips += int(((tot < 50) | (win != w0_dec[:n_pr_bio])).sum())
    A_dmg_bloom = (L * L) * (bloom_flips / (n_pr_bio * n_st_bio))
    A_dmg_winner = (L * L) * (winner_flips / (n_pr_bio * n_st_bio))
    n_u_with_bf = int((bloom_flip_by_u > 0).sum())
    tot_of_bf_u = [int(tot0_dec[i]) for i in range(n_pr_bio) if bloom_flip_by_u[i] > 0]
    print(f"  Single-cell backward damage area at t=0 (Channel A): A_dmg(bloom) = {A_dmg_bloom:.1f} cells, A_dmg(specific winner) = {A_dmg_winner:.1f} cells")
    print(f"    (bloom_flips={bloom_flips} came from {n_u_with_bf}/{n_pr_bio} probe starts, unperturbed tot_R={tot_of_bf_u}; "
          f"perturbed tot_R median={float(np.median(bloom_flip_pert_tots)):.1f}, min={int(min(bloom_flip_pert_tots))}, max={int(max(bloom_flip_pert_tots))})")

    print("\n  -- Channel A: {Void, Fuel, Heat}-only flips across ENTIRE 48x48 torus (R_k(0) = I(0) = 0 identically) --")
    print(f"  {'eps':>7s} | {'P(bloom)':>8s} | {'mean tot_R':>10s} | {'P(same winner)':>14s} | {'P(same | early t<=2)':>20s} | {'P(same | late t>=6)':>19s}")
    chanA_rows = []
    for eps in (0.0, 0.001, 0.002, 0.005, 0.01, 0.02, 0.05, 0.10, 0.20, 0.40, 0.67):
        sp = apply_non_replicator_flips(s0_dec, u_a, sh_a, eps)
        assert int((sp >= SEED).sum()) == 0
        sf = evolve(sp, t_boom, perm, inv, False)
        cnt = lineage_counts(sf)
        tot = cnt.sum(axis=1)
        win = cnt.argmax(axis=1)
        same = (tot >= 50) & (win == w0_dec)
        p_bl = float((tot >= 50).mean())
        p_sw = float(same.mean())
        p_early = float(same[early_m].mean()) if early_m.any() else float("nan")
        p_late = float(same[late_m].mean()) if late_m.any() else float("nan")
        chanA_rows.append({"eps": eps, "P_bloom": p_bl, "tot_R": float(tot.mean()),
                           "P_same_winner": p_sw, "P_same_early": p_early, "P_same_late": p_late})
        print(f"  {eps:7.4f} | {p_bl:8.3f} | {float(tot.mean()):10.1f} | {p_sw:14.3f} | {p_early:20.3f} | {p_late:19.3f}")

    print("\n  -- Channel B: Macrostate-preserving cloud resampling (strictly {Void, Fuel} at rho_F=0.20; eps=1 is independent start) --")
    print(f"  {'eps':>7s} | {'P(bloom)':>8s} | {'mean tot_R':>10s} | {'P(same winner)':>14s} | {'P(same | early t<=2)':>20s} | {'P(same | late t>=6)':>19s}")
    chanB_rows = []
    for eps in (0.0, 0.002, 0.005, 0.01, 0.02, 0.05, 0.10, 0.20, 0.50, 1.00):
        sp = apply_macrostate_resample(s0_dec, u_b, fresh_b, cloud_mask, eps)
        assert int((sp >= HEAT).sum()) == 0
        sf = evolve(sp, t_boom, perm, inv, False)
        cnt = lineage_counts(sf)
        tot = cnt.sum(axis=1)
        win = cnt.argmax(axis=1)
        same = (tot >= 50) & (win == w0_dec)
        p_bl = float((tot >= 50).mean())
        p_sw = float(same.mean())
        p_early = float(same[early_m].mean()) if early_m.any() else float("nan")
        p_late = float(same[late_m].mean()) if late_m.any() else float("nan")
        chanB_rows.append({"eps": eps, "P_bloom": p_bl, "tot_R": float(tot.mean()),
                           "P_same_winner": p_sw, "P_same_early": p_early, "P_same_late": p_late})
        print(f"  {eps:7.4f} | {p_bl:8.3f} | {float(tot.mean()):10.1f} | {p_sw:14.3f} | {p_early:20.3f} | {p_late:19.3f}")

    # =========================================================================
    # 3. Plant-and-Reverse Tables: Tsirelson Bell vs. Local (S=2) vs. Random (S~0)
    # =========================================================================
    print("\n=== 3. Plant-and-Reverse Tables: Tsirelson Bell vs. Local (S=2) vs. Random (S~0) (N=1600) ===")
    N_bell = 1600
    s_bg = make_compact_fuel_start(rng, N_bell, L=L, cloud_w=cloud_w, rho_fuel=rho_fuel)
    s_boom = evolve(s_bg, t_boom, perm, inv, False)

    W_BLK = 8
    pX, pY, pA, pB = (8, 8), (32, 32), (8, 32), (32, 8)
    pos_list = (pX, pY, pA, pB)

    bg_diag = background_diagnostics(s_boom, pos_list, w=W_BLK)
    print(f"  Unplanted background readout diagnostics (8x8 occupancy parity, N={N_bell}):")
    m = bg_diag["marginals"]
    pc = bg_diag["pair_corrs"]
    print(f"    Marginals P(bit=1): X={m['X']:.4f}, Y={m['Y']:.4f}, A={m['A']:.4f}, B={m['B']:.4f} (SE = {0.5/math.sqrt(N_bell):.4f})")
    print(f"    Pairwise E[(-1)^(u^v)]: XY={pc['XY']:+.4f}, XA={pc['XA']:+.4f}, XB={pc['XB']:+.4f}, YA={pc['YA']:+.4f}, YB={pc['YB']:+.4f}, AB={pc['AB']:+.4f} (SE = {1.0/math.sqrt(N_bell):.4f})")
    print(f"    Background CHSH S_bg = {bg_diag['S_bg']:+.4f} +/- {bg_diag['S_bg_se']:.4f} (z = {bg_diag['S_bg']/bg_diag['S_bg_se']:+.2f})")

    def read_tuple(st):
        return (
            block_occ_parity(st, pX[0], pX[1], w=W_BLK),
            block_occ_parity(st, pY[0], pY[1], w=W_BLK),
            block_occ_parity(st, pA[0], pA[1], w=W_BLK),
            block_occ_parity(st, pB[0], pB[1], w=W_BLK),
        )

    def build_target(bits_tuple):
        tgt = s_boom.copy()
        for pos, b in zip(pos_list, bits_tuple):
            plant_block_bit(tgt, pos[0], pos[1], b, w=W_BLK)
        return tgt

    tables = {
        "tsirelson": sample_tsirelson_table(rng, N_bell),
        "local": sample_local_table(rng, N_bell),
        "random": sample_random_table(rng, N_bell),
    }
    targets = {k: build_target(v) for k, v in tables.items()}
    S0_map = {}
    for name, bits in tables.items():
        S_val, S_se = chsh_with_se(*bits)
        S0_map[name] = S_val
        print(f"  Planted {name:>9s}: S_0 = {S_val:+.4f} +/- {S_se:.4f}")

    CHSH_THRESH = {"tsirelson": 2.10, "local": 2.00 * (2.10 / (2.0 * math.sqrt(2.0))), "random": None}
    SURV_THRESH = 0.75

    ts_pullback = (1, 2, 4, 8, 12, 16, 24, 40, 60)
    results_by_table = {k: [] for k in tables}
    macro_checks = {}

    for name in ("tsirelson", "local", "random"):
        tgt = targets[name]
        b_ref_full = tables[name]
        chsh_th = CHSH_THRESH[name]
        print(f"\n  -- Table: {name.upper()} (S_0 = {S0_map[name]:+.4f}, CHSH_th = {chsh_th if chsh_th else 'N/A'}, tuple_surv_th = {SURV_THRESH:.2f}) --")
        hdr_chsh = "eps_*^CHSH (Ch A)" if chsh_th else "eps_*^CHSH (N/A) "
        print(f"  {'t':>3s} | {'A_dmg (Ch A)':>12s} | {'eps_*^surv':>10s} | {'eps_s*A':>8s} | {hdr_chsh:>17s} | {'eps_c*A':>8s}")

        for t in ts_pullback:
            s_init = evolve(tgt, t, perm, inv, inverse=True)
            assert np.array_equal(evolve(s_init, t, perm, inv, inverse=False), tgt)

            if t == t_boom:
                macro_checks[name] = macrostate_check(s_init, s_bg, cloud_mask)

            n_pr, n_st = 20, 128
            ref_pr = np.stack([b[:n_pr] for b in b_ref_full], axis=1)
            sy = rng.integers(0, L, size=n_st); sx = rng.integers(0, L, size=n_st)
            hits_A = 0
            for j in range(n_st):
                spA = s_init[:n_pr].copy()
                c_val = spA[:, sy[j], sx[j]]
                spA[:, sy[j], sx[j]] = np.where(c_val <= HEAT, (c_val + 1) % 3, c_val).astype(np.uint8)
                sfA = evolve(spA, t, perm, inv, inverse=False)
                curA = np.stack(read_tuple(sfA), axis=1)
                hits_A += int(np.any(curA != ref_pr, axis=1).sum())
            A_dmg = (L * L) * (hits_A / (n_pr * n_st))

            u_b_noise = rng.random((N_bell, L, L))
            sh12 = rng.integers(1, 3, size=(N_bell, L, L), dtype=np.uint8)

            lo, hi = 0.0, (0.04 if t <= 4 else 0.006)
            for _ in range(13):
                mid = 0.5 * (lo + hi)
                sf = evolve(apply_non_replicator_flips(s_init, u_b_noise, sh12, mid), t, perm, inv, inverse=False)
                tx, ty, ta, tb = read_tuple(sf)
                surv = float(((tx == b_ref_full[0]) & (ty == b_ref_full[1]) & (ta == b_ref_full[2]) & (tb == b_ref_full[3])).mean())
                if surv >= SURV_THRESH:
                    lo = mid
                else:
                    hi = mid
            eps_surv = 0.5 * (lo + hi)

            eps_chsh = None
            if chsh_th is not None:
                lo, hi = 0.0, (0.04 if t <= 4 else 0.006)
                for _ in range(13):
                    mid = 0.5 * (lo + hi)
                    sf = evolve(apply_non_replicator_flips(s_init, u_b_noise, sh12, mid), t, perm, inv, inverse=False)
                    S_cur, _ = chsh_with_se(*read_tuple(sf))
                    if S_cur >= chsh_th:
                        lo = mid
                    else:
                        hi = mid
                eps_chsh = 0.5 * (lo + hi)

            row = {
                "t": t,
                "A_dmg_ChA": A_dmg,
                "eps_surv_ChA": eps_surv,
                "eps_surv_x_A": eps_surv * A_dmg,
                "eps_chsh_ChA": eps_chsh,
                "eps_chsh_x_A": (eps_chsh * A_dmg) if eps_chsh is not None else None,
            }
            results_by_table[name].append(row)
            c_str = f"{eps_chsh:17.6f} | {eps_chsh*A_dmg:8.3f}" if eps_chsh is not None else f"{'N/A':>17s} | {'N/A':>8s}"
            print(f"  {t:3d} | {A_dmg:12.1f} | {eps_surv:10.6f} | {eps_surv*A_dmg:8.3f} | {c_str}")

    print("\n=== 4. Macrostate Membership Check at t = 60 (pure-fuel macrostate: {Void, Fuel} in cloud, Void outside) ===")
    for name in ("tsirelson", "local", "random"):
        mc = macro_checks[name]
        print(f"  {name:>9s}: {mc['mean_violating_cells']:.1f}/{mc['total_cells']} violating cells "
              f"(frac outside macrostate = {mc['frac_universes_outside_macrostate']:.3f}); "
              f"outside non-void = {mc['mean_nonvoid_outside_cloud']:.1f} (fuel_out={mc['mean_fuel_outside_cloud']:.1f}), "
              f"in-cloud W/I/R = {mc['mean_heat_seed_repl_inside_cloud']:.1f} "
              f"[tot W={mc['mean_heat_total']:.1f}, I={mc['mean_seed_total']:.1f}, R={mc['mean_repl_total']:.1f}], "
              f"Hamming(s_init, s_bg) = {mc['mean_hamming_from_s_bg']:.1f}")

    if args.save:
        out = {
            "bio_trace": bio_trace,
            "decisive_count": int(N_dec),
            "early_count": int(early_m.sum()),
            "late_count": int(late_m.sum()),
            "threshold_proximity": {
                "within_10pct_of_50": near_thresh_10pct,
                "min_tot_R": int(tot0_dec.min()),
                "p5_tot_R": float(np.percentile(tot0_dec, 5)),
                "median_tot_R": float(np.median(tot0_dec)),
                "probe_starts_with_bloom_flip": n_u_with_bf,
                "probe_tot_R_with_bloom_flip": tot_of_bf_u,
                "probe_perturbed_tot_R_median": float(np.median(bloom_flip_pert_tots)) if bloom_flip_pert_tots else None,
            },
            "A_dmg_bloom": A_dmg_bloom,
            "A_dmg_winner": A_dmg_winner,
            "channel_A": chanA_rows,
            "channel_B": chanB_rows,
            "background_diagnostics": bg_diag,
            "S0_planted": S0_map,
            "CHSH_thresholds": CHSH_THRESH,
            "tuple_survival_threshold": SURV_THRESH,
            "planted_tables": results_by_table,
            "macrostate_check_t60": macro_checks,
        }
        with open(args.save, "w") as fp:
            json.dump(out, fp, indent=2)
        print(f"\nSaved {args.save} in {time.time() - t0:.1f} s.")
    else:
        print(f"\nCompleted in {time.time() - t0:.1f} s.")


if __name__ == "__main__":
    main()
