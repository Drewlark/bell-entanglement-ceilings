"""Generic shared-past scrambling, chaotic emitters, and back-propagated starts in 2D Q2R.

Self-contained (numpy only). Run from anywhere:
    python3 verification/emulators/scrambling_q2r.py

Reproduces all figures in notes/NOTE_scrambling_and_emitters.md:
  1. Generic shared-past correlation in an exact reversible 2D Q2R torus (32x32, N = 6000):
     conserved 4x4 bond energy vs. single microscopic spin and 2x2 parity at separation d = 16.
  2. Back-propagated Tsirelson trial in 2D Q2R (32x32, N = 2400) vs. ballistic control:
     initial-slice flip tolerance eps_*(t) and backward damage-cone area A_dmg(t), verifying
     eps_*(t) * A_dmg(t) ~ 0.22 (O(1) tolerated defects in the entire backward light cone).
  3. Chaotic emitters (two 16x16 Q2R patches, N = 6000) feeding a noiseless 1D ballistic
     channel (flight time t_prop = 50): raw local energy vs. locally calibrated colour
     (thresholded against each emitter's own conserved mean) vs. microscopic spin, plus
     back-propagated emitter precision eps_*(t_emit) vs. emitter scrambling time t_emit.
"""
import json
import math
import sys
import time
from pathlib import Path
import numpy as np


def q2r_step(state, odd_first=False):
    """One full reversible 2D Q2R step on batch of (N, L, L) uint8 spins in {0, 1}.
    A spin flips iff the sum of its 4 von Neumann neighbors equals 2.
    Because each sublattice update is an involution, odd_first=True is the exact inverse."""
    s = state.copy()
    L = s.shape[1]
    yy, xx = np.ogrid[:L, :L]
    m_even = ((yy + xx) & 1) == 0
    m_odd = ~m_even
    order = (m_odd, m_even) if odd_first else (m_even, m_odd)
    for mask in order:
        nb = (
            np.roll(s, 1, axis=1)
            + np.roll(s, -1, axis=1)
            + np.roll(s, 1, axis=2)
            + np.roll(s, -1, axis=2)
        )
        flip = (nb == 2) & mask[None, :, :]
        s ^= flip.astype(np.uint8)
    return s


def q2r_evolve(state, steps, inverse=False):
    s = state.copy()
    for _ in range(steps):
        s = q2r_step(s, odd_first=inverse)
    return s


def local_bond_energy(state, y0, x0, w=4):
    L = state.shape[1]
    ys = (np.arange(w) + y0) % L
    xs = (np.arange(w) + x0) % L
    s0 = state[:, ys[:, None], xs[None, :]]
    sr = state[:, ys[:, None], ((xs + 1) % L)[None, :]]
    sd = state[:, ((ys + 1) % L)[:, None], xs[None, :]]
    return (s0 ^ sr).sum(axis=(1, 2)) + (s0 ^ sd).sum(axis=(1, 2))


def total_bond_energy(state):
    s = state
    eh = (s ^ np.roll(s, -1, axis=2)).sum(axis=(1, 2))
    ev = (s ^ np.roll(s, -1, axis=1)).sum(axis=(1, 2))
    return eh + ev


def binary_mi(a, b):
    """Empirical mutual information I(a : b) in bits plus Miller-Madow bias correction."""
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
    mm_corr = max(0.0, mi - 1.0 / (2.0 * n * math.log(2.0)))
    return mi, mm_corr


def sample_tsirelson_table(rng, N):
    X = rng.integers(0, 2, size=N, dtype=np.uint8)
    Y = rng.integers(0, 2, size=N, dtype=np.uint8)
    A = rng.integers(0, 2, size=N, dtype=np.uint8)
    p_win = (2.0 + math.sqrt(2.0)) / 4.0
    win = (rng.random(N) < p_win).astype(np.uint8)
    B = A ^ (X & Y) ^ (1 - win)
    return X, Y, A, B


def chsh_from_samples(X, Y, A, B):
    prod = 1.0 - 2.0 * (A ^ B).astype(np.float64)
    S = 0.0
    for x in (0, 1):
        for y in (0, 1):
            m = (X == x) & (Y == y)
            sign = -1.0 if (x == 1 and y == 1) else 1.0
            S += sign * float(prod[m].mean())
    return S


def ballistic_flight(packet, t_prop):
    buf = np.zeros((len(packet), t_prop + 1), dtype=np.uint8)
    buf[:, 0] = packet
    for _ in range(t_prop):
        buf = np.roll(buf, 1, axis=1)
    return buf[:, t_prop]


def run_generic_torus():
    L, N = 32, 6000
    rng = np.random.default_rng(2026)
    times = [0, 1, 2, 4, 8, 16, 32, 64, 128]
    results = {}
    for name in ("macro_energy_mixture", "cold_domain_global_sign"):
        if name == "macro_energy_mixture":
            theta = rng.integers(0, 2, size=N)
            probs = np.where(theta == 0, 0.18, 0.45)[:, None, None]
            s = (rng.random((N, L, L)) < probs).astype(np.uint8)
        else:
            sigma = rng.integers(0, 2, size=N)[:, None, None].astype(np.uint8)
            s = sigma ^ (rng.random((N, L, L)) < 0.22).astype(np.uint8)

        assert np.array_equal(s[:8], q2r_evolve(q2r_evolve(s[:8], 5, False), 5, True))
        rows = []
        t_cur = 0
        for t in times:
            if t > t_cur:
                s = q2r_evolve(s, t - t_cur, inverse=False)
                t_cur = t
            eA = local_bond_energy(s, 0, 0, w=4)
            eB = local_bond_energy(s, 16, 16, w=4)
            med = np.median(np.concatenate([eA, eB]))
            _, mi_E = binary_mi((eA > med).astype(np.uint8), (eB > med).astype(np.uint8))
            _, mi_s = binary_mi(s[:, 0, 0], s[:, 16, 16])
            pA = s[:, 0, 0] ^ s[:, 0, 1] ^ s[:, 1, 0] ^ s[:, 1, 1]
            pB = s[:, 16, 16] ^ s[:, 16, 17] ^ s[:, 17, 16] ^ s[:, 17, 17]
            _, mi_p = binary_mi(pA, pB)
            mi_null, _ = binary_mi(pA, pB[rng.permutation(N)])
            rows.append({"t": t, "I_hydro_E": mi_E, "I_single_spin": mi_s,
                         "I_parity_2x2": mi_p, "null_floor": mi_null})
        results[name] = rows
    return results


def run_backprop_torus():
    L, N = 32, 2400
    rng = np.random.default_rng(777)
    bg = q2r_evolve((rng.random((N, L, L)) < 0.25).astype(np.uint8), 40, inverse=False)
    X0, Y0, A0, B0 = sample_tsirelson_table(rng, N)
    S_planted = chsh_from_samples(X0, Y0, A0, B0)
    target = bg.copy()
    target[:, 0, 0], target[:, 0, 1] = X0, A0
    target[:, 16, 16], target[:, 16, 17] = Y0, B0

    rows = []
    for t in (1, 2, 4, 8, 12, 16, 24, 32):
        s0 = q2r_evolve(target, t, inverse=True)
        sf0 = q2r_evolve(s0, t, inverse=False)
        assert abs(chsh_from_samples(sf0[:, 0, 0], sf0[:, 16, 16], sf0[:, 0, 1], sf0[:, 16, 17]) - S_planted) < 1e-12

        n_probe, n_sites = 24, 128
        ref_4 = np.stack([target[:n_probe, 0, 0], target[:n_probe, 0, 1],
                          target[:n_probe, 16, 16], target[:n_probe, 16, 17]], axis=1)
        sy = rng.integers(0, L, size=n_sites)
        sx = rng.integers(0, L, size=n_sites)
        hits = 0
        for j in range(n_sites):
            sp = s0[:n_probe].copy()
            sp[:, sy[j], sx[j]] ^= 1
            sfp = q2r_evolve(sp, t, inverse=False)
            cur_4 = np.stack([sfp[:, 0, 0], sfp[:, 0, 1], sfp[:, 16, 16], sfp[:, 16, 17]], axis=1)
            hits += int(np.any(cur_4 != ref_4, axis=1).sum())
        area_eff = (L * L) * (hits / (n_probe * n_sites))

        u_noise = rng.random((N, L, L))
        lo, hi = 0.0, 0.25
        for _ in range(14):
            mid = 0.5 * (lo + hi)
            sf = q2r_evolve(s0 ^ (u_noise < mid).astype(np.uint8), t, inverse=False)
            if chsh_from_samples(sf[:, 0, 0], sf[:, 16, 16], sf[:, 0, 1], sf[:, 16, 17]) >= 2.1:
                lo = mid
            else:
                hi = mid
        eps_star = 0.5 * (lo + hi)
        rows.append({"t": t, "eps_star": eps_star, "area_eff": area_eff, "eps_times_area": eps_star * area_eff})

    u_ctrl = rng.random((N, 4))
    lo, hi = 0.0, 0.25
    for _ in range(14):
        mid = 0.5 * (lo + hi)
        if chsh_from_samples(X0 ^ (u_ctrl[:, 0] < mid).astype(np.uint8),
                             Y0 ^ (u_ctrl[:, 2] < mid).astype(np.uint8),
                             A0 ^ (u_ctrl[:, 1] < mid).astype(np.uint8),
                             B0 ^ (u_ctrl[:, 3] < mid).astype(np.uint8)) >= 2.1:
            lo = mid
        else:
            hi = mid
    return {"S_planted": S_planted, "ballistic_eps_star": 0.5 * (lo + hi), "rows": rows}


def run_chaotic_emitters():
    Le, N, t_prop = 16, 4000, 50
    rng = np.random.default_rng(2026)

    # 3a. Correlated local energy fluctuations with EQUAL global means (nonzero I_calib_colour at t=0!)
    t_emits = [0, 1, 2, 4, 8, 16, 32, 64, 128, 256]
    fluct_out = {}
    for mode in ("hotspot_4x4_swap", "half_emitter_dipole"):
        theta = rng.integers(0, 2, size=N)
        m0 = theta == 0
        m1 = ~m0
        if mode == "hotspot_4x4_swap":
            pA = np.full((N, Le, Le), 0.25)
            pB = np.full((N, Le, Le), 0.25)
            pA[m0, 0:4, 0:4] = 0.50; pA[m0, 8:12, 8:12] = 0.04
            pA[m1, 0:4, 0:4] = 0.04; pA[m1, 8:12, 8:12] = 0.50
            pB[m0, 0:4, 0:4] = 0.50; pB[m0, 8:12, 8:12] = 0.04
            pB[m1, 0:4, 0:4] = 0.04; pB[m1, 8:12, 8:12] = 0.50
        else:
            pA = np.empty((N, Le, Le))
            pB = np.empty((N, Le, Le))
            pA[m0, 0:8, :] = 0.45; pA[m0, 8:16, :] = 0.12
            pA[m1, 0:8, :] = 0.12; pA[m1, 8:16, :] = 0.45
            pB[m0, 0:8, :] = 0.45; pB[m0, 8:16, :] = 0.12
            pB[m1, 0:8, :] = 0.12; pB[m1, 8:16, :] = 0.45

        eA = (rng.random((N, Le, Le)) < pA).astype(np.uint8)
        eB = (rng.random((N, Le, Le)) < pB).astype(np.uint8)
        EtA = total_bond_energy(eA)
        EtB = total_bond_energy(eB)
        gmed_tot = float(np.median(np.concatenate([EtA, EtB])))
        _, mi_tot = binary_mi((EtA > gmed_tot).astype(np.uint8), (EtB > gmed_tot).astype(np.uint8))

        rows = []
        t_cur = 0
        for te in t_emits:
            if te > t_cur:
                eA = q2r_evolve(eA, te - t_cur, inverse=False)
                eB = q2r_evolve(eB, te - t_cur, inverse=False)
                t_cur = te
            assert np.array_equal(total_bond_energy(eA), EtA)
            assert np.array_equal(total_bond_energy(eB), EtB)
            locA = local_bond_energy(eA, 0, 0, w=4).astype(np.float64)
            locB = local_bond_energy(eB, 0, 0, w=4).astype(np.float64)
            ownA = EtA.astype(np.float64) * (16.0 / (Le * Le))
            ownB = EtB.astype(np.float64) * (16.0 / (Le * Le))
            gmed = float(np.median(np.concatenate([locA, locB])))
            rawA = ballistic_flight((locA > gmed).astype(np.uint8), t_prop)
            rawB = ballistic_flight((locB > gmed).astype(np.uint8), t_prop)
            jitA = rng.uniform(-1e-6, 1e-6, size=N)
            jitB = rng.uniform(-1e-6, 1e-6, size=N)
            calA = ballistic_flight((locA + jitA > ownA).astype(np.uint8), t_prop)
            calB = ballistic_flight((locB + jitB > ownB).astype(np.uint8), t_prop)
            assert np.array_equal(rawA, (locA > gmed).astype(np.uint8))
            _, mi_raw = binary_mi(rawA, rawB)
            _, mi_cal = binary_mi(calA, calB)
            mi_null, _ = binary_mi(calA, calB[rng.permutation(N)])
            rows.append({"t_emit": te, "I_raw_energy": mi_raw, "I_calib_colour": mi_cal, "null_floor": mi_null})
        fluct_out[mode] = {"I_total_E_check": mi_tot, "rows": rows}

    # 3b. Temperature sweep across Q2R's freezing/ordering transition (p = 0.06..0.45)
    rng_t = np.random.default_rng(1337)
    ps = [0.06, 0.10, 0.14, 0.18, 0.22, 0.30, 0.45]
    ts_sw = [0, 4, 16, 64, 256]
    temp_out = {}
    for p in ps:
        sigma = rng_t.integers(0, 2, size=N)[:, None, None].astype(np.uint8)
        eA = sigma ^ (rng_t.random((N, Le, Le)) < p).astype(np.uint8)
        eB = sigma ^ (rng_t.random((N, Le, Le)) < p).astype(np.uint8)
        p_hi, p_lo = min(0.50, p + 0.18), max(0.01, p - 0.18)
        theta = rng_t.integers(0, 2, size=N)
        m0 = theta == 0; m1 = ~m0
        pAf = np.full((N, Le, Le), p); pBf = np.full((N, Le, Le), p)
        pAf[m0, 0:4, 0:4] = p_hi; pAf[m0, 8:12, 8:12] = p_lo
        pAf[m1, 0:4, 0:4] = p_lo; pAf[m1, 8:12, 8:12] = p_hi
        pBf[m0, 0:4, 0:4] = p_hi; pBf[m0, 8:12, 8:12] = p_lo
        pBf[m1, 0:4, 0:4] = p_lo; pBf[m1, 8:12, 8:12] = p_hi
        fA = (rng_t.random((N, Le, Le)) < pAf).astype(np.uint8)
        fB = (rng_t.random((N, Le, Le)) < pBf).astype(np.uint8)
        EtAf = total_bond_energy(fA).astype(np.float64) * (16.0 / (Le * Le))
        EtBf = total_bond_energy(fB).astype(np.float64) * (16.0 / (Le * Le))

        rows = []
        t_cur = 0
        for te in ts_sw:
            if te > t_cur:
                eA = q2r_evolve(eA, te - t_cur, inverse=False)
                eB = q2r_evolve(eB, te - t_cur, inverse=False)
                fA = q2r_evolve(fA, te - t_cur, inverse=False)
                fB = q2r_evolve(fB, te - t_cur, inverse=False)
                t_cur = te
            _, mi_spin = binary_mi(eA[:, 0, 0], eB[:, 0, 0])
            pmA, pmB = eA[:, 0:4, 0:4].mean(axis=(1, 2)), eB[:, 0:4, 0:4].mean(axis=(1, 2))
            omA, omB = eA.mean(axis=(1, 2)), eB.mean(axis=(1, 2))
            jA = rng_t.uniform(-1e-6, 1e-6, size=N); jB = rng_t.uniform(-1e-6, 1e-6, size=N)
            _, mi_cal_spin = binary_mi((pmA + jA > omA).astype(np.uint8), (pmB + jB > omB).astype(np.uint8))
            locAf = local_bond_energy(fA, 0, 0, w=4).astype(np.float64)
            locBf = local_bond_energy(fB, 0, 0, w=4).astype(np.float64)
            _, mi_cal_col = binary_mi((locAf + jA > EtAf).astype(np.uint8), (locBf + jB > EtBf).astype(np.uint8))
            rows.append({"t_emit": te, "I_micro_spin": mi_spin,
                         "I_calib_spin": mi_cal_spin, "I_calib_colour": mi_cal_col})
        temp_out[p] = rows

    # 3c. Back-propagated emitter start
    N2 = 2400
    rng2 = np.random.default_rng(999)
    eA_bg = q2r_evolve((rng2.random((N2, Le, Le)) < 0.25).astype(np.uint8), 30, inverse=False)
    eB_bg = q2r_evolve((rng2.random((N2, Le, Le)) < 0.25).astype(np.uint8), 30, inverse=False)
    X0, Y0, A0, B0 = sample_tsirelson_table(rng2, N2)
    S_planted = chsh_from_samples(X0, Y0, A0, B0)
    tA, tB = eA_bg.copy(), eB_bg.copy()
    tA[:, 0, 0], tA[:, 0, 1] = X0, A0
    tB[:, 0, 0], tB[:, 0, 1] = Y0, B0

    bp_rows = []
    for te in (0, 1, 2, 4, 8, 12, 16, 24):
        sA0 = q2r_evolve(tA, te, inverse=True)
        sB0 = q2r_evolve(tB, te, inverse=True)
        fA0 = q2r_evolve(sA0, te, inverse=False)
        fB0 = q2r_evolve(sB0, te, inverse=False)
        S_rec = chsh_from_samples(ballistic_flight(fA0[:, 0, 0], t_prop),
                                  ballistic_flight(fB0[:, 0, 0], t_prop),
                                  ballistic_flight(fA0[:, 0, 1], t_prop),
                                  ballistic_flight(fB0[:, 0, 1], t_prop))
        assert abs(S_rec - S_planted) < 1e-12

        n_probe, n_sites = 24, 96
        ref = np.stack([tA[:n_probe, 0, 0], tA[:n_probe, 0, 1],
                        tB[:n_probe, 0, 0], tB[:n_probe, 0, 1]], axis=1)
        which = rng2.integers(0, 2, size=n_sites)
        sy = rng2.integers(0, Le, size=n_sites)
        sx = rng2.integers(0, Le, size=n_sites)
        hits = 0
        for j in range(n_sites):
            if which[j] == 0:
                pA = sA0[:n_probe].copy(); pA[:, sy[j], sx[j]] ^= 1
                fA = q2r_evolve(pA, te, inverse=False)
                cur = np.stack([fA[:, 0, 0], fA[:, 0, 1], tB[:n_probe, 0, 0], tB[:n_probe, 0, 1]], axis=1)
            else:
                pB = sB0[:n_probe].copy(); pB[:, sy[j], sx[j]] ^= 1
                fB = q2r_evolve(pB, te, inverse=False)
                cur = np.stack([tA[:n_probe, 0, 0], tA[:n_probe, 0, 1], fB[:, 0, 0], fB[:, 0, 1]], axis=1)
            hits += int(np.any(cur != ref, axis=1).sum())
        area_eff = (2 * Le * Le) * (hits / (n_probe * n_sites))

        uA = rng2.random((N2, Le, Le))
        uB = rng2.random((N2, Le, Le))
        lo, hi = 0.0, 0.25
        for _ in range(14):
            mid = 0.5 * (lo + hi)
            fA = q2r_evolve(sA0 ^ (uA < mid).astype(np.uint8), te, inverse=False)
            fB = q2r_evolve(sB0 ^ (uB < mid).astype(np.uint8), te, inverse=False)
            if chsh_from_samples(fA[:, 0, 0], fB[:, 0, 0], fA[:, 0, 1], fB[:, 0, 1]) >= 2.1:
                lo = mid
            else:
                hi = mid
        eps_star = 0.5 * (lo + hi)
        bp_rows.append({"t_emit": te, "eps_star": eps_star,
                        "emitter_dmg_area": area_eff, "eps_times_area": eps_star * area_eff})
    return fluct_out, temp_out, {"S_planted": S_planted, "t_prop": t_prop, "rows": bp_rows}


def run_within_universe_tests():
    """Single-universe (within-run) time-series statistics calibrated to each universe's own
    within-run median, replacing across-universe ensemble MI:
      (4a) Temperature sweep p in {0.06, 0.10, 0.14, 0.18, 0.22, 0.30} (L=16, W_run=512, Nu=120)
           with exact autocorrelation-preserving cross-universe null (A[u] vs B[(u+1)%Nu]).
      (4b) Emitter size L in {8, 16, 24, 32, 48, 64} vs fixed calibration window W_run=256 (Nu=80)
           for a centered k=1 energy dipole (tau(L) ~ L^2 sweeping from tau << W to tau > W)."""
    def h2(p):
        return 0.0 if p <= 0.0 or p >= 1.0 else -(p * math.log2(p) + (1.0 - p) * math.log2(1.0 - p))

    # 4a. Single-universe temperature sweep (verifies p = 0.06's 0.333-bit ensemble MI vanishes within a run!)
    Le, Nu1, W1 = 16, 120, 512
    rng1 = np.random.default_rng(2026)
    temp_rows = []
    for p in (0.06, 0.10, 0.14, 0.18, 0.22, 0.30):
        p_hi, p_lo = min(0.50, p + 0.18), max(0.01, p - 0.18)
        theta = rng1.integers(0, 2, size=Nu1)
        m0 = theta == 0; m1 = ~m0
        pA = np.full((Nu1, Le, Le), p); pB = np.full((Nu1, Le, Le), p)
        pA[m0, 0:4, 0:4] = p_hi; pA[m0, 8:12, 8:12] = p_lo
        pA[m1, 0:4, 0:4] = p_lo; pA[m1, 8:12, 8:12] = p_hi
        pB[m0, 0:4, 0:4] = p_hi; pB[m0, 8:12, 8:12] = p_lo
        pB[m1, 0:4, 0:4] = p_lo; pB[m1, 8:12, 8:12] = p_hi
        eA = (rng1.random((Nu1, Le, Le)) < pA).astype(np.uint8)
        eB = (rng1.random((Nu1, Le, Le)) < pB).astype(np.uint8)

        EA1 = np.empty((Nu1, W1)); EB1 = np.empty((Nu1, W1))
        for t in range(2 * W1):
            if t >= W1:
                EA1[:, t - W1] = local_bond_energy(eA, 0, 0, w=4)
                EB1[:, t - W1] = local_bond_energy(eB, 0, 0, w=4)
            eA = q2r_step(eA); eB = q2r_step(eB)

        XA = np.empty((Nu1, W1), dtype=np.uint8); XB = np.empty((Nu1, W1), dtype=np.uint8)
        for u in range(Nu1):
            a = EA1[u] + rng1.uniform(-1e-6, 1e-6, size=W1)
            b = EB1[u] + rng1.uniform(-1e-6, 1e-6, size=W1)
            XA[u] = (a > np.median(a)).astype(np.uint8)
            XB[u] = (b > np.median(b)).astype(np.uint8)
        same_mi, cross_mi, rs = [], [], []
        for u in range(Nu1):
            v = (u + 1) % Nu1
            ms, _ = binary_mi(XA[u], XB[u])
            mc, _ = binary_mi(XA[u], XB[v])
            same_mi.append(ms); cross_mi.append(mc)
            rs.append(float(np.mean((2.0 * XA[u] - 1.0) * (2.0 * XB[u] - 1.0))))
        diff = np.array(same_mi) - np.array(cross_mi)
        temp_rows.append({
            "p": p,
            "I_same": float(np.mean(same_mi)),
            "I_cross_null": float(np.mean(cross_mi)),
            "I_excess": float(np.mean(diff)),
            "I_excess_se": float(np.std(diff, ddof=1) / math.sqrt(Nu1)),
            "r_same": float(np.mean(rs)),
            "r_se": float(np.std(rs, ddof=1) / math.sqrt(Nu1)),
            "var_within_time": float(np.mean(np.var(EA1, axis=1))),
            "var_across_univ": float(np.var(np.mean(EA1, axis=1))),
        })

    # 4b. Emitter size L vs fixed calibration window W_run = 256 (centered k = 1 dipole)
    Nu2, W2 = 80, 256
    rng2 = np.random.default_rng(777)
    size_rows = []
    for L in (8, 16, 24, 32, 48, 64):
        half = L // 2; y0 = max(0, L // 4 - 2)
        theta = rng2.integers(0, 2, size=Nu2); m0 = theta == 0; m1 = ~m0
        pA = np.empty((Nu2, L, L)); pB = np.empty((Nu2, L, L))
        pA[m0, :half, :] = 0.45; pA[m0, half:, :] = 0.12; pA[m1, :half, :] = 0.12; pA[m1, half:, :] = 0.45
        pB[m0, :half, :] = 0.45; pB[m0, half:, :] = 0.12; pB[m1, :half, :] = 0.12; pB[m1, half:, :] = 0.45
        eA = (rng2.random((Nu2, L, L)) < pA).astype(np.uint8)
        eB = (rng2.random((Nu2, L, L)) < pB).astype(np.uint8)
        EA0 = np.empty((Nu2, W2)); EB0 = np.empty((Nu2, W2))
        EA1 = np.empty((Nu2, W2)); EB1 = np.empty((Nu2, W2))
        dip = np.empty(2 * W2)
        for t in range(2 * W2):
            la = local_bond_energy(eA, y0, 0, w=4); lb = local_bond_energy(eB, y0, 0, w=4)
            dip[t] = 0.5 * ((la[m0].mean() - la[m1].mean()) + (lb[m0].mean() - lb[m1].mean()))
            if t < W2:
                EA0[:, t] = la; EB0[:, t] = lb
            else:
                EA1[:, t - W2] = la; EB1[:, t - W2] = lb
            eA = q2r_step(eA); eB = q2r_step(eB)
        below = np.where(dip <= dip[0] / math.e)[0]
        tau = int(below[0]) if len(below) > 0 else 2 * W2

        def eval_win(A, B):
            rs, r_hp = [], []
            for u in range(Nu2):
                a = A[u] + rng2.uniform(-1e-6, 1e-6, size=W2)
                b = B[u] + rng2.uniform(-1e-6, 1e-6, size=W2)
                sa = np.where(a > np.median(a), 1.0, -1.0)
                sb = np.where(b > np.median(b), 1.0, -1.0)
                rs.append(float(np.mean(sa * sb)))
                da = np.where(np.diff(a) > 0.0, 1.0, -1.0)
                db = np.where(np.diff(b) > 0.0, 1.0, -1.0)
                r_hp.append(float(np.mean(da * db)))
            rm = float(np.mean(rs)); rse = float(np.std(rs, ddof=1) / math.sqrt(Nu2))
            rh = float(np.mean(r_hp))
            return rm, rse, 1.0 - h2(0.5 * (1.0 + abs(rm))), rh

        r0, s0, i0, h0 = eval_win(EA0, EB0)
        r1, s1, i1, h1 = eval_win(EA1, EB1)
        size_rows.append({
            "L": L, "tau_1e": tau,
            "r_0_256": r0, "r_0_se": s0, "I_drift_0_256": i0, "hp_r_0_256": h0,
            "r_256_512": r1, "r_1_se": s1, "I_drift_256_512": i1, "hp_r_256_512": h1,
        })
    return temp_rows, size_rows


def main():
    t0 = time.time()
    print("=== 1. Generic shared-past correlation on 32x32 2D Q2R torus (N=6000) ===")
    p1 = run_generic_torus()
    for name, rows in p1.items():
        print(f"\n  Start: {name}  (CHSH thresholds: I_R = 0.0463, I_C = 0.0802 bits)")
        print(f"  {'t':>4s} | {'I_hydro(4x4 E)':>14s} | {'I_single_spin':>13s} | {'I_parity(2x2)':>13s} | {'null_floor':>10s}")
        for r in rows:
            print(f"  {r['t']:4d} | {r['I_hydro_E']:14.5f} | {r['I_single_spin']:13.5f} | {r['I_parity_2x2']:13.5f} | {r['null_floor']:10.5f}")

    print("\n=== 2. Back-propagated Tsirelson trial on 32x32 2D Q2R torus vs. ballistic control ===")
    p2 = run_backprop_torus()
    print(f"  Planted S = {p2['S_planted']:.4f}; ballistic control eps_* = {p2['ballistic_eps_star']:.5f} (flat for all t)")
    print(f"  {'t':>4s} | {'eps_*(t)':>10s} | {'damage area A(t)':>16s} | {'eps_* x A(t)':>12s}")
    for r in p2["rows"]:
        print(f"  {r['t']:4d} | {r['eps_star']:10.6f} | {r['area_eff']:16.2f} | {r['eps_times_area']:12.3f}")

    print("\n=== 3. Chaotic 16x16 Q2R emitters -> lossless 1D ballistic channel (t_prop=50) ===")
    em_fluct, em_temp, em_bp = run_chaotic_emitters()
    for mode, data in em_fluct.items():
        print(f"\n  Energy-fluctuation start: {mode}  (global total-E MI = {data['I_total_E_check']:.5f} bits)")
        print(f"  {'t_emit':>6s} | {'I_raw_energy':>12s} | {'I_calib_colour':>14s} | {'null_floor':>10s}")
        for r in data["rows"]:
            print(f"  {r['t_emit']:6d} | {r['I_raw_energy']:12.5f} | {r['I_calib_colour']:14.5f} | {r['null_floor']:10.5f}")

    print("\n  Temperature sweep across Q2R freezing/ordering transition (p = 0.06..0.45):")
    for p, rows in em_temp.items():
        s_spin = " -> ".join(f"t={r['t_emit']}:{r['I_micro_spin']:.4f}" for r in rows)
        s_cspin = " -> ".join(f"{r['I_calib_spin']:.4f}" for r in rows)
        s_ccol = " -> ".join(f"{r['I_calib_colour']:.4f}" for r in rows)
        print(f"    p={p:.2f} | raw spin: {s_spin}")
        print(f"           | cal spin: {s_cspin} | cal colour: {s_ccol}")

    print(f"\n  Back-propagated emitter start (planted S = {em_bp['S_planted']:.4f}, t_prop = {em_bp['t_prop']} lossless):")
    print(f"  {'t_emit':>6s} | {'eps_*(t_emit)':>13s} | {'emitter dmg A(t)':>16s} | {'eps_* x A(t)':>12s}")
    for r in em_bp["rows"]:
        print(f"  {r['t_emit']:6d} | {r['eps_star']:13.6f} | {r['emitter_dmg_area']:16.2f} | {r['eps_times_area']:12.3f}")

    print("\n=== 4. Single-universe (within-run) calibrated MI: temperature sweep & emitter size L vs W_run ===")
    wu_temp, wu_size = run_within_universe_tests()
    print("\n  4a. Within-run [512, 1024) calibrated MI (L=16, W_run=512, Nu=120) vs autocorrelation-matched null:")
    print(f"  {'p':>4s} | {'I_same':>7s} | {'I_cross':>7s} | {'I_excess':>14s} | {'r_same':>14s} | {'Var_t/Var_u':>11s}")
    for r in wu_temp:
        print(f"  {r['p']:4.2f} | {r['I_same']:7.4f} | {r['I_cross_null']:7.4f} | {r['I_excess']:+.4f}+/-{r['I_excess_se']:.4f} | "
              f"{r['r_same']:+.4f}+/-{r['r_se']:.4f} | {r['var_within_time']:4.1f} / {r['var_across_univ']:4.1f}")

    print("\n  4b. Emitter size L vs calibration window W_run=256 (centered k=1 dipole, Nu=80):")
    print(f"  {'L':>3s} | {'tau':>4s} | {'[0,256) r_same':>16s} | {'I_drift':>8s} | {'HP r':>7s} | {'[256,512) r_same':>16s} | {'I_drift':>8s}")
    for r in wu_size:
        print(f"  {r['L']:3d} | {r['tau_1e']:4d} | {r['r_0_256']:+.4f}+/-{r['r_0_se']:.4f} | {r['I_drift_0_256']:8.5f} | "
              f"{r['hp_r_0_256']:+7.4f} | {r['r_256_512']:+.4f}+/-{r['r_1_se']:.4f} | {r['I_drift_256_512']:8.5f}")

    if "--save" in sys.argv:
        out_path = Path(__file__).resolve().parent / "scrambling_q2r_results.json"
        with open(out_path, "w") as fp:
            json.dump({"generic_torus": p1, "backprop_torus": p2,
                       "emitter_fluctuations": em_fluct,
                       "emitter_temp_sweep": {str(k): v for k, v in em_temp.items()},
                       "backprop_emitters": em_bp,
                       "within_univ_temp": wu_temp,
                       "within_univ_size": wu_size}, fp, indent=2)
        print(f"\nSaved {out_path} in {time.time() - t0:.1f} s.")
    else:
        print(f"\nDone in {time.time() - t0:.1f} s.")


if __name__ == "__main__":
    main()
