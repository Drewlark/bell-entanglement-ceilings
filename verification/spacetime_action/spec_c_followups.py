"""Companion verification script for Spec C follow-up checks.

Reproduces all follow-up numerical checks reported in NOTE_spacetime_action.md:
  1. Fejer-Riesz degree-K non-negative trig-polynomial frontier vs. degree-1 signed weights.
  2. C2c OOD holdout with smoothness OFF (q = 32, 10 restarts per class).
  3. Warm-started symmetric non-rotor vs. rotor Z_min/Z_max floor on the same N = 16 grid.
  4. Monotone downward-warm-started lambda_Z Pareto sweep: I(s : X, Y) vs. I(X : Y) (N = 16, q_s = 16).
  5. Exact 4-setting CHSH local product flat-Z construction attaining I_C(2*sqrt(2)) = 0.080172 bits
     and exact one-sided flat-Z minimum 1 - h(1/sqrt(2)) = 0.127574 bits.
  6. Continuous S^1: analytic one-sided flat-Z Brans-Hall value (0.208804 bits), two-sided flat-Z
     upper bound (N = 16, q_s = 64), and exact offset-averaged regular N x N certified dual lower
     bounds (N = 4, 6, 8, 10, 12).

Usage: python3 spec_c_followups.py
"""
import json
import math
import sys
import time
from pathlib import Path
import numpy as np
import torch
import torch.nn.functional as F

sys.path.insert(0, str(Path(__file__).resolve().parent))
from random_grid_floor import certified_unrestricted_grid

torch.set_default_dtype(torch.float64)


def h_bin(p):
    p = float(p)
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -(p * math.log2(p) + (1.0 - p) * math.log2(1.0 - p))


def check_fejer_riesz():
    """Best degree-K non-negative trig poly w_+(theta) = |sum_{m=0}^K c_m e^{i m theta}|^2
    fitting E(Delta) = cos(Delta) on a dense N = 128 circle."""
    N = 128
    theta = torch.arange(N, dtype=torch.float64) * (2.0 * math.pi / N)
    target = torch.cos(theta)
    out = {}
    for K in (1, 2, 4, 8, 12):
        best = None
        for seed in range(5):
            torch.manual_seed(100 * K + seed)
            re = (0.3 * torch.randn(K + 1)).requires_grad_(True)
            im = (0.3 * torch.randn(K + 1)).requires_grad_(True)
            opt = torch.optim.Adam([re, im], lr=0.05)
            m = torch.arange(K + 1, dtype=torch.float64)[:, None]
            cos_m = torch.cos(m * theta[None, :])
            sin_m = torch.sin(m * theta[None, :])
            for step in range(1200):
                opt.zero_grad()
                pr = re @ cos_m - im @ sin_m
                pi = re @ sin_m + im @ cos_m
                w = pr * pr + pi * pi + 1e-15
                w_shift = torch.roll(w, shifts=N // 2, dims=0)
                f = 0.5 * (w + w_shift)
                g = 0.5 * (w - w_shift)
                # Circular correlations via FFT
                Zf = torch.fft.irfft(torch.abs(torch.fft.rfft(f)) ** 2, n=N)
                Cg = torch.fft.irfft(torch.abs(torch.fft.rfft(g)) ** 2, n=N)
                E = Cg / Zf.clamp(min=1e-15)
                loss = ((E - target) ** 2).mean()
                loss.backward()
                opt.step()
                if step == 700:
                    for gr in opt.param_groups:
                        gr["lr"] = 0.01
            with torch.no_grad():
                pr = re @ cos_m - im @ sin_m
                pi = re @ sin_m + im @ cos_m
                w = pr * pr + pi * pi
                w_shift = torch.roll(w, shifts=N // 2, dims=0)
                f = 0.5 * (w + w_shift)
                g = 0.5 * (w - w_shift)
                Zf = torch.fft.irfft(torch.abs(torch.fft.rfft(f)) ** 2, n=N)
                Cg = torch.fft.irfft(torch.abs(torch.fft.rfft(g)) ** 2, n=N)
                E = Cg / Zf.clamp(min=1e-15)
                mse = float(((E - target) ** 2).mean().item())
                max_err = float(torch.max(torch.abs(E - target)).item())
                e0 = float(E[0].item())
                S = float((3.0 * E[N // 8] - E[3 * N // 8]).item())
                zrat = float((Zf.min() / Zf.max()).item())
                rec = {"mse": mse, "max_err": max_err, "E0": e0, "1_minus_E0": 1.0 - e0, "S": S, "Z_ratio": zrat}
                if best is None or mse < best["mse"]:
                    best = rec
        out[str(K)] = best
    # Exact degree-1 Signed-QP and Signed-Feynman controls
    w_sqp = 1.0 + math.sqrt(2.0) * np.cos(np.arange(N) * 2.0 * math.pi / N)
    f_sqp = 0.5 * (w_sqp + np.roll(w_sqp, N // 2))
    g_sqp = 0.5 * (w_sqp - np.roll(w_sqp, N // 2))
    Zf = np.fft.irfft(np.abs(np.fft.rfft(f_sqp)) ** 2, n=N)
    Cg = np.fft.irfft(np.abs(np.fft.rfft(g_sqp)) ** 2, n=N)
    E_sqp = Cg / Zf
    out["Signed-QP_deg1"] = {
        "max_err": float(np.max(np.abs(E_sqp - np.cos(np.arange(N) * 2.0 * math.pi / N)))),
        "E0": float(E_sqp[0]),
        "S": float(3.0 * E_sqp[N // 8] - E_sqp[3 * N // 8]),
        "Z_ratio": float(Zf.min() / Zf.max()),
    }
    # Flat-Z Signed-QP higher harmonic tie: cos(7 Delta) also achieves S = 2*sqrt(2)
    d_chsh = np.array([math.pi / 4.0, 3.0 * math.pi / 4.0])
    out["cos7_CHSH"] = float(3.0 * math.cos(7.0 * d_chsh[0]) - math.cos(7.0 * d_chsh[1]))
    return out


def check_c2c_smoothness_off():
    """C2c OOD angle holdout with smoothness OFF (q = 32, 10 restarts per class)."""
    q = 32
    idx_chsh = [4, 12, 20, 28]  # +-pi/4, +-3pi/4
    target_all = torch.cos(torch.arange(q, dtype=torch.float64) * (2.0 * math.pi / q))
    hold_mask = torch.ones(q, dtype=torch.bool)
    hold_mask[idx_chsh] = False

    def eval_curve(u, cls):
        if cls == "Pos-strict":
            w = torch.exp(torch.clamp(u, -8.0, 8.0))
        elif cls == "Pos-zeros":
            w = F.relu(u) ** 2 + 1e-12
        elif cls == "Signed-QP":
            w = u
        elif cls == "Signed-Feynman":
            # Amplitude a_+(theta) = u, probability = |sum_theta a_+(theta) a_+(theta+Delta)|^2
            a = u
            a_s = torch.roll(a, q // 2, 0)
            # C_++(Delta) = sum a(t) a(t+Delta), C_+-(Delta) = sum a(t) a_s(t+Delta)
            App = torch.fft.irfft(torch.abs(torch.fft.rfft(a)) ** 2, n=q)
            Apm = torch.fft.irfft(torch.fft.rfft(a) * torch.conj(torch.fft.rfft(a_s)), n=q)
            Ppp = App * App
            Ppm = Apm * Apm
            Z = 2.0 * (Ppp + Ppm)
            E = 2.0 * (Ppp - Ppm) / Z.clamp(min=1e-15)
            min_p = torch.min(torch.minimum(Ppp, Ppm) / Z.clamp(min=1e-15))
            return E, Z, min_p
        w_s = torch.roll(w, q // 2, 0)
        f = 0.5 * (w + w_s)
        g = 0.5 * (w - w_s)
        Zf = torch.fft.irfft(torch.abs(torch.fft.rfft(f)) ** 2, n=q)
        Cg = torch.fft.irfft(torch.abs(torch.fft.rfft(g)) ** 2, n=q)
        Z = 4.0 * Zf
        E = Cg / Zf.clamp(min=1e-15)
        Ppp = 0.25 * (1.0 + E)
        Ppm = 0.25 * (1.0 - E)
        min_p = torch.min(torch.minimum(Ppp, Ppm))
        return E, Z, min_p

    # All CHSH quartets on the 32-angle ring (max |E(a-b)+E(a-b')+E(a'-b)-E(a'-b')|)
    def max_chsh(E_np):
        best = 0.0
        for d1 in range(q):
            for d2 in range(q):
                for d3 in range(q):
                    d4 = (d1 + d2 - d3) % q
                    val = abs(E_np[d1] + E_np[d2] + E_np[d3] - E_np[d4])
                    if val > best:
                        best = val
        return float(best)

    results = {}
    for cls in ("Pos-strict", "Pos-zeros", "Signed-QP", "Signed-Feynman"):
        hold_errs, s_maxs, chsh_errs = [], [], []
        for seed in range(10):
            torch.manual_seed(500 + seed)
            u = (0.5 * torch.randn(q)).requires_grad_(True)
            opt = torch.optim.Adam([u], lr=0.05)
            for step in range(800):
                opt.zero_grad()
                E, Z, min_p = eval_curve(u, cls)
                loss_chsh = ((E[idx_chsh] - target_all[idx_chsh]) ** 2).mean()
                pen_neg = F.relu(-min_p) ** 2 + F.relu(-Z.min()) ** 2
                loss = loss_chsh + 10.0 * pen_neg
                loss.backward()
                opt.step()
            with torch.no_grad():
                E, Z, min_p = eval_curve(u, cls)
                chsh_err = float(torch.max(torch.abs(E[idx_chsh] - target_all[idx_chsh])).item())
                hold_err = float(torch.max(torch.abs(E[hold_mask] - target_all[hold_mask])).item())
                if chsh_err < 1e-2 and float(min_p.item()) >= -1e-4:
                    hold_errs.append(hold_err)
                    s_maxs.append(max_chsh(E.numpy()))
                    chsh_errs.append(chsh_err)
        results[cls] = {
            "n_valid": len(hold_errs),
            "median_hold_max_err": float(np.median(hold_errs)) if hold_errs else float("nan"),
            "min_hold_max_err": float(np.min(hold_errs)) if hold_errs else float("nan"),
            "median_S_max": float(np.median(s_maxs)) if s_maxs else float("nan"),
            "max_S_max": float(np.max(s_maxs)) if s_maxs else float("nan"),
        }
    return results


def check_symmetric_z_floor_and_pareto():
    """Warm-started symmetric non-rotor vs. rotor Z floor on N = 16,
    plus monotone downward-warm-started lambda_Z sweep on N = 16, q_s = 16."""
    N = 16
    angles = torch.arange(N, dtype=torch.float64) * (2.0 * math.pi / N)
    E_tgt = torch.cos(angles[:, None] - angles[None, :])

    # Step 1: Best symmetric rotor Z_min/Z_max on N = 16 (q_s = 16)
    # Parameterize directly with deterministic sign outcomes on half-circle:
    # w_+(theta) > 0 on [0, pi), 0 on [pi, 2pi) -> E(0) = 1 automatically, f(theta) = 0.5*w_+(theta) + 0.5*w_+(theta+pi)
    # Wait: symmetric rotor with support on [0, pi) has g(theta) = +f(theta) on [0, pi) and -f(theta) on [pi, 2pi)!
    best_rotor = {"z_ratio": 0.0, "u": None}
    half = N // 2
    for seed in range(20):
        torch.manual_seed(700 + seed)
        # Positive amplitudes on the active half-circle [0, pi), exact 0 on [pi, 2pi)
        u_half = (0.2 * torch.randn(half)).requires_grad_(True)
        opt = torch.optim.Adam([u_half], lr=0.05)
        for step in range(2500):
            opt.zero_grad()
            w_pos = torch.exp(torch.clamp(u_half, -6.0, 6.0))
            w = torch.cat([w_pos, torch.zeros(half, dtype=torch.float64)])
            w_s = torch.roll(w, half, 0)
            f = 0.5 * (w + w_s)
            g = 0.5 * (w - w_s)
            Zf = torch.fft.irfft(torch.abs(torch.fft.rfft(f)) ** 2, n=N)
            Cg = torch.fft.irfft(torch.abs(torch.fft.rfft(g)) ** 2, n=N)
            E = Cg / Zf.clamp(min=1e-15)
            mse = ((E - torch.cos(angles)) ** 2).mean()
            z_rat_loss = Zf.max() / Zf.min().clamp(min=1e-15)
            loss = (2e5 if step > 1000 else 1e4) * mse + z_rat_loss
            loss.backward()
            opt.step()
            if step == 1500:
                for gr in opt.param_groups:
                    gr["lr"] = 0.008
        with torch.no_grad():
            w_pos = torch.exp(torch.clamp(u_half, -6.0, 6.0))
            w = torch.cat([w_pos, torch.zeros(half, dtype=torch.float64)])
            w_s = torch.roll(w, half, 0)
            f = 0.5 * (w + w_s)
            g = 0.5 * (w - w_s)
            Zf = torch.fft.irfft(torch.abs(torch.fft.rfft(f)) ** 2, n=N)
            Cg = torch.fft.irfft(torch.abs(torch.fft.rfft(g)) ** 2, n=N)
            E = Cg / Zf.clamp(min=1e-15)
            max_err = float(torch.max(torch.abs(E - torch.cos(angles))).item())
            z_rat = float((Zf.min() / Zf.max()).item())
            if max_err < 1e-4 and z_rat > best_rotor["z_ratio"]:
                best_rotor = {"z_ratio": z_rat, "max_err": max_err, "w": w.detach().clone()}

    # Step 2: Symmetric non-rotor (M_A = M_B = M(N, 2, N)), warm-started from exact rotor circulant!
    w_rot = best_rotor["w"]
    w_rot_s = torch.roll(w_rot, half, 0)
    M_init = torch.zeros((N, 2, N), dtype=torch.float64)
    for x in range(N):
        M_init[x, 0, :] = torch.roll(w_rot, x, 0)
        M_init[x, 1, :] = torch.roll(w_rot_s, x, 0)
    # Keep zero mask fixed (or allow ReLU^2 warm-started at sqrt(M_init))
    u_sym = torch.sqrt(M_init.clamp(min=0.0)).clone().requires_grad_(True)
    opt = torch.optim.Adam([u_sym], lr=0.002)
    best_sym = {"z_ratio": best_rotor["z_ratio"], "max_err": best_rotor["max_err"]}
    for step in range(1500):
        opt.zero_grad()
        M = F.relu(u_sym) ** 2
        f = 0.5 * (M[:, 0, :] + M[:, 1, :])
        g = 0.5 * (M[:, 0, :] - M[:, 1, :])
        Z = 4.0 * (f @ f.T)
        E_hat = (4.0 * (g @ g.T)) / Z.clamp(min=1e-15)
        mse = ((E_hat - E_tgt) ** 2).mean()
        z_rat_loss = Z.max() / Z.min().clamp(min=1e-15)
        loss = 2e5 * mse + z_rat_loss
        loss.backward()
        opt.step()
        if step % 100 == 99:
            with torch.no_grad():
                me = float(torch.max(torch.abs(E_hat - E_tgt)).item())
                zr = float((Z.min() / Z.max()).item())
                if me < 1e-4 and zr > best_sym["z_ratio"]:
                    best_sym = {"z_ratio": zr, "max_err": me}

    # Step 3: Monotone downward-warm-started lambda_Z sweep on asymmetric N = 16, q_s = 16
    # Use deterministic sign outcomes a(x, s) = sgn(cos(x - phi_s)), b(y, s) = sgn(cos(y - phi_s))
    # (globally flip-symmetrized -> exact delta_NS = 0) and smooth positive weights f_A(x, s) = exp(uA), f_B(y, s) = exp(uB).
    qs = 16
    phi_s = (torch.arange(qs, dtype=torch.float64) + 0.5) * (math.pi / qs)  # half-circle (other half is sign flip)
    sign_A = torch.where(torch.cos(angles[:, None] - phi_s[None, :]) >= 0, 1.0, -1.0)  # (N, qs)
    sign_B = sign_A.clone()
    # Initialize near analytic one-sided Brans-Hall model: f_A = 1, f_B = |cos(y - phi_s)|
    uA_init = torch.zeros((N, qs), dtype=torch.float64)
    uB_init = torch.log(torch.abs(torch.cos(angles[:, None] - phi_s[None, :])).clamp(min=1e-3))
    uA = uA_init.clone().requires_grad_(True)
    uB = uB_init.clone().requires_grad_(True)
    sweep = []
    for lam_z in (1000.0, 100.0, 10.0, 1.0, 0.0):
        opt = torch.optim.Adam([uA, uB], lr=0.02 if lam_z == 1000.0 else 0.008)
        steps = 2500 if lam_z == 1000.0 else 1600
        for step in range(steps):
            opt.zero_grad()
            fA = torch.exp(torch.clamp(uA, -12.0, 12.0))
            fB = torch.exp(torch.clamp(uB, -12.0, 12.0))
            Z = fA @ fB.T
            E_hat = ((fA * sign_A) @ (fB * sign_B).T) / Z.clamp(min=1e-15)
            mse = ((E_hat - E_tgt) ** 2).mean()
            # Keep setting marginals uniform P(x) = P(y) = 1/N and measure I(X:Y) + Z variation
            pz = Z / Z.sum().clamp(min=1e-15)
            px = pz.sum(1, keepdim=True)
            py = pz.sum(0, keepdim=True)
            marg_pen = ((px - 1.0 / N) ** 2).sum() + ((py - 1.0 / N) ** 2).sum()
            mi_xy = (pz * torch.log2(pz.clamp(min=1e-15) / (px * py).clamp(min=1e-15))).sum()
            # Under uniform (X, Y) (or P_Z(X, Y)), compute I(s : X, Y):
            Ws = fA[:, None, :] * fB[None, :, :]
            Ps_xy = Ws / Ws.sum(2, keepdim=True).clamp(min=1e-15)
            Ps = (pz[:, :, None] * Ps_xy).sum((0, 1), keepdim=True)
            mi_s = (pz[:, :, None] * Ps_xy * torch.log2(Ps_xy.clamp(min=1e-15) / Ps.clamp(min=1e-15))).sum()
            loss = mi_s + lam_z * mi_xy + 5e3 * marg_pen + 5e4 * mse
            loss.backward()
            opt.step()
            if step == (2 * steps) // 3:
                for gr in opt.param_groups:
                    gr["lr"] *= 0.25
        with torch.no_grad():
            fA = torch.exp(torch.clamp(uA, -12.0, 12.0))
            fB = torch.exp(torch.clamp(uB, -12.0, 12.0))
            Z = fA @ fB.T
            E_hat = ((fA * sign_A) @ (fB * sign_B).T) / Z.clamp(min=1e-15)
            max_err = float(torch.max(torch.abs(E_hat - E_tgt)).item())
            pz = Z / Z.sum()
            px = pz.sum(1, keepdim=True)
            py = pz.sum(0, keepdim=True)
            mi_xy = float((pz * torch.log2(pz.clamp(min=1e-15) / (px * py).clamp(min=1e-15))).sum().item())
            Ws = fA[:, None, :] * fB[None, :, :]
            Ps_xy = Ws / Ws.sum(2, keepdim=True)
            Ps = (pz[:, :, None] * Ps_xy).sum((0, 1), keepdim=True)
            mi_s = float((pz[:, :, None] * Ps_xy * torch.log2(Ps_xy.clamp(min=1e-15) / Ps.clamp(min=1e-15))).sum().item())
            z_rat = float((Z.min() / Z.max()).item())
            sweep.append({
                "lam_z": lam_z,
                "I_s_XY": mi_s,
                "I_X_Y": mi_xy,
                "Z_ratio": z_rat,
                "max_err": max_err,
            })

    return {
        "rotor_N16": {"z_ratio": best_rotor["z_ratio"], "max_err": best_rotor["max_err"]},
        "nonrotor_sym_N16": best_sym,
        "pareto_sweep_N16_qs16": sweep,
    }


def check_exact_4setting_and_continuous_s1():
    """Verify exact 4-setting flat-Z = I_C(2*sqrt(2)), one-sided flat-Z, analytic S^1 Brans-Hall,
    two-sided S^1 flat-Z upper bound, and exact offset-averaged regular N x N certified dual floor."""
    S_tsir = 2.0 * math.sqrt(2.0)
    # 1. Exact 8-state local positive flat-Z construction for CHSH at 2*sqrt(2)
    # Use the 4 maximal-winning strategies (each loses on 1 of the 4 inputs (x,y)), symmetrized by global flip (8 states).
    # Hall & Branciard causal optimum: for strategy losing on (x0, y0),
    #   P(x | s) = q if x = x0 else 1 - q,   P(y | s) = q if y = y0 else 1 - q,
    # where q = sqrt((4 - S)/8) = sqrt((2 - sqrt(2))/4) so P(lose) = q^2 = (4 - S)/8!
    q = math.sqrt((4.0 - S_tsir) / 8.0)
    # 4 base losing inputs (x0, y0) with deterministic outcomes (a0, a1, b0, b1) losing only at (x0, y0):
    # CHSH target: E00 = E01 = E10 = +1/sqrt(2), E11 = -1/sqrt(2).
    # Winning condition: a_x b_y = (-1)^{x y}.
    # Losing at (0,0): a0=1, a1=1, b0=-1, b1=1 -> (-1, +1, +1, +1)? Wait: a1*b1=+1 != -1 too!
    # Wait: for deterministic strategies with 1 loss:
    #   lose (1,1): a=(+1,+1), b=(+1,+1) -> prod (+1,+1,+1,+1), loses only at (1,1)!
    #   lose (1,0): a=(+1,-1), b=(+1,-1) -> prod (+1,-1,-1,+1), loses at (0,1),(1,0),(1,1) -> no!
    #   lose (1,0): a=(+1,+1), b=(-1,+1) -> prod (-1,+1,-1,+1), loses at (0,0),(1,0),(1,1) -> no!
    #   Let's list all 8 sign-pairings (modulo global flip) that lose on exactly ONE input:
    #     s00 (loses at 0,0): a=(-1,+1), b=(+1,+1) -> a0b0=-1(L), a0b1=-1(L) wait:
    #     Check: a0b0 * a0b1 * a1b0 * a1b1 = +1 always, whereas target product is -1.
    #     So flipping ONE sign of target gives a valid local strategy!
    #     - flip (1,1): target (+1,+1,+1,+1) -> a=(+1,+1), b=(+1,+1)
    #     - flip (1,0): target (+1,+1,-1,-1) -> a=(+1,-1), b=(+1,+1)
    #     - flip (0,1): target (+1,-1,+1,-1) -> a=(+1,+1), b=(+1,-1)
    #     - flip (0,0): target (-1,+1,+1,-1) -> a=(-1,+1), b=(+1,-1)
    strats = [
        ((0, 0), (-1, +1), (+1, -1)),
        ((0, 1), (+1, +1), (+1, -1)),
        ((1, 0), (+1, -1), (+1, +1)),
        ((1, 1), (+1, +1), (+1, +1)),
    ]
    # Build 8 states (4 base + 4 globally sign-flipped) with local positive weights f_A(x,s), f_B(y,s):
    # f_A(x, s) = 2 * P(x | s) * sqrt(P(s)),  f_B(y, s) = 2 * P(y | s) * sqrt(P(s))
    # Here P(s) = 1/8 uniform, and sum_s f_A(x,s) f_B(y,s) = 1/2 * sum_{base} P(x|s) P(y|s) ...
    # Check: sum_{x0, y0} P(x | x0) P(y | y0) = (sum_{x0} P(x|x0)) (sum_{y0} P(y|y0)) = (q + 1-q)(q + 1-q) = 1!
    fA = np.zeros((2, 8))
    fB = np.zeros((2, 8))
    a_out = np.zeros((2, 8))
    b_out = np.zeros((2, 8))
    for k, ((x0, y0), avec, bvec) in enumerate(strats):
        for flip_idx, sign in enumerate((+1, -1)):
            s = 2 * k + flip_idx
            for x in (0, 1):
                fA[x, s] = (q if x == x0 else (1.0 - q)) / math.sqrt(2.0)
                a_out[x, s] = sign * avec[x]
            for y in (0, 1):
                fB[y, s] = (q if y == y0 else (1.0 - q)) / math.sqrt(2.0)
                b_out[y, s] = sign * bvec[y]
    Z = fA @ fB.T  # should be identically 1!
    E = (fA * a_out) @ (fB * b_out).T / Z
    S_val = float(E[0, 0] + E[0, 1] + E[1, 0] - E[1, 1])
    # Check exact marginals (delta_NS = 0) and exact I(s : X, Y)
    margA = ((fA * a_out) @ fB.T) / Z
    margB = (fA @ (fB * b_out).T) / Z
    delta_ns = float(max(np.max(np.abs(margA)), np.max(np.abs(margB))))
    Ps_xy = (fA[:, None, :] * fB[None, :, :]) / Z[:, :, None]
    Ps = Ps_xy.mean(axis=(0, 1), keepdims=True)
    mi_4 = float(np.sum(Ps_xy * np.log2(np.clip(Ps_xy, 1e-30, None) / Ps)) / 4.0)
    IC_formula = 2.0 - 2.0 * h_bin(q)
    IR_formula = 2.0 - h_bin((4.0 - S_tsir) / 8.0) - ((4.0 + S_tsir) / 8.0) * math.log2(3.0)
    onesided_4 = 1.0 - h_bin(1.0 / math.sqrt(2.0))
    onesided_s1 = math.log2(math.pi) - 1.0 / math.log(2.0)

    # 2. Two-sided flat-Z upper bounds on discrete grids N = 16, 32 (vs. same-grid Brans-Hall benchmark)
    grid_s1 = {}
    for N, qs in ((16, 64), (32, 64)):
        angles = torch.arange(N, dtype=torch.float64) * (2.0 * math.pi / N)
        E_tgt = torch.cos(angles[:, None] - angles[None, :])
        phi_s = (torch.arange(qs, dtype=torch.float64) + 0.5) * (math.pi / qs)
        sign_A = torch.where(torch.cos(angles[:, None] - phi_s[None, :]) >= 0, 1.0, -1.0)
        sign_B = sign_A.clone()
        # Same-grid discretized Brans-Hall benchmark (f_A = 1, f_B = |cos(y - phi_s)|)
        fB_bh = torch.abs(torch.cos(angles[:, None] - phi_s[None, :]))
        fA_bh = torch.ones_like(fB_bh)
        Ws_bh = fA_bh[:, None, :] * fB_bh[None, :, :]
        Ps_xy_bh = Ws_bh / Ws_bh.sum(2, keepdim=True)
        Ps_bh = Ps_xy_bh.mean((0, 1), keepdim=True)
        mi_bh = float((Ps_xy_bh * torch.log2(Ps_xy_bh.clamp(min=1e-30) / Ps_bh.clamp(min=1e-30))).sum(2).mean().item())
        best_g = {"I_s_XY": 9.0, "brans_hall_same_grid": mi_bh}
        base_log = 0.5 * torch.log(torch.abs(torch.cos(angles[:, None] - phi_s[None, :])).clamp(min=1e-3))
        for seed in range(2):
            torch.manual_seed(900 + seed)
            if seed == 0:
                uA = (torch.zeros((N, qs), dtype=torch.float64) + 0.05 * torch.randn((N, qs))).requires_grad_(True)
                uB = (2.0 * base_log + 0.05 * torch.randn((N, qs))).requires_grad_(True)
            else:
                uA = (base_log + 0.1 * torch.randn((N, qs))).requires_grad_(True)
                uB = (base_log + 0.1 * torch.randn((N, qs))).requires_grad_(True)
            opt = torch.optim.Adam([uA, uB], lr=0.025)
            for step in range(2500):
                opt.zero_grad()
                fA_t = torch.exp(torch.clamp(uA, -12.0, 12.0))
                fB_t = torch.exp(torch.clamp(uB, -12.0, 12.0))
                Zt = fA_t @ fB_t.T
                E_hat = ((fA_t * sign_A) @ (fB_t * sign_B).T) / Zt.clamp(min=1e-15)
                mse = ((E_hat - E_tgt) ** 2).mean()
                pz = Zt / Zt.sum().clamp(min=1e-15)
                px = pz.sum(1, keepdim=True)
                py = pz.sum(0, keepdim=True)
                marg_pen = ((px - 1.0 / N) ** 2).sum() + ((py - 1.0 / N) ** 2).sum()
                z_flat_pen = ((Zt / Zt.mean() - 1.0) ** 2).mean()
                Ws = fA_t[:, None, :] * fB_t[None, :, :]
                Ps_xy_t = Ws / Ws.sum(2, keepdim=True).clamp(min=1e-15)
                Ps_t = (pz[:, :, None] * Ps_xy_t).sum((0, 1), keepdim=True)
                mi_s = (pz[:, :, None] * Ps_xy_t * torch.log2(Ps_xy_t.clamp(min=1e-15) / Ps_t.clamp(min=1e-15))).sum()
                loss = mi_s + 2e4 * z_flat_pen + 5e3 * marg_pen + (1e5 if step > 1000 else 1e4) * mse
                loss.backward()
                opt.step()
                if step == 1400:
                    for gr in opt.param_groups:
                        gr["lr"] = 0.008
                if step == 2000:
                    for gr in opt.param_groups:
                        gr["lr"] = 0.002
            with torch.no_grad():
                fA_t = torch.exp(torch.clamp(uA, -12.0, 12.0))
                fB_t = torch.exp(torch.clamp(uB, -12.0, 12.0))
                Zt = fA_t @ fB_t.T
                E_hat = ((fA_t * sign_A) @ (fB_t * sign_B).T) / Zt.clamp(min=1e-15)
                me = float(torch.max(torch.abs(E_hat - E_tgt)).item())
                pz = Zt / Zt.sum()
                px = pz.sum(1, keepdim=True)
                py = pz.sum(0, keepdim=True)
                mi_xy = float((pz * torch.log2(pz.clamp(min=1e-15) / (px * py).clamp(min=1e-15))).sum().item())
                Ws = fA_t[:, None, :] * fB_t[None, :, :]
                Ps_xy_t = Ws / Ws.sum(2, keepdim=True)
                Ps_t = (pz[:, :, None] * Ps_xy_t).sum((0, 1), keepdim=True)
                mi_s = float((pz[:, :, None] * Ps_xy_t * torch.log2(Ps_xy_t.clamp(min=1e-15) / Ps_t.clamp(min=1e-15))).sum().item())
                z_rat = float((Zt.min() / Zt.max()).item())
                if me < 2e-3 and mi_xy < 1e-4 and mi_s < best_g["I_s_XY"]:
                    best_g = {"I_s_XY": mi_s, "brans_hall_same_grid": mi_bh, "I_X_Y": mi_xy, "Z_ratio": z_rat, "max_err": me}
        grid_s1[f"N{N}_qs{qs}"] = best_g
    best_s1 = grid_s1

    # 3. Exact offset-averaged regular N x N certified dual lower bounds on S^1 (N = 4, 6, 8, 10, 12)
    reg_bounds = {}
    for Ng, n_off, iters in ((4, 16, 280), (6, 12, 300), (8, 10, 320), (10, 8, 340), (12, 8, 360)):
        # By rotational invariance, only relative offset phi in [0, 2*pi/Ng) matters;
        # by reflection symmetry phi <-> 2*pi/Ng - phi, average uniformly over [0, pi/Ng].
        offs = (np.arange(n_off) + 0.5) * (math.pi / (Ng * n_off))
        vals = []
        base = np.arange(Ng) * (2.0 * math.pi / Ng)
        for phi in offs:
            E_g = np.cos(base[:, None] - (base[None, :] + phi))
            vals.append(certified_unrestricted_grid(E_g, max_iter=iters))
        reg_bounds[str(Ng)] = {
            "mean_cert_lb": float(np.mean(vals)),
            "min_offset_lb": float(np.min(vals)),
            "max_offset_lb": float(np.max(vals)),
            "n_offsets": n_off,
        }

    return {
        "chsh_4setting": {
            "S": S_val,
            "Z_err": float(np.max(np.abs(Z - 1.0))),
            "delta_NS": delta_ns,
            "I_s_XY_8state": mi_4,
            "I_C_formula": IC_formula,
            "I_R_formula": IR_formula,
            "onesided_flat_Z": onesided_4,
        },
        "continuous_s1": {
            "onesided_brans_hall_analytic": onesided_s1,
            "twosided_flat_Z_N16_qs64": best_s1,
            "regular_NxN_certified_lb": reg_bounds,
        },
    }


def main():
    t0 = time.time()
    print("[1/4] Fejer-Riesz degree-K frontier...")
    fr = check_fejer_riesz()
    for K in ("1", "2", "4", "8", "12"):
        r = fr[K]
        print(f"  K={K:>2s}: 1-E(0)={r['1_minus_E0']:.5f}, max_err={r['max_err']:.5f}, S={r['S']:.4f}, Z_rat={r['Z_ratio']:.4f}")
    print(f"  Signed-QP deg 1: max_err={fr['Signed-QP_deg1']['max_err']:.2e}, E(0)={fr['Signed-QP_deg1']['E0']:.6f}, Z_rat={fr['Signed-QP_deg1']['Z_ratio']:.6f}")
    print(f"  cos(7*Delta) CHSH = {fr['cos7_CHSH']:.6f}")

    print("\n[2/4] C2c smoothness-OFF rerun (q = 32, 10 restarts)...")
    c2c_off = check_c2c_smoothness_off()
    for cls, r in c2c_off.items():
        print(f"  {cls:15s}: valid={r['n_valid']:2d}/10, median hold_err={r['median_hold_max_err']:.4f}, median S_max={r['median_S_max']:.4f}")

    print("\n[3/4] Warm-started symmetric non-rotor Z floor & monotone lambda_Z Pareto sweep...")
    zp = check_symmetric_z_floor_and_pareto()
    print(f"  N=16 rotor Z_min/Z_max = {zp['rotor_N16']['z_ratio']:.5f} (err {zp['rotor_N16']['max_err']:.2e})")
    print(f"  N=16 non-rotor sym     = {zp['nonrotor_sym_N16']['z_ratio']:.5f} (err {zp['nonrotor_sym_N16']['max_err']:.2e})")
    for row in zp["pareto_sweep_N16_qs16"]:
        print(f"  lam_Z={row['lam_z']:6.1f}: I(s:X,Y)={row['I_s_XY']:.5f}, I(X:Y)={row['I_X_Y']:.6f}, Z_rat={row['Z_ratio']:.4f}, err={row['max_err']:.2e}")

    print("\n[4/4] Exact 4-setting flat-Z, two-sided S^1 flat-Z, and certified regular N x N bounds...")
    fc = check_exact_4setting_and_continuous_s1()
    c4 = fc["chsh_4setting"]
    print(f"  4-setting 8-state: S={c4['S']:.6f}, Z_err={c4['Z_err']:.2e}, dNS={c4['delta_NS']:.2e}, I={c4['I_s_XY_8state']:.6f} (I_C={c4['I_C_formula']:.6f}, I_R={c4['I_R_formula']:.6f}, 1-sided={c4['onesided_flat_Z']:.6f})")
    cs = fc["continuous_s1"]
    print(f"  S^1 1-sided Brans-Hall: {cs['onesided_brans_hall_analytic']:.6f} bits")
    for key, val in cs["twosided_flat_Z_N16_qs64"].items():
        print(f"  S^1 2-sided flat-Z ({key}): I={val['I_s_XY']:.5f} bits (vs 1-sided {val['brans_hall_same_grid']:.5f}), I(X:Y)={val['I_X_Y']:.2e}, Z_rat={val['Z_ratio']:.4f}, err={val['max_err']:.2e}")
    for Ng, rb in cs["regular_NxN_certified_lb"].items():
        print(f"  Regular {Ng:>2s}x{Ng:<2s} offset-avg certified LB: {rb['mean_cert_lb']:.5f} bits (range [{rb['min_offset_lb']:.5f}, {rb['max_offset_lb']:.5f}])")

    if "--save" in sys.argv:
        out = {"fejer_riesz": fr, "c2c_smoothness_off": c2c_off, "z_floor_and_pareto": zp, "flat_z_and_s1": fc}
        out_path = Path(__file__).resolve().parent / "spec_c_followups.json"
        with open(out_path, "w") as fp:
            json.dump(out, fp, indent=2)
        print(f"\nSaved {out_path} in {time.time() - t0:.1f} s.")
    else:
        print(f"\nDone in {time.time() - t0:.1f} s.")


if __name__ == "__main__":
    main()
