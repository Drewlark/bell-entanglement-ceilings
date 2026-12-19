"""Pre-registered Eberhard Delta-Z Calculation for Giustina et al. (2015).

Implements the six-amendment pre-registered extension of symmetric positive local spacetime weights
to biased-marginal, click/no-click Eberhard Bell tests (arXiv:1511.03190, PRL 115, 250401):
  - Primary class (RotCov-Eberhard):
        W(a, b | phi_A, phi_B) = sum_s rho(s) * m(a, s - phi_A) * m(b, s - phi_B),
        Z(phi_A, phi_B)        = sum_s rho(s) * f(s - phi_A) * f(s - phi_B),
    with non-negative rotation-covariant detector response m(a, theta) >= 0 (identical at both labs,
    f = m(1,.) + m(0,.)) and non-negative source weight rho(s) >= 0 on the Bloch circle S^1.

Four nested rows tested at Giustina's fitted parameters (r = -2.9, sym eta = sqrt(0.786*0.762) = 0.7739,
Bloch angles A = [188.8, 124.8], B = [167.0, 231.0] in exchange-symmetric |psi> = (r|HH> - |VV>)/sqrt(1+r^2)):
  1. E1a-4        (secondary sanity check): arbitrary M_A = M_B >= 0 on the 4 observed pairs -> dZ_obs = 0.
  2. RotCov-4     (PRIMARY): RotCov-Eberhard matching Giustina's 4 observed pairs only.
  3. RotCov-all4  (all 16 pairs of Giustina's 4 angles {a1, a2, b1', b2'}^2, where Gram-TV lemma applies).
  4. Sym16        (full 16-angle Eberhard curve on S^1, lab-symmetric M_A = M_B >= 0, q_s = 64).
  (E1b reflection symmetry is vacuous at Giustina's 4 distinct angles.)

Targets:
  - Primary:    V = 0.990 (stated >99% visibility; J_pair = 0.006435) and V = 1.000 (pure; J_pair = 0.011292).
  - Robustness: V = 0.98103 matching Giustina's observed J_all / p_pair = 7.27e-6 / 0.0035 = 0.002077.

Matching tolerance (relative): max|P_M - P_target| <= 1e-3 * J_pair AND |J_M - J_pair| / J_pair <= 1e-3.
Verdict thresholds:
  - Reading (b) [DEFAULT, pair-conditioned / vacuum latent state allowed]: excluded iff Delta Z_pair > 0.16.
  - Reading (a) [stricter, no vacuum dilution across pump pulses]:         excluded iff Delta Z_pair > 5.6e-4.

Usage: python3 eberhard_delta_z.py
"""
import json
import math
import time
import numpy as np
import torch

torch.set_default_dtype(torch.float64)


def quantum_eberhard_table(bloch_A_deg, bloch_B_deg, r=-2.9, eta=0.773907, V=0.99):
    psi = np.array([r, 0.0, 0.0, -1.0], dtype=np.float64)
    psi /= np.linalg.norm(psi)
    rho = V * np.outer(psi, psi) + (1.0 - V) * np.eye(4) / 4.0
    nA, nB = len(bloch_A_deg), len(bloch_B_deg)
    P = np.zeros((nA, nB, 2, 2), dtype=np.float64)
    for i, phiA in enumerate(bloch_A_deg):
        a = math.radians(0.5 * phiA)
        Pa = np.outer([math.cos(a), math.sin(a)], [math.cos(a), math.sin(a)])
        pA = float(np.trace(np.kron(Pa, np.eye(2)) @ rho))
        for j, phiB in enumerate(bloch_B_deg):
            b = math.radians(0.5 * phiB)
            Pb = np.outer([math.cos(b), math.sin(b)], [math.cos(b), math.sin(b)])
            pB = float(np.trace(np.kron(np.eye(2), Pb) @ rho))
            pAB = float(np.trace(np.kron(Pa, Pb) @ rho))
            p11 = eta * eta * pAB
            p10 = eta * pA - p11
            p01 = eta * pB - p11
            p00 = 1.0 - p11 - p10 - p01
            P[i, j, 1, 1] = p11
            P[i, j, 1, 0] = p10
            P[i, j, 0, 1] = p01
            P[i, j, 0, 0] = p00
    return P


def eberhard_J(P2x2):
    return float(P2x2[0, 0, 1, 1] - P2x2[0, 1, 1, 0] - P2x2[1, 0, 0, 1] - P2x2[1, 1, 1, 1])


def certified_all_pairs_lb(J):
    """Exact analytic lower bound on Delta Z_all-pairs from the Gram-TV lemma:
       J <= 2 * (sqrt(2*dZ) + dZ) / (1 - dZ)."""
    if J <= 0.0:
        return 0.0
    lo, hi = 0.0, 1.0 - 1e-12
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        rhs = 2.0 * (math.sqrt(2.0 * mid) + mid) / (1.0 - mid)
        if rhs < J:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def make_shift_interp_matrix(angles_deg, N_s):
    step = 360.0 / N_s
    mats = np.zeros((len(angles_deg), N_s, N_s), dtype=np.float64)
    for k, ang in enumerate(angles_deg):
        shift = (ang % 360.0) / step
        for s in range(N_s):
            pos = (s - shift) % N_s
            i0 = int(math.floor(pos)) % N_s
            i1 = (i0 + 1) % N_s
            w1 = pos - math.floor(pos)
            mats[k, s, i0] = 1.0 - w1
            mats[k, s, i1] = w1
    return torch.tensor(mats)


def fit_exact_flat_z(forward_W, params, P_tgt, n_adam=1200, n_lbfgs=400):
    """Minimize ||W - P_tgt||^2 directly to test exact Z = 1 (Delta Z = 0)."""
    opt = torch.optim.Adam(params, lr=0.05)
    for _ in range(n_adam):
        opt.zero_grad()
        loss = ((forward_W() - P_tgt) ** 2).sum()
        loss.backward()
        opt.step()
    lbfgs = torch.optim.LBFGS(params, lr=1.0, max_iter=n_lbfgs, tolerance_grad=1e-15,
                              tolerance_change=1e-16, line_search_fn="strong_wolfe")
    def cl():
        lbfgs.zero_grad()
        loss = ((forward_W() - P_tgt) ** 2).sum()
        loss.backward()
        return loss
    lbfgs.step(cl)


def optimize_e1a_4(P4_np, q_s=32, n_restarts=3, seed=2026):
    torch.manual_seed(seed)
    P_tgt = torch.tensor(P4_np)
    best = None
    for _ in range(n_restarts):
        u_M = (torch.randn(4, 2, q_s) * 0.4 + 0.5).requires_grad_(True)
        def fwd_W():
            M = u_M * u_M
            return torch.einsum("ias,jbs->ijab", M[0:2], M[2:4])
        fit_exact_flat_z(fwd_W, [u_M], P_tgt, n_adam=800, n_lbfgs=300)
        with torch.no_grad():
            M = u_M * u_M
            W = torch.einsum("ias,jbs->ijab", M[0:2], M[2:4])
            Z = W.sum(dim=(2, 3))
            Pp = W / (Z[:, :, None, None] + 1e-18)
            f = M.sum(dim=1)
            Z_all = f @ f.T
            cand = {
                "max_err": float((Pp - P_tgt).abs().max().item()),
                "dZ_obs": float((1.0 - Z.min() / Z.max()).item()),
                "dZ_all4": float((1.0 - Z_all.min() / Z_all.max()).item()),
                "J_pred": eberhard_J(Pp.numpy()),
            }
            if best is None or cand["max_err"] < best["max_err"]:
                best = cand
    return best


def optimize_rotcov_4(P4_np, bloch_A, bloch_B, tol_req, N_s=180, n_restarts=4, seed=2026):
    torch.manual_seed(seed)
    P_tgt = torch.tensor(P4_np)
    IA = make_shift_interp_matrix(bloch_A, N_s)
    IB = make_shift_interp_matrix(bloch_B, N_s)
    I_all = make_shift_interp_matrix(list(bloch_A) + list(bloch_B), N_s)
    best = None
    for _ in range(n_restarts):
        u_rho = (torch.randn(N_s) * 0.4 + 1.0).requires_grad_(True)
        u_m = (torch.randn(2, N_s) * 0.4 + 0.5).requires_grad_(True)
        def fwd_W():
            rho = u_rho * u_rho + 1e-14
            m = u_m * u_m
            mA = torch.einsum("ksi,ai->kas", IA, m)
            mB = torch.einsum("lsi,bi->lbs", IB, m)
            return torch.einsum("s,ias,jbs->ijab", rho, mA, mB)
        fit_exact_flat_z(fwd_W, [u_rho, u_m], P_tgt, n_adam=1000, n_lbfgs=400)
        with torch.no_grad():
            rho = u_rho * u_rho + 1e-14
            m = u_m * u_m
            W = fwd_W()
            Z = W.sum(dim=(2, 3))
            Pp = W / (Z[:, :, None, None] + 1e-18)
            f = m.sum(dim=0)
            f_all = torch.einsum("ksi,i->ks", I_all, f)
            Z_all = torch.einsum("s,ks,ls->kl", rho, f_all, f_all)
            cand = {
                "max_err": float((Pp - P_tgt).abs().max().item()),
                "dZ_obs": float((1.0 - Z.min() / Z.max()).item()),
                "dZ_all4": float((1.0 - Z_all.min() / Z_all.max()).item()),
                "J_pred": eberhard_J(Pp.numpy()),
            }
            if best is None or cand["max_err"] < best["max_err"]:
                best = cand
            if best["max_err"] <= tol_req and best["dZ_obs"] < 1e-7:
                return best
    return best


def minimize_dz_continuation(fwd_fn, params, P_tgt, tol_req, lzs=(0.0, 1e-4, 1e-3, 1e-2, 5e-2, 2e-1, 1.0, 5.0)):
    """Stage 1: exact probability fit (lam_Z=0). Stage 2: continuation tightening Z variance,
    polishing probability match back to <= tol_req at each step."""
    opt = torch.optim.Adam(params, lr=0.05)
    for _ in range(1500):
        opt.zero_grad()
        Pp, _ = fwd_fn()
        loss = ((Pp - P_tgt) ** 2).sum()
        loss.backward()
        opt.step()

    best = None
    for lz in lzs:
        lbfgs = torch.optim.LBFGS(params, lr=1.0, max_iter=450, tolerance_grad=1e-14,
                                  tolerance_change=1e-16, line_search_fn="strong_wolfe")
        def cl():
            lbfgs.zero_grad()
            Pp, Z = fwd_fn()
            mse_s = ((Pp - P_tgt) ** 2).sum()
            z_var = ((Z / Z.mean() - 1.0) ** 2).sum()
            loss = 1e6 * mse_s + lz * z_var
            loss.backward()
            return loss
        lbfgs.step(cl)
        with torch.no_grad():
            Pp, Z = fwd_fn()
            err = float((Pp - P_tgt).abs().max().item())
            dz = float((1.0 - Z.min() / Z.max()).item())
            if err <= tol_req and (best is None or dz < best["dZ"]):
                best = {"max_err": err, "dZ": dz, "Z_min": float(Z.min()), "Z_max": float(Z.max()),
                        "dZ_obs4": float((1.0 - Z[:2, 2:].min() / Z[:2, 2:].max()).item()) if Z.shape[0] == 4 else None}
            elif best is None:
                best = {"max_err": err, "dZ": dz, "Z_min": float(Z.min()), "Z_max": float(Z.max()),
                        "dZ_obs4": float((1.0 - Z[:2, 2:].min() / Z[:2, 2:].max()).item()) if Z.shape[0] == 4 else None}
    return best


def optimize_rotcov_all4(P_all4_np, angs4, tol_req, N_s=180, n_restarts=3, seed=2026):
    torch.manual_seed(seed)
    P_tgt = torch.tensor(P_all4_np)
    IA4 = make_shift_interp_matrix(angs4, N_s)
    best = None
    for _ in range(n_restarts):
        u_rho = (torch.randn(N_s) * 0.4 + 1.0).requires_grad_(True)
        u_m = (torch.randn(2, N_s) * 0.4 + 0.5).requires_grad_(True)
        def fwd():
            rho = u_rho * u_rho + 1e-14
            rho = rho / rho.sum()
            m = u_m * u_m
            ms = torch.einsum("ksi,ai->kas", IA4, m)
            W = torch.einsum("s,ias,jbs->ijab", rho, ms, ms)
            Z = W.sum(dim=(2, 3))
            return W / (Z[:, :, None, None] + 1e-18), Z
        cand = minimize_dz_continuation(fwd, [u_rho, u_m], P_tgt, tol_req,
                                        lzs=(0.0, 1e-4, 1e-3, 1e-2, 1e-1, 1.0, 10.0, 100.0))
        if best is None or (cand["max_err"] <= tol_req and (best["max_err"] > tol_req or cand["dZ"] < best["dZ"])) or (
            best["max_err"] > tol_req and cand["max_err"] < best["max_err"]
        ):
            best = cand
    return best


def optimize_sym16(P16_np, tol_req, q_s=64, n_restarts=2, seed=2026):
    torch.manual_seed(seed)
    P_tgt = torch.tensor(P16_np)
    best = None
    for _ in range(n_restarts):
        u_M = (torch.randn(16, 2, q_s) * 0.4 + 0.5).requires_grad_(True)
        def fwd():
            M = u_M * u_M
            W = torch.einsum("ias,jbs->ijab", M, M)
            Z = W.sum(dim=(2, 3))
            return W / (Z[:, :, None, None] + 1e-18), Z
        cand = minimize_dz_continuation(fwd, [u_M], P_tgt, tol_req,
                                        lzs=(0.0, 1e-4, 1e-3, 1e-2, 1e-1, 1.0, 10.0, 100.0))
        if best is None or (cand["max_err"] <= tol_req and (best["max_err"] > tol_req or cand["dZ"] < best["dZ"])) or (
            best["max_err"] > tol_req and cand["max_err"] < best["max_err"]
        ):
            best = cand
    return best


def main():
    t0 = time.time()
    eta_sym = math.sqrt(0.786 * 0.762)
    bloch_A = [188.8, 124.8]
    bloch_B = [167.0, 231.0]
    angs4 = bloch_A + bloch_B
    angs16 = [k * 22.5 for k in range(16)]

    print("=== Pre-registered Eberhard Delta-Z Calculation (Giustina et al. 2015) ===")
    print(f"  State: (r|HH> - |VV>)/sqrt(1+r^2), r = -2.9, sym eta = {eta_sym:.4f}")
    print(f"  Bloch angles: A = {bloch_A}, B = {bloch_B} (4 distinct angles -> E1b vacuous)")
    print("  Verdict thresholds: Reading (b) [DEFAULT, pair-conditioned/vacuum allowed] > 0.16; Reading (a) [no vacuum] > 5.6e-4")

    results = {}
    targets_spec = [
        ("V=0.990 (primary, paper >99% vis)", 0.990),
        ("V=1.000 (primary, pure state)", 1.000),
        ("V=0.98103 (robustness, obs J_pair=2.08e-3)", 0.98103),
    ]

    for label, V in targets_spec:
        P4 = quantum_eberhard_table(bloch_A, bloch_B, r=-2.9, eta=eta_sym, V=V)
        P_all4 = quantum_eberhard_table(angs4, angs4, r=-2.9, eta=eta_sym, V=V)
        P16 = quantum_eberhard_table(angs16, angs16, r=-2.9, eta=eta_sym, V=V)
        J_pair = eberhard_J(P4)
        tol_req = 1e-3 * J_pair
        lb_all = certified_all_pairs_lb(J_pair)
        print(f"\n--- Target: {label} | J_pair = {J_pair:.6f}, req max_err <= {tol_req:.2e}, cert all-pairs LB >= {lb_all:.2e} ---")

        res_e1a = optimize_e1a_4(P4, q_s=32, n_restarts=3, seed=2026)
        res_rc4 = optimize_rotcov_4(P4, bloch_A, bloch_B, tol_req=tol_req, N_s=180, n_restarts=4, seed=2026)
        res_all4 = optimize_rotcov_all4(P_all4, angs4, tol_req=tol_req, N_s=180, n_restarts=3, seed=2026)
        res_sym16 = optimize_sym16(P16, tol_req=tol_req, q_s=64, n_restarts=2, seed=2026)

        results[label] = {
            "V": V, "J_pair": J_pair, "tol_req": tol_req, "cert_all_pairs_lb": lb_all,
            "E1a_4": res_e1a, "RotCov_4": res_rc4, "RotCov_all4": res_all4, "Sym16": res_sym16,
        }
        print(f"  E1a-4       (sanity check, 4 pairs):  dZ_obs = {res_e1a['dZ_obs']:.3e} (dZ_all4 = {res_e1a['dZ_all4']:.4f}), max_err = {res_e1a['max_err']:.2e}")
        print(f"  RotCov-4    (PRIMARY, 4 obs pairs):   dZ_obs = {res_rc4['dZ_obs']:.3e} (dZ_all4 = {res_rc4['dZ_all4']:.4f}), max_err = {res_rc4['max_err']:.2e}")
        print(f"  RotCov-all4 (all 16 pairs of 4 angs): dZ_all4 = {res_all4['dZ']:.6f} (dZ_obs4 = {res_all4['dZ_obs4']:.6f}), max_err = {res_all4['max_err']:.2e}")
        print(f"  Sym16       (full 16-angle S^1):      dZ_16   = {res_sym16['dZ']:.6f}, max_err = {res_sym16['max_err']:.2e}")

    with open("eberhard_delta_z.json", "w") as fp:
        json.dump(results, fp, indent=2)
    print(f"\nSaved eberhard_delta_z.json in {time.time() - t0:.1f} s.")


if __name__ == "__main__":
    main()
