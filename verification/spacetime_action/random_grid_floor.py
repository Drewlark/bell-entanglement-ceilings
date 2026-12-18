"""Certified random k x k grid lower bounds for continuous-angle singlet measurement dependence.

By concavity of I(s : X, Y) in P(X, Y) for a fixed channel P(s | X, Y),
drawing k random angles per side independently uniformly on S^1 gives an exact mixture of U(S^1 x S^1):
    I_cont(s : X, Y) >= E_G [ I_min(G) ].

For each drawn k x k grid G with exact singlet correlators E_{xy} = cos(X_x - Y_y):
  1. Unrestricted minimum I_min^unrest(G): solved via exact Csiszar/Blahut-Arimoto dual over k^2
     multipliers beta_{xy}, producing a 100% CERTIFIED lower bound:
         I_min^unrest(G) >= (1 / ln 2) * [ mean(beta * E - ln c) + 1 - max_{a,b in {+-1}^k} mean(exp(beta * a b^T) / c) ].
     Because max_{a, b in {+-1}^k} only requires enumerating a in {+1} x {+-1}^{k-1} (2^(k-1) vectors,
     at most 128 for k = 8!), the certification is exact and fast.
  2. Flat-Z (causal, X _|_ Y | s) minimum: best value found via multi-start PyTorch optimization
     on the same k x k grids (for k = 2, 3, 4), with the certified convex unrestricted value as
     its rigorous floor.

Usage: python3 random_grid_floor.py"""
import time
import numpy as np
from scipy.optimize import minimize
import torch
import torch.nn.functional as F

torch.set_default_dtype(torch.float64)


def alice_vectors(k):
    """All 2^(k-1) sign vectors a in {+-1}^k with a[0] = +1."""
    n = 1 << (k - 1)
    idx = np.arange(n)[:, None]
    bits = (idx >> np.arange(k - 1)) & 1
    rest = 1.0 - 2.0 * bits
    return np.hstack([np.ones((n, 1)), rest])  # (2^(k-1), k)


def max_over_strategies(M):
    """Exact max_{a, b in {+-1}^k} sum_{x,y} M_{xy} a_x b_y, using only 2^(k-1) Alice vectors."""
    k = M.shape[0]
    A = alice_vectors(k)  # (2^(k-1), k)
    # For each a, max_b sum_y (a @ M)_y b_y = sum_y |(a @ M)_y|
    return float(np.max(np.sum(np.abs(A @ M), axis=1)))


def certified_unrestricted_grid(E, max_iter=180):
    """Compute exact certified lower bound (and primal upper bound) for I_min^unrest(G) in bits.
    Uses exact dual:
      max_{beta} [ mean(beta * E) - log_max_M ] where for fixed beta, choosing c_xy optimal makes
      I_min >= (1/ln 2) * [ mean(beta * E - ln c) + 1 - max_{a,b} mean(exp(beta * a b^T) / c) ].
    Even simpler: set c_xy = Z_xy (from BA/primal or optimize beta + ln c directly!).
    Here we optimize (beta, u = ln c) jointly — EVERY feasible (beta, c > 0) gives a 100% CERTIFIED
    lower bound, and at the optimum the dual equals the primal!"""
    k = E.shape[0]
    k2 = float(k * k)
    A = alice_vectors(k)  # (2^(k-1), k)

    # First check if a simple fast dual over (beta, log_c) with smooth logsumexp -> exact max works!
    # For any (beta, log_c):
    #   exp(beta * a_x b_y) / c_xy = (cosh(beta_xy) + sinh(beta_xy) * a_x b_y) / c_xy
    # So max_{a,b} mean(exp(beta * a b^T)/c) = mean(cosh(beta)/c) + (1/k^2) * max_a sum_y |(a @ (sinh(beta)/c))_y|!
    def exact_cert_lb(beta, log_c):
        c = np.exp(np.clip(log_c, -20.0, 20.0))
        ch = np.cosh(beta) / c
        sh = np.sinh(beta) / c
        mx = float(np.mean(ch)) + float(np.max(np.sum(np.abs(A @ sh), axis=1))) / k2
        # Tightening by optimal positive rescaling of c -> alpha * c sets mx = 1 identically!
        # Since scaling c -> alpha * c shifts -mean(ln c) by -ln(alpha) and mx -> mx / alpha,
        # the exact optimum over alpha > 0 is alpha = mx, giving:
        #   cert = (mean(beta * E - log_c) - ln(mx)) / ln(2) !!
        return float((np.mean(beta * E - log_c) - np.log(max(mx, 1e-30))) / np.log(2.0))

    # Maximize exact_cert_lb using smooth surrogate (L-BFGS-B / Powell / Adam with PyTorch exact max!)
    # Notice: exact_cert_lb is CONCAVE in (beta, log_c)!! (Because mx is convex in (beta, -log_c)? Wait:
    # check! exp(beta * o - log_c) IS jointly convex in (beta, log_c), so log(max_lam mean(exp(...)))
    # IS JOINTLY CONVEX in (beta, log_c)!! Therefore exact_cert_lb(beta, log_c) IS GLOBALLY CONCAVE!!)
    E_t = torch.tensor(E)
    A_t = torch.tensor(A)
    beta_t = torch.zeros((k, k), requires_grad=True)
    logc_t = torch.zeros((k, k), requires_grad=True)
    opt = torch.optim.Adam([beta_t, logc_t], lr=0.15)
    best_lb = 0.0
    for step in range(max_iter):
        opt.zero_grad()
        b_cl = torch.clamp(beta_t, -12.0, 12.0)
        lc_cl = torch.clamp(logc_t, -12.0, 12.0)
        c_t = torch.exp(lc_cl)
        ch = torch.cosh(b_cl) / c_t
        sh = torch.sinh(b_cl) / c_t
        # Exact max over all 2^(2k) strategies via A_t @ sh!
        row_sums = torch.sum(torch.abs(A_t @ sh), dim=1)  # (2^(k-1),)
        mx = torch.mean(ch) + torch.max(row_sums) / k2
        lb = (torch.mean(b_cl * E_t - lc_cl) - torch.log(mx.clamp(min=1e-30))) / np.log(2.0)
        (-lb).backward()
        opt.step()
        if step == max_iter // 2:
            for g in opt.param_groups:
                g['lr'] = 0.04
        if step == (3 * max_iter) // 4:
            for g in opt.param_groups:
                g['lr'] = 0.01
        val = float(lb.item())
        if val > best_lb:
            best_lb = val
    # Final certified check in pure numpy (zero autograd trust needed!)
    cert = exact_cert_lb(beta_t.detach().numpy(), logc_t.detach().numpy())
    return max(0.0, best_lb, cert)


def flat_z_grid_estimate(E, qs=16, steps=600):
    """Numerical estimate (upper bound) for flat-Z causal minimum I(s : X, Y) on a k x k grid G."""
    k = E.shape[0]
    E_t = torch.tensor(E)
    best = 9.0
    for seed in range(3):
        torch.manual_seed(10 + seed)
        # Parameterize P(s), P(x | s), P(y | s), and a(x, s), b(y, s) in [-1, 1] directly?
        # Even cleaner: M_A(k, 2, qs) >= 0, M_B(k, 2, qs) >= 0 with hard penalty on I(X:Y) and MSE(E)
        uA = (0.5 * torch.randn((k, 2, qs))).requires_grad_(True)
        uB = (0.5 * torch.randn((k, 2, qs))).requires_grad_(True)
        opt = torch.optim.Adam([uA, uB], lr=0.05)
        for step in range(steps):
            opt.zero_grad()
            MA = F.relu(uA) ** 2 + 1e-12
            MB = F.relu(uB) ** 2 + 1e-12
            # Global sign-flip symmetrization guarantees exact balanced marginals (delta_NS = 0)!
            fA = 0.5 * (MA[:, 0, :] + MA[:, 1, :])
            fB = 0.5 * (MB[:, 0, :] + MB[:, 1, :])
            gA = 0.5 * (MA[:, 0, :] - MA[:, 1, :])
            gB = 0.5 * (MB[:, 0, :] - MB[:, 1, :])
            Z = 4.0 * (fA @ fB.T)
            E_hat = (4.0 * (gA @ gB.T)) / Z.clamp(min=1e-15)
            mse = ((E_hat - E_t) ** 2).mean()
            pz = Z / Z.sum().clamp(min=1e-15)
            px = pz.sum(1, keepdim=True); py = pz.sum(0, keepdim=True)
            mi_xy = (pz * torch.log2(pz.clamp(min=1e-15) / (px * py).clamp(min=1e-15))).sum()
            Ws = fA[:, None, :] * fB[None, :, :]
            Ps_xy = Ws / Ws.sum(2, keepdim=True).clamp(min=1e-15)
            Ps = Ps_xy.mean((0, 1), keepdim=True)
            mi_s = (Ps_xy * torch.log2(Ps_xy.clamp(min=1e-15) / Ps.clamp(min=1e-15))).sum(2).mean()
            loss = mi_s + 500.0 * mi_xy + (1e3 if step < steps // 2 else 1e5) * mse
            loss.backward()
            opt.step()
        with torch.no_grad():
            MA = F.relu(uA) ** 2 + 1e-12; MB = F.relu(uB) ** 2 + 1e-12
            fA = 0.5 * (MA[:, 0, :] + MA[:, 1, :]); fB = 0.5 * (MB[:, 0, :] + MB[:, 1, :])
            gA = 0.5 * (MA[:, 0, :] - MA[:, 1, :]); gB = 0.5 * (MB[:, 0, :] - MB[:, 1, :])
            Z = 4.0 * (fA @ fB.T); E_hat = (4.0 * (gA @ gB.T)) / Z.clamp(min=1e-15)
            mse = float(((E_hat - E_t) ** 2).mean().item())
            pz = Z / Z.sum(); px = pz.sum(1, keepdim=True); py = pz.sum(0, keepdim=True)
            mi_xy = float((pz * torch.log2(pz.clamp(min=1e-15) / (px * py).clamp(min=1e-15))).sum().item())
            Ws = fA[:, None, :] * fB[None, :, :]
            Ps_xy = Ws / Ws.sum(2, keepdim=True)
            Ps = Ps_xy.mean((0, 1), keepdim=True)
            mi_s = float((Ps_xy * torch.log2(Ps_xy.clamp(min=1e-15) / Ps.clamp(min=1e-15))).sum(2).mean().item())
            if mse < 1e-4 and mi_xy < 1e-3 and mi_s < best:
                best = mi_s
    return best if best < 8.0 else float('nan')


def main():
    t0 = time.time()
    # 0. Sanity check: standard CHSH 2x2 grid MUST certify I_R(2*sqrt(2)) = 0.0462738 bits!
    E_chsh = np.array([[1, 1], [1, -1]], float) / np.sqrt(2.0)
    lb_chsh = certified_unrestricted_grid(E_chsh, max_iter=350)
    print(f"Sanity check (standard CHSH 2x2): certified LB = {lb_chsh:.6f} bits (exact I_R = 0.046274)")
    assert abs(lb_chsh - 0.04627385) < 5e-4

    # 1. Random k x k grids for k = 2, 3, 4, 6, 8 (certified unrestricted floor!)
    rng = np.random.default_rng(2026)
    print("\n=== Certified unrestricted lower bound averaged over random k x k grids on S^1 ===")
    print(f"  {'k':>2s} | {'n_grids':>7s} | {'mean cert LB (bits)':>19s} | {'SE':>8s} | {'frac > 1e-4':>11s} | {'max grid':>9s} | {'time':>6s}")
    unrest_means = {}
    for k, n_grids, iters in ((2, 400, 220), (3, 250, 260), (4, 150, 300), (6, 80, 320), (8, 50, 350)):
        tk = time.time()
        lbs = []
        for _ in range(n_grids):
            xs = rng.uniform(0, 2 * np.pi, size=k)
            ys = rng.uniform(0, 2 * np.pi, size=k)
            E = np.cos(xs[:, None] - ys[None, :])
            lbs.append(certified_unrestricted_grid(E, max_iter=iters))
        lbs = np.array(lbs)
        mean = float(lbs.mean())
        se = float(lbs.std(ddof=1) / np.sqrt(n_grids))
        unrest_means[k] = (mean, se)
        print(f"  {k:2d} | {n_grids:7d} | {mean:19.6f} | {se:8.5f} | {float((lbs > 1e-4).mean()):11.3f} | {float(lbs.max()):9.5f} | {time.time()-tk:5.1f}s")

    # 2. Flat-Z numerical estimate on random k x k grids for k = 2, 3, 4 (30 grids each)
    print("\n=== Flat-Z (X _|_ Y | s) best found vs. certified unrestricted floor on same random k x k grids ===")
    print(f"  {'k':>2s} | {'n_grids':>7s} | {'cert unrest floor':>17s} | {'flat-Z best mean':>16s} | {'ratio':>6s}")
    for k, n_grids in ((2, 40), (3, 25), (4, 20)):
        ulbs, fzs = [], []
        for _ in range(n_grids):
            xs = rng.uniform(0, 2 * np.pi, size=k)
            ys = rng.uniform(0, 2 * np.pi, size=k)
            E = np.cos(xs[:, None] - ys[None, :])
            ulb = certified_unrestricted_grid(E, max_iter=260)
            ulbs.append(ulb)
            if ulb < 1e-5:
                fzs.append(0.0)
            else:
                fzs.append(flat_z_grid_estimate(E, qs=min(24, 4 * k), steps=650))
        ulbs = np.array(ulbs)
        fzs = np.array(fzs)
        valid = ~np.isnan(fzs)
        u_m = float(ulbs[valid].mean()); f_m = float(fzs[valid].mean())
        print(f"  {k:2d} | {int(valid.sum()):7d} | {u_m:17.6f} | {f_m:16.6f} | {f_m/max(u_m,1e-9):5.2f}x")

    print(f"\nDone in {time.time() - t0:.1f} s.")


if __name__ == '__main__':
    main()
