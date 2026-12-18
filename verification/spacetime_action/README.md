# Reproduction scripts for `notes/NOTE_spacetime_action.md`

Requires `numpy`, `scipy`, and `torch` (CPU only). Run from anywhere: `python3 verification/spacetime_action/<script>.py`. Pass `--save` to write JSON outputs (and the summary figure for `spec_c_spacetime_action.py`, which additionally requires `matplotlib`).

| Script | Reproduces | Time |
|---|---|---|
| `spec_c_spacetime_action.py` | Stages C0–C2: exact Newman–Moore and analytic rotor controls, 1+1D bulk distance doubling, $S^1$ cosine existence (C2a), max-$S$ + MDL emergence (C2b), CHSH-angle OOD holdout with smoothness on (C2c), and $1/d$ bulk-softening law (C2d). | ~2 min |
| `spec_c_followups.py` | Fejér–Riesz degree-$K$ frontier vs. degree-1 signed weights; C2c smoothness-off control; warm-started symmetric $Z_{\min}/Z_{\max}$ floor ($N = 16$); monotone $\lambda_Z$ Pareto sweep; exact 8-state flat-$Z$ CHSH model ($I_C = 0.08017$ bits); finite-grid two-sided flat-$Z$ models on $S^1$; offset-averaged regular $N\times N$ certified dual bounds. | 35 s |
| `random_grid_floor.py` | Certified Csiszár-dual unrestricted lower bounds averaged over random $k \times k$ setting grids on $S^1$ ($k = 2, 3, 4, 6, 8$), plus standard CHSH $2\times 2$ sanity check ($0.046274$ bits). | 75 s |
| `hall_benchmark_check.py` | Exact Hall (2010/2011) benchmarks (capacity $0.066287$, CHSH $0.046274$, uniform $S^2$ $0.028035$, uniform $S^1$ $0.034936$ bits) and pre-registered certified grid checks on $S^2$ ($k = 2\text{–}12$) and $S^1$ ($N = 4\text{–}14$, pinching the circle minimum to $[0.03319, 0.03494]$ bits). | 30 s |
| `spec_c_x_f2_check.py` | Proposition 4 (Spec C $\times$ F2): 2-bit ($D = 4$) Variant (i) hard-constraint transport chain (bypassing F2 re-evaluation, with $1/d$ softening decay) and midpoint-cut inner-product bond-dimension scaling across $K = 4\text{–}14$, $D = 1\text{–}16$ (fitted $\delta \propto \sqrt{D}\,2^{-K/4}$, $D_{\min} \propto 2^{K/2}$). | 2 s |
