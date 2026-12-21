# Local Spacetime Actions (All-at-Once Models): Structural Bounds, Cost Ledger, and Signed Weights

18 December 2026.

Companion to `notes/NOTE_emulators.md`, `notes/NOTE_bell_trial_prices.md`, and `notes/PROOF_feasibility.md`. Background: K. B. Wharton and N. Argaman, *Rev. Mod. Phys.* **92**, 021002 (2020), arXiv:1906.04313.

## Status

- **Proved on paper (short, self-contained):**
  - *Equivalence of flat-$Z$ local product weights and causal common cause* (Proposition 1): a non-negative local spacetime action with uniform independent settings and constant normaliser $Z(x, y) \equiv 1$ is mathematically identical to a forward-in-time common-cause model satisfying $X \perp Y \mid s$.
  - *Symmetric flat-$Z$ dichotomy* (Proposition 2): with identical lab weights ($M_A = M_B$, lossless propagator $T = I$) and constant $Z$, positive weights obey $S \le 2$ (Gram matrix), whereas signed weights with $E(0) \le 1$ obey $S \le 2\sqrt2$ (inner-product / Tsirelson representation).
  - *Disjoint supports and finite-bandwidth obstruction* (Proposition 3): under positive weights on $S^1$, $E(0) = 1$ forces $w_+(\theta)w_+(\theta+\pi) = 0$ a.e., so no finite-degree non-negative trigonometric polynomial achieves $E(0) = 1$.
  - *Concavity lower bound on continuous $S^1$* (Section 4): for any mixture of finite setting grids covering $U(S^1 \times S^1)$, $I_{\text{cont}}(s : X, Y) \ge \mathbb{E}_G[I_{\min}(G)]$.
  - *All-at-once bypass of F2 and midpoint-cut communication bound* (Proposition 4, Spec C $\times$ F2): in Variant (i), a 2-bit ($D = 4$) hard-constraint chain transporting the already-computed setting bit $Y = h(\vec{z}_B)$ between the labs reaches $S = 4$, $\delta_{\text{NS}} = 0$, and flat $Z$ for *any* setting function $h$, bypassing F2's second evaluation of $h$ and trading it for P2's hard-zero $1/d$ fragility. By contrast, across any cut that separates raw split inputs $(\vec{z}_L, \vec{z}_R)$ before $h(\vec{z}_L, \vec{z}_R) = \vec{z}_L \cdot \vec{z}_R$ is evaluated (including inside the setting device itself, in either a local or a quantum experiment), standard communication-complexity bounds (Chor and Goldreich 1988; Forster 2002) give $D = q^{T+1} \ge \delta^2\cdot 2^{K/2}$ for positive and `Signed-QP` actions, $D \ge (\delta/\sqrt2)\cdot 2^{K/4}$ for squared `Signed-Feynman`, and $D \ge 2^{K/4}$ for unbounded varying-$Z$ signed models.
- **Verified numerically** (scripts in `verification/spacetime_action/`: `spec_c_spacetime_action.py`, `spec_c_followups.py`, `random_grid_floor.py`, `hall_benchmark_check.py`, `spec_c_x_f2_check.py`):
  - Exact transfer-matrix controls (C0), 1+1D bulk distance doubling (C1), rotor $S^1$ existence / emergence / OOD holdout / bulk-softening tests (C2a–C2d), Fejér–Riesz degree-$K$ frontier, smoothness-off C2c control, warm-started symmetric $Z_{\min}/Z_{\max}$ floor, monotone $\lambda_Z$ Pareto sweep, explicit 8-state local flat-$Z$ CHSH model attaining $I_C(2\sqrt2)$, finite-grid two-sided flat-$Z$ models on $S^1$, pre-registered Hall (2010/2011) benchmark checks on both $S^2$ (random $k \times k$ up to $k = 12$) and $S^1$ (offset-averaged regular $N \times N$ up to $N = 14$), and Spec C $\times$ F2 bond-dimension scaling across $K = 2\text{–}14$ and $D = 1\text{–}16$.
- **Open:**
  - The exact continuous-$S^1$ minimum of $I(s : X, Y)$ for flat-$Z$ local product weights (currently bracketed between the certified unrestricted floor $0.03319$ bits and the exact analytic one-sided upper bound $0.20880$ bits, with finite-grid two-sided models at $q_s = 64$ reaching $0.1856$ at $N = 16$ and $0.2003$ at $N = 32$).
  - A certified non-convex lower bound specifically for flat-$Z$ (causal) models on $k \times k$ grids with $k \ge 3$.

## What is new here

1. **Flat-$Z$ all-at-once models are causal common-cause models.** Once settings are uniform and independent ($Z(x, y) \equiv 1$), local positive spacetime weights buy nothing beyond an ordinary forward-in-time common cause ($X \perp Y \mid s$). Reaching the cheaper retrocausal minimum ($I_R = 0.0463$ bits on CHSH) requires either a setting-dependent normaliser $Z(x, y)$—which correlates the settings if they are part of the history—or a factor directly coupling the two setting sources.
2. **A clean $2\times 2$ separation between positive and signed weights.** With flat $Z$ and symmetric labs, positive weights stop at Bell's bound ($S \le 2$), while signed weights obeying $E(0) \le 1$ stop at Tsirelson's bound ($S \le 2\sqrt2$), with smoothness selecting $\cos\Delta$ over higher harmonics such as $\cos 7\Delta$. Allowing either a varying $Z$ or asymmetric labs lets both classes reach $S = 4$.
3. **Exact zeros are unavoidable under positivity, and fragile to softening.** Sustaining $S(d) > 2$ at large separation $d$ requires exact zeros ($w = 0$) in the bulk propagator; strictly positive translation-invariant 1+1D actions decay exponentially by Perron–Frobenius. Softening bulk zeros by $\varepsilon > 0$ produces an exact $1/d$ tolerance law ($d\cdot\varepsilon_*(d) \to 0.2855$ for $d = 2\text{–}64$). On $S^1$, exact zeros on half the circle are also required for $E(0) = 1$, barring any finite-degree non-negative trigonometric polynomial.
4. **Exact price of locality in the all-at-once picture, and tight pinching of the unrestricted $S^1$ minimum.** For the four CHSH settings at $2\sqrt2$, local positive product weights with flat $Z$ cost exactly $I_C(2\sqrt2) = 0.08017$ bits ($1.73\times$ the unrestricted $I_R = 0.04627$ bits), or $0.12757$ bits if one lab carries all the weight. On continuous $S^1$, the exact analytic one-sided upper bound is $0.20880$ bits, while Hall's (2010/2011) piecewise-constant singlet model restricted to a great circle costs $0.03494$ bits (vs. $0.02804$ bits on the sphere $S^2$ and $0.06629$ bits worst-case capacity). Certified offset-averaged regular-grid duality reaches $0.03319$ bits at $N = 14$, pinching the true unrestricted continuous-$S^1$ minimum to $[0.03319,\; 0.03494]$ bits (95% tight) and confirming that uniform continuous settings are strictly cheaper per trial than the four CHSH settings ($0.04627$ bits).
5. **Pre-registered holdout falsification and diagnosis.** Contrary to our pre-registered prediction P3c ($\ge 0.02$), `Pos-zeros` trained only on the four CHSH angles with a smoothness penalty generalised to $\cos\Delta$ to max error $0.0107$. Switching the smoothness penalty off destroys generalisation across every class (median held-out max error $0.97\text{–}1.43$), isolating the smoothness prior as the source of the cosine interpolation. The smoothness-on figure is the lowest-loss run of 25, of which 12 started near the cosine (see C2c below).

---

## 1. Model Classes and the Flat-$Z$ Equivalence

We compare four weight classes on two 1+1D spacetime geometries with exact transfer-matrix contraction:

| Class | Weight rule | Probability rule | Physical role |
|---|---|---|---|
| **Pos-strict** ($w > 0$) | $w = \exp(u)$ | $P \propto \prod_p w_p$ | Smooth finite-temperature action (Perron–Frobenius) |
| **Pos-zeros** ($w \ge 0$) | $w = \operatorname{ReLU}(u)^2$ | $P \propto \prod_p w_p$ | Hard-constraint / zero-temperature non-negative action |
| **Signed-QP** ($w \in \mathbb{R}$) | $w = u$ | $P \propto \sum_\phi \prod_p w_p$, with $P(a,b\mid x,y) \ge 0$ | Signed quasi-probability weights |
| **Signed-Feynman** ($w \in \mathbb{R}$) | $w = u$ | $P \propto \big\vert \sum_\phi \prod_p w_p\big\vert ^2$ | Squared-amplitude interference |

Two setting conventions are kept strictly separate:
- **Variant (i) (settings as dynamical fields):** $X, Y$ are variables inside the spacetime action; $P(x, y, a, b)$ is a marginal of one globally normalised Gibbs distribution.
- **Variant (ii) (boundary inputs):** $x, y$ enter local lab weights $M_A(x, a, s)$ and $M_B(y, b, s)$ coupled to a shared hidden state $s$ (propagated across $d/2$ links per wing by a bulk transfer matrix $T$), giving unnormalised weights
  $$W(a, b \mid x, y) \;=\; \sum_{s, s'} M_A(x, a, s)\,(T^d)_{s s'}\,M_B(y, b, s'), \qquad Z(x, y) \;=\; \sum_{a, b} W(a, b \mid x, y),$$
  and conditional probabilities $P(a, b \mid x, y) = W(a, b \mid x, y) / Z(x, y)$.

Define the outcome-summed local factors $f_A(x, s) := \sum_a M_A(x, a, s)$ and $f_B(y, s) := \sum_b M_B(y, b, s)$, and outcome differences $g_A(x, s) := M_A(x, +1, s) - M_A(x, -1, s)$ (and similarly $g_B$). When $T = I$ (lossless propagation),
$$Z(x, y) \;=\; \sum_s f_A(x, s)\,f_B(y, s), \qquad E(x, y) \;=\; \frac{\sum_s g_A(x, s)\,g_B(y, s)}{Z(x, y)}.$$
If $x, y$ are part of a single all-at-once history distribution, then $P(x, y) \propto Z(x, y)$. A varying $Z(x, y)$ therefore either leaves the setting sources unexplained (external conditioning in Variant (ii)) or directly correlates the observed setting frequencies $P(x, y)$ (Variant (i), ruled out by logged setting statistics whenever $Z_{\min}/Z_{\max} < 1$).

### Proposition 1 (Flat-$Z$ local product weights $\iff$ causal common cause)
Let $X, Y$ be independent with marginal distributions $P(x), P(y) > 0$, and let $P(s \mid x, y)$ be a hidden-state distribution. The following are equivalent:
1. *(Local positive product weights with flat normaliser)* There exist non-negative local factors $f_A(x, s), f_B(y, s) \ge 0$ such that $P(s \mid x, y) = f_A(x, s)\,f_B(y, s)$ and $Z(x, y) = \sum_s f_A(x, s)\,f_B(y, s) \equiv 1$ for all $(x, y)$.
2. *(Forward-in-time causal common cause)* $X \perp Y \mid s$, i.e., $P(x, y \mid s) = P(x \mid s)\,P(y \mid s)$ for every $s$ with $P(s) > 0$.

*Proof.*
- **(1 $\Rightarrow$ 2):** With $Z(x, y) \equiv 1$ and $X \perp Y$, the joint distribution is $P(x, y, s) = P(x)P(y)P(s \mid x, y) = \big(P(x)f_A(x, s)\big)\big(P(y)f_B(y, s)\big)$. This factors into a function of $(x, s)$ times a function of $(y, s)$, so $X \perp Y \mid s$.
- **(2 $\Rightarrow$ 1):** By Bayes' rule and $X \perp Y \mid s$,
  $$P(s \mid x, y) \;=\; \frac{P(x \mid s)\,P(y \mid s)\,P(s)}{P(x)\,P(y)} \;=\; f_A(x, s)\,f_B(y, s),$$
  setting $f_A(x, s) := \frac{P(x \mid s)\sqrt{P(s)}}{P(x)} \ge 0$ and $f_B(y, s) := \frac{P(y \mid s)\sqrt{P(s)}}{P(y)} \ge 0$. Summing over $s$ gives $Z(x, y) = \sum_s P(s \mid x, y) \equiv 1$. $\square$

**Consequence.** An all-at-once model with local positive weights and flat $Z$ has the exact same statistical power and measurement-dependence cost as an ordinary forward-in-time common-cause model (Hall and Branciard's causal class, arXiv:2007.11903). Describing it as retrocausal buys nothing extra unless $Z(x, y)$ varies or a non-factorising weight couples the two setting sources directly.

---

## 2. Structural Bounds: The $2\times 2$ Dichotomy and Finite Bandwidth

### Proposition 2 (Symmetric flat-$Z$ dichotomy)
Take lossless transport ($T = I$) and symmetric labs ($M_A = M_B$, so $f_A = f_B = f$ and $g_A = g_B = g$) with a flat normaliser $Z(x, y) = \sum_s f(x, s) f(y, s) \equiv Z_0 > 0$:
1. **Positive weights ($M \ge 0$):** $Z(x, y) = \langle f_x, f_y \rangle$ is a real Gram matrix. Since $\|f_x - f_y\|^2 = Z(x, x) + Z(y, y) - 2Z(x, y) = 0$, the vector $f_x$ is independent of $x$. Hence $P(s \mid x, y) = f(s)^2 / Z_0$ does not depend on $(x, y)$, and Bell's theorem gives $S \le 2$.
2. **Signed weights ($M \in \mathbb{R}$, $f_x \equiv f_0$, $E(0) \le 1$):** Writing $\hat{g}_x(s) := g(x, s) / \sqrt{Z_0}$, the condition $E(x, x) = \|\hat{g}_x\|^2 \le 1$ makes $E(x, y) = \langle \hat{g}_x, \hat{g}_y \rangle$ an inner product of vectors of norm at most $1$. By Tsirelson's characterisation, $S \le 2\sqrt2$.
3. **Breaking symmetry or flatness:** Dropping either $Z \equiv \text{const}$ or $M_A = M_B$ allows both positive and signed weights to reach $S = 4$.

*(Remark on shape vs. ceiling.)* In part (2) on $S^1$ with $E(\Delta) = \cos(k\Delta)$, every odd harmonic $k \equiv \pm 1 \pmod 8$ achieves $S = 2\sqrt2$ on the standard CHSH angles (for example, $3\cos(7\pi/4) - \cos(21\pi/4) = 2\sqrt2$, verified in `spec_c_followups.py`). The inner-product structure supplies the $2\sqrt2$ ceiling and unit visibility $E(0) = 1$; a smoothness bias selects the lowest harmonic $k = 1$.

| | Positive weights ($w \ge 0$) | Signed weights (inner products, $E(0) \le 1$) |
|---|---|---|
| **Flat $Z$, symmetric labs** | $S \le 2$ | $S \le 2\sqrt2$ ($\cos\Delta$ at smoothest optimum) |
| **Varying $Z$ or asymmetric labs** | Up to $S = 4$ | Up to $S = 4$ |

### Proposition 3 (Disjoint supports and no finite-bandwidth positive solution on $S^1$)
Consider a rotation-covariant rotor model on $S^1$ with flip symmetry $M(\theta + \pi, a) = M(\theta, -a)$ (which enforces exact no-signalling $\delta_{\text{NS}} = 0$) and $w_+(\theta) := M(\theta, +1) \ge 0$. Then:
1. $E(0) = 1$ holds if and only if $w_+(\theta)\,w_+(\theta + \pi) = 0$ almost everywhere on $S^1$ (i.e., $w_+$ vanishes on a half-circle, forcing $|g(\theta)| = f(\theta)$ a.e.).
2. Consequently, no nonzero finite-degree non-negative trigonometric polynomial $w_+(\theta) = \big|\sum_{m=0}^K c_m e^{im\theta}\big|^2$ can achieve $E(0) = 1$.

*Proof.* At $\Delta = 0$, $1 - E(0) = \frac{2\int w_+(\theta)w_+(\theta+\pi)\,d\theta}{\int (w_+(\theta)+w_+(\theta+\pi))^2\,d\theta/2}$ vanishes iff $w_+(\theta)w_+(\theta+\pi) = 0$ a.e. A nonzero trigonometric polynomial of degree $K$ has at most $2K$ zeros on $S^1$, so $w_+(\theta)w_+(\theta+\pi)$ cannot vanish on a set of positive measure. $\square$

The Fejér–Riesz numerical frontier (`spec_c_followups.py`, $N = 128$ circle) quantifies how slowly finite-bandwidth positive weights approach $\cos\Delta$, compared with degree-1 signed weights:

| Model / degree $K$ | $1 - E(0)$ | $\max_\Delta \vert E(\Delta) - \cos\Delta\vert $ | CHSH $S$ | $Z_{\min}/Z_{\max}$ |
|---|---|---|---|---|
| Positive trig poly, $K = 1$ | $0.50000$ | $0.50000$ | $1.4142$ | $1.0000$ |
| Positive trig poly, $K = 2$ | $0.10102$ | $0.10102$ | $2.8006$ | $0.8158$ |
| Positive trig poly, $K = 4$ | $0.03576$ | $0.03576$ | $2.9060$ | $0.2287$ |
| Positive trig poly, $K = 8$ | $0.01430$ | $0.01430$ | $2.8211$ | $0.5025$ |
| Positive trig poly, $K = 12$ | $0.01128$ | $0.01128$ | $2.8237$ | $0.1597$ |
| **Signed-QP**, $K = 1$: $1 + a\sqrt2\cos\theta$ | $0$ | $7.8\times 10^{-16}$ | $2.8284$ | $1.0000$ |
| **Signed-Feynman**, $q = 2$ spinor | $0$ | $< 10^{-15}$ | $2.8284$ | $1.0000$ |

---

## 3. Experimental Results (Stages C0–C2)

All runs below are exact transfer-matrix contractions on CPU (`verification/spacetime_action/spec_c_spacetime_action.py`, `spec_c_followups.py`).

### Stage C0 — Positive controls
Every control passed to machine precision:
- **Newman–Moore transfer matrix** (Geometry 1, Variant (i), $d = 6, 12$): exact match to $S = \frac32\mu_k(1+\mu_k)$ ($\mu_k = \eta^{3^{k+1}}$) at $\eta = 1.00$ ($S = 3.000000$) and $\eta = 0.99$ ($S = 2.867669, 2.622047$), error $< 10^{-11}$.
- **Analytic positive rotors** (Geometry 2, $q = 32$): $(1 + a\cos\theta)^2$ gives $S = 16\sqrt2/9 = 2.514157$ (error $< 10^{-12}$); $\max(0, a\cos\theta)$ gives $E(0) = 1.0000$, $S = 3.519$.
- **Signed controls**: `Signed-QP` $1 + a\sqrt2\cos\theta$ and $q = 2$ `Signed-Feynman` spinor reproduce $\cos\Delta$ to $< 10^{-12}$ with $Z_{\min}/Z_{\max} = 1.000000$ and $S = 2\sqrt2$.

### Stage C1 — 1+1D bulk distance doubling ($d = 2, 4, 8, 16$)
- **Exact constructions vs. bulk softening:**
  - A 4-state `Pos-zeros` PR-box bulk action sustains $S = 4.0000$, $\delta_{\text{NS}} = 0$, and flat $Z$ at every $d \in \{2, 4, 8, 16\}$ ($|\lambda_2/\lambda_1| = 1$).
  - A `Signed-Feynman` singlet bulk action sustains $S = 2.8284$ at every $d$ ($|\lambda_2/\lambda_1| = 1$).
  - Softening the `Pos-zeros` bulk by $\varepsilon > 0$ (`Pos-strict`) opens a Perron–Frobenius spectral gap $|\lambda_2/\lambda_1| = 1 - \varepsilon$ and kills the violation:
    - $\varepsilon = 0.05$: $S(d) = 3.603 \to 3.251 \to 2.648 \to 1.757$ across $d = 2, 4, 8, 16$.
    - $\varepsilon = 0.10$: $S(d) = 3.233 \to 2.619 \to 1.718 \to 0.740$ across $d = 2, 4, 8, 16$.
- **Variant (i) thermal Newman–Moore:** $S(6) \to S(12)$ is $3.000 \to 3.000$ at $\eta = 1$, $2.868 \to 2.622$ at $\eta = 0.99$, and $1.891 \to 0.806$ at $\eta = 0.90$.
- **Optimisation landscape note:** Starting from random weights in C1 (`Pos-zeros`), blind Adam never escaped $S \le 2$ (16 restarts, $H = 3$); hard-zero solutions sit on a measure-zero boundary where `ReLU` gradients vanish.

### Stage C2 — Rotor $S^1$ curve shape, emergence, OOD holdout, and bulk noise ($q = 32$)

| Stage / objective | `Pos-strict` | `Pos-zeros` | `Signed-QP` | `Signed-Feynman` (unconstrained rotor) |
|---|---|---|---|---|
| **C2a** (fit all 16 angles to $\cos\Delta$): max err | $2.4\times 10^{-5}$ | $3.8\times 10^{-8}$ | $1.0\times 10^{-9}$ | $3.0\times 10^{-8}$ |
| C2a: $E(0)$ / exact zeros / $Z_{\min}/Z_{\max}$ | $0.99998$ / 28 near-0 / $2.3\times 10^{-4}$ | $1.00000$ / 16 / $0.817$ | $1.00000$ / 0 / $0.842$ | $1.00000$ / 1 / $0.442$ |
| **C2b** (max $S$ + MDL, no cosine): $S$ | $4.0000$ | $4.0000$ | $4.0037$ | $4.0000$ |
| C2b: $\max\vert E - \cos\vert $ | $0.460$ | $0.460$ | $0.294$ | $0.453$ |
| **C2c** (4 CHSH angles + **smoothness ON**): holdout max err | $0.0716$ | **$0.0107$** | $0.0067$ | $0.1277$ |
| C2c (smoothness ON): $E(0)$ / $Z_{\min}/Z_{\max}$ | $0.928$ / $0.852$ | $0.989$ / $0.884$ | $1.000$ / $0.998$ | $0.872$ / $0.745$ |
| **C2c** (4 CHSH angles, **smoothness OFF**, 10 runs): median holdout err | $1.226$ | $1.302$ | $0.972$ | $1.431$ |
| C2c (smoothness OFF): median $S_{\max}$ | $2.828$ | $2.828$ | $2.828$ | $3.308$ |

Key findings from C2:
1. **Existence (C2a):** `Pos-zeros` matches $\cos\Delta$ to MSE $2.4\times 10^{-16}$, using 16 exact zeros on half the circle, an asymmetric profile, $Z_{\min}/Z_{\max} = 0.817$, and $I(X, Y : \theta) = 0.168$ bits on the four CHSH settings. `Pos-strict` mimics this only by driving weights down to $\sim 10^{-5}$ ($Z_{\min}/Z_{\max} = 2.3\times 10^{-4}$, spectral roughness $87.4$ vs. $5.5$).
2. **Non-emergence of $2\sqrt2$ (C2b):** Under max-$S$ + MDL with no cosine target, every varying-$Z$ class jumps to $S = 4.000$ (including unconstrained non-unitary rotor `Signed-Feynman`). Stopping at $2\sqrt2$ requires the flat-$Z$ inner-product / unitary structure (Proposition 2).
3. **OOD holdout and smoothness control (C2c):** With smoothness on, `Pos-zeros` generalised from the 4 CHSH angles to the 12 held-out angles with max error $0.0107$ ($E(0) = 0.989$), **falsifying our pre-registered prediction P3c** ($\ge 0.02$). Switching the smoothness penalty off collapses generalisation across all four classes (median held-out max error $0.97\text{–}1.43$), confirming that the cosine interpolation came from the smoothness prior rather than from the positive weight class. **Caveat:** 12 of the 25 smoothness-on starts were the cosine plus noise, and the run with the lowest training loss was reported, so $0.0107$ is not a success rate from random starts. Random-start tests are in `NOTE_reflection_positivity.md`.
4. **Bulk softening law (C2d):** Replacing $T = I$ with $T_\varepsilon = (1-\varepsilon)I + \varepsilon J/q$ on the C2a `Pos-zeros` cosine solution gives the threshold $\varepsilon_*(d)$ at which $S(d, \varepsilon)$ drops to $2.1$:

| $d$ | $2$ | $4$ | $8$ | $16$ | $32$ | $64$ |
|---|---|---|---|---|---|---|
| $\varepsilon_*(d)$ | $0.13330$ | $0.06903$ | $0.03513$ | $0.01772$ | $0.00890$ | $0.00446$ |
| $d \cdot \varepsilon_*(d)$ | $0.2666$ | $0.2761$ | $0.2811$ | $0.2836$ | $0.2848$ | $0.2855$ |

This matches the exact spectral-gap law $(1 - \varepsilon_*)^d = 2.1 / (2\sqrt2)$, whose asymptote is $d\cdot\varepsilon_*(d) \to \ln(2\sqrt2 / 2.1) = 0.2978$ (slightly below at $2.1$ because the $Z$-modulation shifts the finite-$\varepsilon$ correlator slightly).

---

## 4. Cost Ledger: Setting–State Correlation vs. Normaliser Variation

### Flattest symmetric $Z$ found, and asymmetric Pareto frontier ($N = 16$ angles, `spec_c_followups.py`)
- **Flattest symmetric $Z$ found:** On the $N = 16$ angle grid, symmetric rotor weights reproducing $\cos\Delta$ (max error $8.9\times 10^{-6}$) reach $Z_{\min}/Z_{\max} = 0.89104$. This is the flattest normaliser the optimiser found, so it is an upper bound on the variation the class needs ($\Delta Z \le 10.9\%$ achievable), not a floor. The certified lower bound is $\Delta Z \ge 1.73\%$ over all pairs at $S = 2\sqrt2$ (`notes/NOTE_bell_experiments.md`, Section 3). Warm-starting the general symmetric non-rotor class ($M_A = M_B$, not restricted to shift-invariant weights) from that exact rotor solution gives the same $Z_{\min}/Z_{\max} = 0.89104$, confirming consistency (and Proposition 2 rules out $Z_{\min}/Z_{\max} = 1$).
- **Asymmetric trade-off ($I(s : X, Y)$ vs. $I(X : Y)$):** Dropping lab symmetry allows $Z$ to approach flatness ($I(X : Y) \to 0$) at the price of higher setting–state mutual information $I(s : X, Y)$. A monotone downward-warm-started sweep on $N = 16$, $q_s = 16$ (all points matching $\cos\Delta$ to max error $\le 6.5\times 10^{-5}$):

| $\lambda_Z$ | $I(s : X, Y)$ (bits) | $I(X : Y)$ (bits) | $Z_{\min}/Z_{\max}$ | $\max \vert E - \cos\vert $ |
|---|---|---|---|---|
| $1000$ | $0.17532$ | $3.0\times 10^{-6}$ | $0.9929$ | $6.5\times 10^{-5}$ |
| $100$ | $0.15918$ | $6.4\times 10^{-5}$ | $0.9739$ | $5.8\times 10^{-5}$ |
| $10$ | $0.12654$ | $7.5\times 10^{-4}$ | $0.9114$ | $5.6\times 10^{-5}$ |
| $1$ | $0.11506$ | $1.12\times 10^{-3}$ | $0.8927$ | $5.7\times 10^{-5}$ |
| $0$ | $0.11174$ | $1.20\times 10^{-3}$ | $0.8894$ | $5.7\times 10^{-5}$ |

### Price of locality with flat $Z$: 4 CHSH settings vs. continuous $S^1$

By Proposition 1, the flat-$Z$ local-product minimum is identical to Hall and Branciard's causal minimum ($X \perp Y \mid s$):

| Model class | Four CHSH settings ($S = 2\sqrt2$) | Continuous angles on $S^1$ ($E(\Delta) = \cos\Delta$) | Continuous directions on $S^2$ |
|---|---|---|---|
| **Unrestricted** (retrocausal-type; $P(s \mid x, y)$ arbitrary) | $0.04627$ bits (exact, $I_R$) | **$[0.03319,\; 0.03494]$ bits** (certified LB to Hall's model) | $[0.01475,\; 0.02804]$ bits (certified LB at $k=12$ to Hall's model) |
| **Local product weights, flat $Z$** ($= $ common past cause, $X \perp Y \mid s$) | **$0.08017$ bits** (exact, $I_C$) | $\le 0.20880$ bits exact continuum (finite-grid 2-sided, $q_s = 64$: $0.1856$ at $N = 16$, $0.2003$ at $N = 32$); floor $\ge 0.03319$ bits | open |
| **One-sided local weight, flat $Z$** ($f_A \equiv 1$) | **$0.12757$ bits** (exact, $1 - h(1/\sqrt2)$) | **$0.20880$ bits** (exact, $\log_2\pi - \frac{1}{\ln 2}$) | — |

*(For comparison on the spatial cut between the two labs rather than the settings–state cut, the no-signalling minimum $I(X W_A : Y W_B) = I(a:b \mid X, Y)$ is $0.3991$ bits at $S = 2\sqrt2$ and $0.2787$ bits on uniform $S^2$; see `NOTE_bell_trial_prices.md`, Section 3.)*

Details behind the entries (`spec_c_followups.py`, `hall_benchmark_check.py`):
1. **Four CHSH settings:** An explicit 8-state local positive model (the 4 maximal-winning strategies and their global flips, with $f_A(x, s) = P(x \mid s)/\sqrt2$, $f_B(y, s) = P(y \mid s)/\sqrt2$, $q = \sqrt{(4 - 2\sqrt2)/8}$) achieves $S = 2.828427$, $\max|Z - 1| = 2.2\times 10^{-16}$, $\delta_{\text{NS}} = 1.5\times 10^{-17}$, and $I(s : X, Y) = 0.080170 = I_C(2\sqrt2)$ bits ($1.73\times$ above $I_R$). Putting all weight on one wing gives the exact one-sided minimum $1 - h(1/\sqrt2) = 0.127571$ bits.
2. **Continuous $S^1$ upper bounds (flat $Z$):** With deterministic sign outcomes $a(x, \phi) = \operatorname{sgn}\cos(x - \phi)$, $b(y, \phi) = \operatorname{sgn}\cos(y - \phi)$ and one-sided local weights $f_A \equiv 1$, $f_B(y, \phi) = |\cos(y - \phi)|$ (the continuous Brans–Hall model), $Z(x, y) \equiv 1$ and $E(x - y) = \cos(x - y)$ hold identically everywhere on $S^1$, with exact cost $\log_2\pi - \frac{1}{\ln 2} = 0.208801$ bits. On discrete grids at the same $q_s = 64$ hidden-state resolution, two-sided flat-$Z$ models undercut the one-sided Brans–Hall value:
   - $N = 16$, $q_s = 64$: $0.18564$ bits vs. $0.20805$ one-sided ($Z_{\min}/Z_{\max} = 0.9996$, $I(X:Y) = 7.1\times 10^{-9}$, max error $4.5\times 10^{-5}$).
   - $N = 32$, $q_s = 64$: $0.20029$ bits vs. $0.20808$ one-sided ($Z_{\min}/Z_{\max} = 0.9991$, $I(X:Y) = 1.8\times 10^{-8}$, max error $1.0\times 10^{-4}$).
   Whether the continuum flat-$Z$ minimum sits slightly below $0.20880$ bits remains open.
3. **Hall (2010/2011) unrestricted upper bounds and pre-registered certified grid checks (`hall_benchmark_check.py`):**
   In Hall's piecewise-constant singlet model (PRL **105**, 250404 (2010); PRA **84**, 022102 (2011), arXiv:1102.4467), the hidden direction $\lambda$ is reweighted uniformly on each of the two lunes $S_\pm$ defined by $A(x,\lambda)B(y,\lambda) = \pm 1$, giving pairwise KL cost
   $$D_{\text{Hall}}(\varphi) \;=\; D_{\text{KL}}\!\left(\frac{1 - \cos\varphi}{2} \;\Big\|\; \frac{\varphi}{\pi}\right)$$
   for separation angle $\varphi \in [0, \pi]$. Because the marginal over $\lambda$ is uniform under rotational symmetry, Hall's model yields exact analytic benchmarks:
   - **Capacity** (worst-case setting distribution, at $\varphi = 23.817^\circ$): **$0.066287$ bits** ($\approx 1/15$ bit).
   - **Four CHSH settings** ($\varphi = \pi/4, 3\pi/4$): **$0.046274$ bits** (exact $I_R(2\sqrt2)$).
   - **Uniform settings on the sphere $S^2$** ($\int_0^\pi D_{\text{Hall}}(\varphi)\frac{\sin\varphi}{2}\,d\varphi$): **$0.028035$ bits**.
   - **Uniform settings on a great circle $S^1$** ($\frac{1}{\pi}\int_0^\pi D_{\text{Hall}}(\varphi)\,d\varphi$): **$0.034936$ bits**.

   By concavity of $I(s : X, Y)$ in $P(X, Y)$ for a fixed channel $P(s \mid X, Y)$, any mixture of finite $k \times k$ setting grids covering the uniform distribution gives $I_{\text{cont}}(s : X, Y) \ge \mathbb{E}_G[I_{\min}(G)]$. (Shifted CHSH quartets only cover $\Delta \equiv \pm\pi/4, \pm 3\pi/4$, a set of measure zero, so $I_C(2\sqrt2) = 0.0802$ does *not* follow by quartet averaging.) For each finite grid $G$, the unrestricted minimum is convex and its Csiszár dual
   $$I_{\min}^{\text{unrest}}(G) \;\ge\; \frac{1}{\ln 2}\!\left[\operatorname{mean}(\beta \odot E - \ln c) - \ln \max_{a, b \in \{\pm 1\}^k} \operatorname{mean}\!\left(\frac{e^{\beta \odot (ab^T)}}{c}\right)\right]$$
   is certified exactly by enumerating the $2^{k-1}$ Alice sign vectors (passing the standard CHSH $2\times 2$ check at $0.046274$ bits exact). Both pre-registered consistency checks against Hall's exact upper bounds pass:

   - *Sphere $S^2$ (random $k \times k$ grids; must stay $\le 0.028035$ bits):*

   | $k$ ($n$ grids) | Certified LB (bits) | $\le 0.028035$ |
   |---|---|---|
   | $2$ ($400$) | $0.00166 \pm 0.00024$ | PASS |
   | $4$ ($150$) | $0.00590 \pm 0.00037$ | PASS |
   | $6$ ($80$) | $0.00937 \pm 0.00042$ | PASS |
   | $8$ ($50$) | $0.01240 \pm 0.00040$ | PASS |
   | $10$ ($30$) | $0.01284 \pm 0.00081$ | PASS |
   | $12$ ($16$) | $0.01475 \pm 0.00071$ | PASS |

   - *Circle $S^1$ (offset-averaged regular $N \times N$ grids; must stay $\le 0.034936$ bits; random $k \times k$ in `random_grid_floor.py` rises $0.00614 \to 0.02443$ for $k = 2 \to 8$):*

   | Regular grid $N \times N$ | Offset-averaged certified LB (bits) | Exact Hall$(G)$ (bits) | Ratio LB / Hall | $\le 0.034936$ |
   |---|---|---|---|---|
   | $4 \times 4$ | $0.025470$ | $0.033342$ | $0.764$ | PASS |
   | $6 \times 6$ | $0.030163$ | $0.034652$ | $0.871$ | PASS |
   | $8 \times 8$ | $0.031985$ | $0.034858$ | $0.918$ | PASS |
   | $10 \times 10$ | $0.032564$ | $0.034915$ | $0.933$ | PASS |
   | $12 \times 12$ | $0.033004$ | $0.034930$ | $0.945$ | PASS |
   | $14 \times 14$ | **$0.033186$** | $0.034963$ | **$0.949$** | PASS |

   This proves that the true unrestricted continuous-$S^1$ minimum lies in $[0.03319,\; 0.03494]$ bits (and that uniform continuous settings on both $S^1$ and $S^2$ are strictly cheaper per trial than the four CHSH settings, $0.04627$ bits).
   - *Conjecture (optimality of Hall's model on $S^1$):* The gap $0.034936 - \text{LB}(N)$ shrinks as $\approx 0.024 / N$ for $N = 8\text{–}14$, suggesting that Hall's piecewise-constant model ($0.034936$ bits) may be optimal for uniform settings on $S^1$. The data support this within the 5% bracket, but nothing proves it.

### Proposition 4: Complicated settings in Variant (i) (Spec C $\times$ F2)
Does a local all-at-once action in Variant (i) pay the setting-complexity cost of Theorem F2 (`PROOF_feasibility.md`, `ComplicatedSettings.lean`) when the settings are $X = h(\vec{z}_A)$ and $Y = h(\vec{z}_B)$ on $K$-cell patches? **No—an all-at-once action bypasses F2's second evaluation of $h$, trading computation cost for the hard-zero fragility of P2:**

1. **Variant (i) bypasses F2 via a 2-bit ($D = 4$) hard-constraint transport chain.** Let each lab's setting device compute $X = h(\vec{z}_A)$ and $Y = h(\vec{z}_B)$ once locally (paying the same internal cost as a setting device in a quantum experiment). Connect the two labs with a hard-constraint chain carrying two bits $(c, r)$ ($D = 4$): constrain $c$ to equal $Y$ at Bob's lab and $r$ to be a shared uniform bit, and set $A = (X \wedge c) \oplus r$, $B = r$. For every $(\vec{z}_A, \vec{z}_B, r)$ there is exactly one satisfying history for $(c, A, B)$, so $Z$ is identically flat, $(\vec{z}_A, \vec{z}_B)$ remain uniform and independent, $\delta_{\text{NS}} = 0$, and $A \oplus B = X \wedge Y$ gives $S = 4$ for *any* setting function $h$ of arbitrary complexity $K$—with bond dimension $D = 4$ between the labs (a one-sided flat-$Z$ causal model in Proposition 1, with $I(c : Y) = 1$ bit). In a forward-in-time model (F2), the far side must re-evaluate $h$ (or precompute it in the start); an all-at-once model transports the already-computed bit $Y$ instead. The cost moves to the exact hard zeros along the chain and their $1/d$ bulk-softening sensitivity (`spec_c_x_f2_check.py`: $S = 4.000$ at $\varepsilon = 0$ for all $d$; softening to $\varepsilon = 0.05$ drops $S(d) = 3.610 \to 3.258 \to 2.654 \to 1.761$ across $d = 2, 4, 8, 16$, and $\varepsilon = 0.10$ gives $3.240 \to 2.624 \to 1.722 \to 0.741$).

2. **What the midpoint-cut bond-dimension bound actually measures (application of standard communication complexity).** If instead we cut across raw split inputs $(\vec{z}_L, \vec{z}_R)$ *before* $h$ is evaluated (either inside the setting device itself—which applies equally to a quantum experiment's setting device—or across a bulk chain prohibited from reading the setting device's output bit), let $\alpha \in \{1, \dots, D\}$ be the cut variable of a 1+1D column of height $T + 1$ ($D = q^{T+1}$).
   - *Cut-to-CHSH inequality:* Because $\alpha$ is correlated with $X$ in Variant (i), Theorem F2.2's independence hypothesis does not apply; the appropriate inequality is the measurement-dependence bound $S \le 2 + 2\,\mathbb{E}_\alpha\big|\mathbb{E}[(-1)^X \mid \alpha]\big|$ (one-sided, with $\delta := \mathbb{E}_\alpha|\mathbb{E}[(-1)^X \mid \alpha]| \ge (S - 2)/2$; or the two-sided form $2 + 2\varepsilon_A + 2\varepsilon_B + 2\varepsilon_A\varepsilon_B$).
   - *Parity is cheap:* For $h(\vec{z}) = \bigoplus_{i=1}^K z_i$, a 1D XOR-plaquette chain gives $\delta = 1$ at $D = 2$ for every $K$.
   - *Split inner-product bent $h(\vec{z}_L, \vec{z}_R) = \vec{z}_L \cdot \vec{z}_R \pmod 2$ ($K = 2m$, $M := 2^m = 2^{K/2}$, $H_{u,v} := (-1)^{u\cdot v}$, $\|H\|_{\text{op}} = \sqrt{M} = 2^{K/4}$):* Applying the inner-product discrepancy bound (Chor and Goldreich, *SIAM J. Comput.* **17**, 230 (1988)):
     - **Positive local action (uniform $P(u, v) = M^{-2}$):** $P(u, v, \alpha) = P(\alpha) p_\alpha(u) q_\alpha(v)$ satisfies $\sum_{\alpha=1}^D P(\alpha)^2 \|p_\alpha\|_2^2 \|q_\alpha\|_2^2 \le \sum_{u,v} P(u,v)^2 = M^{-2}$ by nonnegativity. Cauchy–Schwarz over $\alpha$ gives
       $$\delta \;\le\; \sqrt{M}\sum_{\alpha=1}^D P(\alpha)\|p_\alpha\|_2\|q_\alpha\|_2 \;\le\; \sqrt{D}\cdot 2^{-K/4} \quad \Longleftrightarrow \quad D = q^{T+1} \;\ge\; \delta^2 \cdot 2^{K/2}.$$
       *(Why $2^{K/2}$ and not $2^{K/4}$: each of the $D$ cut states carries on average $1/D$ of the mass, so its discrepancy scales as $2^{-K/4}/\sqrt{D}$; summing $D$ pieces gives $\sqrt{D}\cdot 2^{-K/4}$, and solving $\sqrt{D}\cdot 2^{-K/4} \ge \delta$ squares both sides.)* Tight up to $\pi/2$: a random $D$-way partition of $\mathbb{F}_2^m$ achieves $\delta \approx \sqrt{2/\pi}\sqrt{D-1}\cdot 2^{-K/4}$.
     - **Signed linear weights (`Signed-QP`, uniform $P(u, v) = M^{-2}$):** The response matrix $G_{u,v} := 2^K(P(u, v, +1) - P(u, v, -1)) \in [-1, 1]$ has matrix rank $\le D$ and $\|G\|_F \le M$, so $|\langle G, H\rangle| \le \|H\|_{\text{op}}\|G\|_* \le M^{3/2}\sqrt{D}$, giving the same bound $D \ge \delta^2\cdot 2^{K/2}$.
     - **Squared amplitudes (`Signed-Feynman`) and unbounded varying-$Z$ signed models (exponent $K/4$):** Squaring a rank-$D$ amplitude gives rank $\le 2D^2$, yielding $D \ge (\delta/\sqrt2)\cdot 2^{K/4}$. When $Z(u, v) > 0$ is unconstrained (Variant (ii)), Forster's sign-rank bound (Forster, *J. Comput. Syst. Sci.* **65**, 612 (2002)) gives $D \ge \operatorname{rank}_\pm(H) = 2^{K/4}$ at $\delta = 1$.

**Numerical verification (`spec_c_x_f2_check.py`, $K = 4\text{–}14$, $D = 1\text{–}16$):**
- Inter-lab transport chain ($D = 4$): exact $S = 4.0000$, $\delta_{\text{NS}} = 0$, flat $Z$ at $\varepsilon = 0$ for all $d$; softening to $\varepsilon = 0.05, 0.10$ drops $S(16)$ to $1.761$ and $0.741$.
- Midpoint cut across split inner-product inputs: every positive partition ($K = 4\text{–}14$), direct positive factorization ($K = 4\text{–}8$), and warm-started signed rank-$D$ matrix ($K = 4\text{–}12$) obeys $\delta \le \sqrt{D}\cdot 2^{-K/4}$ with ratios $0.68\text{–}0.99$. Fitted exponents: $\log_2 \delta$ vs. $K$ at $D = 4$ gives $-0.2436$ (pos) and $-0.2496$ (signed) against $-0.2500$; $\log_2 \delta$ vs. $\log_2(D-1)$ ($K = 14$, pos) gives $+0.4537$ and vs. $\log_2 D$ ($K = 12$, signed) gives $+0.5363$ against $+0.5000$; implied $D_{\min} \propto 2^{\alpha K}$ gives $\alpha = 0.537$ (pos) and $0.465$ (signed) against $0.500 = K/2$. At $K = 100$ and $\delta_* = \sqrt2 - 1$, this gives $D \ge 2^{47.5}$ (positive / `Signed-QP`) and $D \ge 2^{23.2}$ (`Signed-Feynman`, or $2^{25}$ at $\delta = 1$ via Forster).

---

## 5. Pre-Registered Predictions Scorecard and Summary

| Pre-registered prediction | Outcome | Evidence |
|---|---|---|
| **P1** (`Pos-strict` bulk fades exponentially in $d$) | **Confirmed** | Perron–Frobenius gap $\vert \lambda_2/\lambda_1\vert  = 1-\varepsilon$ drives $S(16) < 2$ for $\varepsilon = 0.05, 0.10$; Variant (i) thermal NM decays as $\exp(-c\,d^{\log_2 3})$. |
| **P2** (`Pos-zeros` sustains $S(d)$, $O(1/d)$ bulk softening tolerance) | **Confirmed** | 4-state PR box holds $S = 4$ at all $d$; softening the C2a cosine hit obeys $d\cdot\varepsilon_*(d) \to 0.2855$ across $d = 2\text{–}64$. |
| **P3a–b** (`Pos-zeros` fits $\cos\Delta$ via half-circle zeros; max-$S$ + MDL overshoots $2\sqrt2$) | **Confirmed** | C2a MSE $2.4\times 10^{-16}$ with 16 zeros and $Z_{\min}/Z_{\max} = 0.817$; C2b reaches $S = 4.000$. |
| **P3c** (C2c OOD holdout error $\ge 0.02$ for `Pos-zeros` with smoothness on) | **Falsified** | `Pos-zeros` reached held-out max error $0.0107$ ($E(0) = 0.989$). Smoothness-off rerun yields median error $1.302$, showing the smoothness prior drove the interpolation. |
| **P4** (`Signed-QP` hits exact $\cos\Delta$ with flat $Z = 1$ and degree $1$) | **Confirmed** | $1 + a\sqrt2\cos\theta$: max error $7.8\times 10^{-16}$, $Z_{\min}/Z_{\max} = 1.000000$; Proposition 2 explains the $2\sqrt2$ ceiling. |

**Takeaway.** Putting a non-negative local weight law in all-at-once form does not circumvent the costs of forward-in-time superdeterminism: once settings are uniform and independent ($Z \equiv 1$), the two classes are mathematically identical (Proposition 1). Every correlation price remains modest—$0.080$ bits per CHSH trial and at most $0.209$ bits on continuous $S^1$, well within a low-entropy cosmic budget. What positive spacetime weights do not provide on their own is the unified inner-product structure: to match the singlet correlator they must carry exact zeros ($1/d$ bulk sensitivity), infinite harmonic bandwidth (Proposition 3), and either a setting-correlated normaliser or asymmetric lab dependence, without acquiring a ceiling at $2\sqrt2$.
