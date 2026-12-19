# Feasibility of Superdeterministic Local Laws: Theorems, Proofs, and Predictions

Proofs: Neon. Numerical checks: the tensor-geometry project. Companion to `NOTE_telescoping_bell.md`.
17–18 December 2026.

## Status

| Part | Status |
|---|---|
| F1 (hot start) | Proofs on paper. Every numerical prediction tested agrees with simulation to sampling error, with two exceptions noted under "Checks of F1". Conjecture F1.2a is open; integer programming confirms it for $g \le 16$. |
| F2 (complicated settings) | F2.2(1) and F2.2(3), one- and two-sided, are checked in Lean (`ComplicatedSettings.lean`). The bias bound of F2.1(3) is checked numerically and sharpened. The rest is proved on paper; the other numerical predictions have not been tested. |
| F3 (large coherent systems) | The $F_{\text{XEB}}$ formula F3.2(2) is proved, and confirmed numerically. F3.1, F3.2(1) and F3.2(3) are sketches; F3.2(3) has no proof below. Conjecture F3.2a is open. |
| F4 (selecting the cosine) | Proofs on paper; the numerical values are confirmed. |

Theorem F2.2(1) and its noisy-access corollary F2.2(3) are formalized in Lean (`lean/BellCeilings/ComplicatedSettings.lean`: `circuit_reduction`, `circuit_agreement`, `noisy_access_chsh_le`, `two_sided_noisy_access_le`). The rest of this note is not.

**Standing setup and conditions.** Throughout, settings $X, Y$ are cell states (or deterministic functions of local regions), with no observers or choices assumed. Every construction and bound enforces:
1. **Strict own-setting light-cone condition:** $X \in L^-(A)\setminus L^-(B)$ ($L_1(A, X) \le t < L_1(B, X)$, gap $g_B = L_1(B, X) - t \ge 1$, $e_X \in V_A$) and $Y \in L^-(B)\setminus L^-(A)$ ($L_1(B, Y) \le t < L_1(A, Y)$, gap $g_A = L_1(A, Y) - t \ge 1$, $e_Y \in V_B$), with $g := \min(g_A, g_B)$.
2. **Independent marginals (no-signalling):** $\delta_{\text{NS}} = 0$, i.e. $\mathbb{E}[A \mid X, Y]$ is independent of $Y$ and $\mathbb{E}[B \mid X, Y]$ is independent of $X$.
3. **Uniformity:** every cell executes the same local translation-invariant rule.

---

# Part I — Statements, Numerical Predictions, and Falsification Criteria

## F1. Hot Start (Thermal vs. Site-Flip Noise, Error Correction, and Inflation)

### Theorem F1.1 — Thermal versus site-flip noise for a four-channel rule
Let the four-channel uniform ballistic rule (`f = 0000111111010010`, `off = [(0,0), (0,-2), (-2,0), (0,2)]`) be scaled by $s = 2^k$ ($k \ge 0$), giving setting separation $d = L_1(X, Y) = 6s$, light-cone gap $g = 2s = d/3$, and noise-free $S = 3$, $\delta_{\text{NS}} = 0$.
1. **Thermal Newman–Moore** ($H = -J\sum_\triangle s_{y+1,x} s_{y,x} s_{y,x+1}$, $\eta := \tanh(\beta J) \in (0, 1)$, triangle defect rate $q_\triangle = \frac{1-\eta}{2}$):
   $$S_{\text{thermal}}^{\text{4-ch}}(s = 2^k,\; \eta) \;=\; \frac{3}{2}\,\mu_k(1 + \mu_k), \qquad \mu_k \;=\; \eta^{3^{k+1}} \;=\; \exp\!\left(-c\, d^{\log_2 3}\right),$$
   with $a = \log_2 3 \approx 1.58496$ and $c = 3^{-\log_2 3}(-\ln\eta) \approx 0.1754(-\ln\eta)$.
2. **Site-flip noise** (each initial cell flipped independently with probability $p \in [0, \frac{1}{2}]$ on a $T = 0$ Newman–Moore start, $q := 1 - 2p$):
   $$S_{\text{site}}^{\text{4-ch}}(s = 2^k,\; p) \;=\; \frac{3}{2}\, q^3(1 + q) \qquad (\text{exact, independent of } d),$$
   crossing $S = 2$ at the distance-independent threshold $p_c \approx 0.0549$ ($q_c \approx 0.8902$).

### Theorem F1.2 — Universal Thermal Decay Bound for Any $m$-Channel Rule
In thermal Newman–Moore at $\eta = \tanh(\beta J) \in (0, 1)$:
1. **Exact duality identity:** Every pair of spins is exactly uniform and independent ($P(X, Y) = \frac{1}{4}$ identically for all $d \ge 1, \eta \in [0, 1]$). For any finite set of spins $U$,
   $$\mathbb{E}\!\left[(-1)^{\bigoplus_{p \in U} s(p)}\right] \;=\; \begin{cases} \eta^{|\mathcal{F}(U)|} & \text{if } U = \partial\mathcal{F}(U) \text{ for a unique finite triangle set } \mathcal{F}(U), \\ 0 & \text{otherwise.} \end{cases}$$
2. **Universal decoding bound:** Let $u_A \subset B_1(A, t)$ be any $m$ cells at distance $\ge g_A$ from $Y$. Then
   $$\operatorname{TV}\!\big(P(Y, u_A),\; \tfrac{1}{2}P(u_A)\big) \;\le\; \frac{1}{2}\, 2^{m/2}\, \eta^{N_{\min}(g_A)},$$
   where $N_{\min}(g) := \min\{|\mathcal{F}| : \partial\mathcal{F} \cap B_1^{\circ}(0, g) = \{(0,0)\}\}$. Unconditionally $N_{\min}(g) \ge \lceil g/2 \rceil$ for all $g \ge 1$ (giving at least exponential decay $a \ge 1$ for every fixed $m$), and for any single-quadrant / Sierpinski-cone filling $N_{\min}^{\text{quad}}(2^r) = 3^r$ (or $\frac{3^r+1}{2}$ in the up-right cone, $a = \log_2 3$).
3. **Conjecture F1.2a (exact universal exponent $a = \log_2 3$):** Over *all* finite mixed-quadrant fillings $\mathcal{F} \subset \mathbb{Z}^2$, $N_{\min}(2^r) = \frac{3^r + 1}{2} = \Theta(g^{\log_2 3})$ for all $r \ge 0$ *(verified exactly by integer linear programming for $g = 1, 2, 4, 8, 12, 16$: $N_{\min} = 1, 2, 5, 14, 28, 41$)*. Consequently, for any fixed-$m$ uniform rule scaled homogeneously with $g = \kappa d$, $S - 2$ decays super-exponentially as $\exp(-c\, d^{\log_2 3})$ with $a = \log_2 3 \approx 1.585$. *(If the rule holds $g = O(1)$ fixed while growing $d \to \infty$, $S$ does not decay with $d$ — the physical decay parameter is the light-cone gap $g$, not $d$ alone.)*

### Theorem F1.3 — Error Correction Inside the Law (Majority over $r$ Copies)
1. **Site-flip noise ($T = 0$ start + i.i.d. flips at rate $p < \frac{1}{2}$): YES, error correction restores distance-independent $S$ at every $p < \frac{1}{2}$.**
   - Replicating each channel across $r$ odd independent noisy copies (channel count $m \to r m$) with majority voting lowers effective bit error to $p_{\text{eff}}(r) = \sum_{j=(r+1)/2}^r \binom{r}{j} p^j(1-p)^{r-j} \le \exp(-2r(\frac{1}{2}-p)^2)$. For the rule of F1.1, $S(r, p) = \frac{3}{2} q_r^3(1+q_r)$ ($q_r = 1 - 2p_{\text{eff}}(r)$) approaches $3$ exponentially in $r$ at any $d$.
   - Even inside **one single 2D Newman–Moore layer**, decoding $Y$ via $r$ disjoint dyadic triangles at scales $2^{j_1}, \dots, 2^{j_r}$ inside $B_1(A, t)$ gives $r$ independent estimates with error $p_2 = 2p(1-p) < \frac{1}{2}$, so $m = O\!\left(\frac{\log(1/\varepsilon)}{(1-2p)^4}\right)$ channels restore $S \ge S_0 - \varepsilon$ for every $p < \frac{1}{2}$.
2. **Thermal Newman–Moore (fixed $\eta < 1$, triangle defects at rate $q_\triangle > 0$): IMPOSSIBLE at polynomial channel cost.**
   - Uncoupled parallel thermal layers give zero gain (the setting lives in layer 1).
   - Even for $r$ **coupled** thermal layers sharing the same row-$0$ settings (independent triangle defects per layer), each layer's parity check has bias $\mu(g) \le \eta^{N_{\min}(g)}$. Boosting bias $\mu \ll 1$ to $O(1)$ by majority voting requires
     $$r \;=\; \Theta\!\left(\mu(g)^{-2}\right) \;=\; \Theta\!\left(\eta^{-2 N_{\min}(g)}\right) \;\sim\; \exp\!\big(c'\, g^{\log_2 3}\big) \quad \text{copies.}$$
     At any fixed $r$, majority voting only shifts the cutoff scale $g_*$ by a factor $O((\ln r)^{1/\log_2 3})$ and cannot make $S$ distance-independent.

### Theorem F1.4 — Stretching / Inflation and Its Entropy Cost
Stretching a noise-free $k \times k$ pre-inflation patch (entropy $H_0 \le k^2$ bits; $H_0 \le 2k - 1$ if Newman–Moore) by linear factor $\Lambda \gg 1$ onto macroscopic $\Lambda \times \Lambda$ blocks before post-inflation noise sets in **beats post-inflation noise** (block majority voting suppresses site-flip error as $\exp(-2\Lambda^2(\frac{1}{2}-p)^2)$). However, across $M$ independent Bell trials with uniform settings, the common-past / van Dam–Gill–Grünwald data-processing inequality forces
$$H_0 \;\ge\; M \cdot I_{\min}(S), \qquad I_{\min}(S) = 2 - h\!\left(\frac{4+S}{8}\right) - \frac{4+S}{8}\log_2 3,$$
where $I_{\min}(S)$ is the least mutual information $I(XY; \Lambda)$ between the settings and a shared hidden variable $\Lambda$ that reproduces CHSH value $S$. The lower bound is data processing: applying the local response functions to $P(xy\lambda)$ and to $P(xy)P(\lambda)$ shows that $I(XY;\Lambda)$ is at least the Kullback–Leibler divergence from the best measurement-independent local model, which at $S = 2\sqrt2$ is the statistical strength of the CHSH test, $0.0462738469$ bits (van Dam, Gill and Grünwald, IEEE Trans. Inf. Theory 51 (2005), arXiv:quant-ph/0307125). The same value is attained by Hall's measurement-dependent model on the four CHSH settings (M. J. W. Hall, PRA 84, 022102 (2011), Eq. (37), "about 1/22 of a bit"), so it is the minimum there. Hall and Branciard (arXiv:2007.11903, Eq. 29) prove that the closed form is the minimum for every $S$. If the two settings are independent given $\Lambda$, the minimum is larger, $I_C(S) = 2 - 2h(\sqrt{(4-S)/8})$ for $S \le 3.62$, which is 0.080 bits at $2\sqrt2$ (their Eq. 41). A convex minimization (Blahut–Arimoto with a Frank–Wolfe lower bound, `verification/emulators/budget.py`) reproduces the closed form at nine values of $S$. In a reversible world the same bound holds with $H_0$ replaced by the entropy deficit of the start (`NOTE_emulators.md`; Lean: `CorrelationBudget.lean`). For comparison, Hall's model reproduces all singlet correlations with about $1/15$ bit (same paper), and Barrett and Gisin (PRL 106, 100406 (2011)) show that at most 1 bit always suffices. This gives $H_0 \ge 0.04627\, M$ bits at $S = 2\sqrt{2}$ ($0.0696\, M$ at $S = 3$, $0.4150\, M$ at $S = 4$), and $H_0 \ge 2M$ bits if settings are drawn solely from the stretched patch without post-inflation noise.

### F1 numerical predictions
1. **Rule of F1.1, thermal Newman–Moore ($S = \frac{3}{2}\mu_k(1+\mu_k)$):**
   - $\eta = 0.90$: $S(d=6) = \mathbf{1.8907}$, $S(12) = \mathbf{0.8063}$, $S(24) = \mathbf{0.0923}$, $S(48) = \mathbf{0.0003}$.
   - $\eta = 0.99$: $S(6) = \mathbf{2.8677}$, $S(12) = \mathbf{2.6220}$, $S(24) = \mathbf{2.0153}$, $S(48) = \mathbf{0.9590}$, $S(96) = \mathbf{0.1418}$.
   - $\eta = 0.999$: $S(24) = \mathbf{2.8811}$, $S(48) = \mathbf{2.6588}$, $S(96) = \mathbf{2.0987}$, $S(192) = \mathbf{1.0721}$.
   - Log-log slope of $-\ln(S/3)$ vs. $d$ approaches $a = \log_2 3 = \mathbf{1.585}$.
2. **Rule of F1.1, site-flip noise ($d$-independent), majority over $r = 1, 3, 5$ replicated copies:**
   - $p = 0.02$: $S = \mathbf{2.6011}, \mathbf{2.9752}, \mathbf{2.9984}$.
   - $p = 0.05$: $S = \mathbf{2.0777}, \mathbf{2.8506}, \mathbf{2.9758}$.
   - $p = 0.10$: $S = \mathbf{1.3824}, \mathbf{2.4530}, \mathbf{2.8242}$.
   - $p = 0.15$: $S = \mathbf{0.8746}, \mathbf{1.9104}, \mathbf{2.4783}$.
   *(If settings $X, Y$ stay on 1 un-replicated layer while only the 4 read channels are majority-decoded, label flips scale $c_1, c_2$ by $q$ and $c_3$ by $q^2$, so $S$ remains $d$-independent and saturates at $\frac{1}{2} + \frac{3}{2}q + q^2 = 3 - 5p + 4p^2$, e.g. $2.34$ at $p = 0.10$.)*
3. **Thermal $\eta = 0.99$ with $r = 1, 3, 5$ coupled copies (majority per triangle check):**
   - $d = 24$: $S = \mathbf{2.0153}, \mathbf{2.6581}, \mathbf{2.8758}$;
   - $d = 48$: $S = \mathbf{0.9590}, \mathbf{1.5103}, \mathbf{1.8885}$ (all $< 2$);
   - $d = 96$: $S = \mathbf{0.1418}, \mathbf{0.2206}, \mathbf{0.2828}$ (all collapse).
4. **Telescoping family & $\mathbb{Z}_6$ cosine under thermal/site noise:**
   - Under site-flip $p$, telescoping length $L$ reads $O(L)$ cells and a length-$\ell$ marker, so $p_{\text{hit}}$ decays as $(1-2p)^{O(L)}$ (still independent of $d$ at fixed $L, m$); under thermal Newman–Moore, every vertical Pascal step of height $g = d$ accumulates $\Omega(g^{\log_2 3})$ triangles, collapsing faster than the rule of F1.1 at the same $d$.
- **What counts against F1:** Any fixed-$m$ rule on thermal Newman–Moore at $\eta = 0.99$ showing $S > 2.1$ at $d \ge 96$ ($g \ge 32$) with $\delta_{\text{NS}} = 0$, or a fitted decay exponent $a < 1.0$, or fixed-$r$ majority ($r = 3, 5$) preventing decay with $d$ in thermal Newman–Moore.

### Checks of F1
Simulations used $10^5$ trials per point ($5\times10^4$ for the telescoping constructions); the sampling floor is about 0.02.
- **Site flips (prediction 2).** For $r = 1, 3, 5$ and $d = 6, 24, 96$, every value agrees with the prediction to sampling error, and none depends on $d$.
- **Thermal start (prediction 1).** Measured (predicted):
  - $\eta = 0.99$, $d = 6, \dots, 96$: 2.867 (2.868), 2.621 (2.622), 2.011 (2.015), 0.954 (0.959), 0.157 (0.142).
  - $\eta = 0.999$, $d = 24, \dots, 192$: 2.883 (2.881), 2.657 (2.659), 2.091 (2.099), 1.046 (1.072).
  - $\eta = 0.9$, $d = 6, 12, 24$: 1.907 (1.891), 0.822 (0.806), 0.105 (0.092).
  - Fitted decay exponents: $a = 1.602, 1.572, 1.568$ at $\eta = 0.999, 0.99, 0.9$, against $\log_2 3 = 1.585$.
- **Coupled thermal layers (prediction 3, Theorem F1.3).** The per-check majority decoder of the proof reproduces the predictions: 2.009, 2.659, 2.873 at $d = 24$; 0.974, 1.522, 1.886 at $d = 48$; 0.147, 0.206, 0.286 at $d = 96$. A uniform local law cannot run that decoder directly. The decoder it can run, a majority per cell, does worse: 2.005, 2.349, 2.551 at $d = 24$. For other constructions it decays faster at large $d$ than a single layer does. This supports the conclusion of F1.3(2), that fixed $r$ cannot make $S$ distance-independent, and shows that the idealized decoder is optimistic.
- **Telescoping constructions under noise (prediction 4).**
  - The binary construction behaves as predicted: under site flips $S$ does not depend on $d$ (1.98 at $p = 0.01$ and 1.17 to 1.21 at $p = 0.03$, for $d = 4$ to 16).
  - The $\mathbb{Z}_6$ cosine construction does not. It reads its whole column, so the number of cells read grows with $d$, and the integer inverse mod 6 spreads each flip over many recovered values. Its first harmonic falls with $d$ even under site flips: 0.22, 0.17, 0.10 at $p = 0.03$ for $d = 3, 6, 12$.
- **The parenthesis in prediction 2.** The limit $3 - 5p + 4p^2$ is confirmed: 2.337 at $p = 0.10$.
- **$N_{\min}(g)$ (Conjecture F1.2a).** Integer programming (all solves optimal) gives $N_{\min} = 1, 2, 4, 5, 8, 10, 14, 28, 41$ at $g = 1, 2, 3, 4, 5, 6, 8, 12, 16$, which matches $(3^r + 1)/2$ at every dyadic $g \le 16$.

---

## F2. Settings from Complicated Processes

### Theorem F2.1 — Exact Channel Lower Bounds on Linear Starts
Let both settings be computed by a balanced Boolean function of $K$ cells outside the other wing's past: $X = h(x_1, \dots, x_K)$ and $Y = h(y_1, \dots, y_K)$ on an $\mathbb{F}_2$-linear initial slice, read by an $m$-channel local rule.
1. **Asymmetry caveat:** If only *one* setting $X = h(x_1,\dots,x_K)$ is complicated while $Y$ is a single cell, $A$ already holds $X$ in its own past and only decodes $Y$, so $m = 4$ suffices ($S = 3$) without $B$ ever evaluating $h$. Protection requires **both** wings' settings to be complicated.
2. **Linear $h$ (parity of $K$ cells):** For $K = 2^r$ **contiguous** cells on row $0$ of Newman–Moore, $\bigoplus_{j=0}^{2^r-1} w_j = (1+z)^{2^r-1} = s_0(2^r-1, 0)$ is a **single cell**, so $m = 4$ ($S = 3$) still suffices. For $K$ generic/separated cells, $m = O(K)$ channels recover the single parity linearly.
3. **Depth-2 quadratic bent $h$** ($h(z) = \bigoplus_{i=1}^{K/2} z_{2i-1} z_{2i}$, $K$ even): For any $r < K/2$ linear forms $W z$, the conditional bias satisfies $\mathbb{E}_{W z}|\mathbb{E}[(-1)^{h(z)} \mid W z]| \le 2^{-(K/2 - r)}$. Maintaining $S \ge 2 + \delta$ forces
   $$m \;\ge\; \frac{K}{2} - \log_2\!\left(\frac{4}{\delta}\right).$$
   *Sharper (Parseval).* The bound above holds but is loose by $2^{r/2}$. A bent function has a flat Walsh spectrum, $|\hat h(a)| = 2^{-K/2}$, and a response that reads $r$ linear forms sees only the $2^r$ characters in their span, so by Cauchy–Schwarz and Parseval
   $$\mathbb{E}_{Wz}\big|\mathbb{E}[(-1)^{h(z)} \mid Wz]\big| \;\le\; \sqrt{2^r \cdot 2^{-K}} \;=\; 2^{-(K-r)/2},$$
   attained by reading $r/2$ complete pairs. Hence $S - 2 \le 2 \cdot 2^{-(K-m)/2}$, and maintaining $S \ge 2 + \delta$ forces $m \ge K - 2\log_2(2/\delta)$: a bent setting needs about $K$ channels, like a random one (item 4), not $K/2$. (Checked by exhaustive enumeration, `verification/emulators/f2_bias_check.py`.)
4. **Chaotic / pseudorandom $h$** (e.g. $K$ steps of a chaotic reversible F2 rule, or a random balanced function of $K$ cells): generic $r$-dimensional linear projections leave bias $\approx \sqrt{2/\pi}\,2^{-(K-r)/2}$, forcing
   $$m \;\ge\; K - O\big(\log(1/\delta)\big)$$
   (the law must recover essentially all $K$ input cells).

### Theorem F2.2 — Exact Circuit-Evaluation Reduction (and the Initial-State Escape)
1. **Reduction (on any linear start):** Let $h$ be balanced and $\vec{y}$ uniform and independent of $\lambda$. Suppose $B$'s output depends on $Y = h(\vec{y})$ and shared data $\lambda$ (not on $\vec{y}$ separately beyond $h(\vec{y})$), while $A$ reads $X$ and $\vec{y}$ (via $m \ge K$ linear channels). Any local law $f$ achieving CHSH value $S > 2$ satisfies, for $f$ or its negation $-f$,
   $$\exists\,(\lambda, x_* \in \{0, 1\}):\qquad \Pr_{\vec{y} \in \{0,1\}^K}\Big[\pm f\big(u_A(x_*, \vec{y}, \lambda)\big) = (-1)^{h(\vec{y})}\Big] \;\ge\; \frac{1}{2} + \frac{S - 2}{4}.$$
   (Lean: `circuit_agreement`.)
   At $S = 2\sqrt{2}$, a single evaluation of $f$ must compute $h$ correctly on at least **$70.71\%$** of all $2^K$ inputs ($75\%$ at $S = 3$, $100\%$ at $S = 4$). Hence
   $$\operatorname{Size}(f) \;\ge\; \operatorname{Size}_{\text{avg}}\!\left(h,\; \tfrac{S-2}{4}\right), \qquad \operatorname{Depth}(f) \;\ge\; \operatorname{Depth}_{\text{avg}}\!\left(h,\; \tfrac{S-2}{4}\right).$$
2. **Construction that avoids evaluating $h$ in the law (conservation of complexity):** Replacing the linear initial slice by a **nonlinear** initial slice that pre-computes $s_0^{\text{aux}} = h(\vec{y}) \oplus \sigma$ inside $A$'s past keeps $f$ at $O(1)$ (4 channels, $S = 3$), moving the entire description of $h$ into the initial condition — which then inherits the fragility of starts built backwards through chaotic dynamics: there, a single flipped bit destroys the correlation.
3. **Noisy access (corollary of 1).** Let $Y$ be the XOR of $K$ source bits, and let $A$ see source $i$ only through a private binary channel that flips it with probability $\frac{1-\beta_i}{2}$, independently of everything else. Then
   $$S \;\le\; 2 + 2\prod_{i=1}^K \beta_i ,$$
   by the piling-up lemma (M. Matsui, *Linear cryptanalysis method for DES cipher*, EUROCRYPT '93, LNCS 765, 386 (1994)) applied to the reduction (Lean: `noisy_access_chsh_le`; with equal biases, $S \le 2 + 2\beta^K$). When both outcomes read the other side's sources through such channels, with total biases $\varepsilon_A, \varepsilon_B$, the CHSH value is at most $2 + 2\max(\varepsilon_A, \varepsilon_B)$ (Lean: `two_sided_noisy_access_le`, for $K$ sources per side with $\varepsilon = \prod_i \beta_i$; the proof puts each side's averaged outcome in the diamond $|u| + |v| \le 1$, `diamond_chsh_le`), and this is exact for one source per side (`verification/emulators/two_sided_leakage.py`). With general private channels of the same average bias, erasure channels do better: the maximum is $\max(2 + 2\varepsilon_A,\, 2 + 2\varepsilon_B,\, 2 + 2\varepsilon_A + 2\varepsilon_B - 4\varepsilon_A\varepsilon_B)$ (numerical, same script). Only sources generated outside the other wing's past count; a bit recorded before the trial can be read exactly. Storz et al. (Nature 617, 265 (2023)) XOR eight laser-phase sources per side and find $S = 2.0747 \pm 0.0033$, so in this class the law must predict each source with bias $\beta \ge 0.66$ ($0.65$ at $3\sigma$; $0.61$ with general channels). At that $S$, $K = 128$ would force $\beta \ge 0.975$.

### F2 numerical predictions (not yet tested)
- **Contiguous parity on row 0 ($K = 1, 2, 4, 8, 16$):** $S = 3.000$ at $m = 4$ for **every** $K = 2^r$ (since $(1+z)^{K-1}$ is one cell). Separated parity (spacing $\ge 2$) needs $m$ growing linearly with $K$ unless $A$'s light cone matches the polynomial sum.
- **Depth-2 AND/XOR bent $h$ on both wings ($K = 2, 4, 6, 8$):** With fixed $m = 4$ channels, max no-signalling $S$ drops to $S \le 2 + 2\cdot 2^{-(K/2 - r_{\text{eff}})}$: at $K = 4$ (if $r_{\text{eff}} \le 1$) $S \le 3$; at $K = 8$ ($r_{\text{eff}} \le 2$) $S \le 2.5$; at $K = 16$ ($r_{\text{eff}} \le 2$) $S \le 2.03$. Reaching $S \ge 2.8$ requires $m \ge K/2$ channels and a nonlinear rule evaluating $h$.
- **Chaotic F2 reversible rule ($K = 4, 8, 16$ steps on both wings):** With $m = 4$ channels on a linear start, held-out no-signalling $S$ collapses to $\le 2.05$ by $K = 8$ and $\le 2.00$ (within sampling error) by $K = 16$; maintaining $S > 2.5$ requires $m = \Omega(K)$ channels and a rule reproducing F2.
- **What counts against F2:** Any uniform $m = 4$ rule on a linear Newman–Moore start achieving confirmed $\delta_{\text{NS}} = 0$ and $S > 2.2$ when *both* $X$ and $Y$ are depth-$D \ge 4$ chaotic F2 outputs of $K \ge 8$ cells (or depth-2 bent functions of $K \ge 12$ cells).

---

## F3. Large Coherent Systems ($n$ Parties, Depth-$D$ Circuits, Linear XEB)

### Theorem F3.1 — Upper Bounds: Four-Tier Cost Hierarchy on $\mathbb{F}_2^b$ Newman–Moore
For $n$ spacelike-separated wings with $b$-bit angle settings on $b$ independent $\mathbb{F}_2$ bit-planes of Newman–Moore (the construction used for $n$-party GHZ correlations):
1. **Setting delivery is always polynomial ($O(n)$):** Every state family (GHZ, Clifford, free-fermion, universal) delivers all $n - 1$ distant settings and outcomes to wing $n$ using $(n-1)(g+1)$ angle cells + $(n-1)$ outcome bits ($O(n)$ channels/cells at fixed $g$, fixed $b$ bits/cell, zero carry blowup).
2. **Local readout law $P_\psi(b_k \mid a_1\dots a_k;\; b_1\dots b_{k-1})$ separates cleanly into four tiers:**
   - **GHZ:** $O(1)$ description, $O(n)$ work, 1 harmonic.
   - **Arbitrary-depth Clifford / stabilizer states (Pauli settings):** $O(n^2)$-bit symplectic tableau description, $O(n^3)$ local work, independent of depth $D$.
   - **Free-fermion T6 states ($\theta = \theta_P = 2\arccos(3/5)$, half filling — exact $\langle 2^m, 2^m, 2^m\rangle$ triangle, closed Majorana slice algebra):** $O(n^2)$ covariance description, $O(n^3)$ Pfaffian/determinant local work, independent of depth $D$.
   - **Universal circuits (depth $D$, 1D or 2D brickwork):** Tensor-network contraction gives description $O(n D \log n)$ (circuit spec) and local work $O(n \cdot 2^{\min(2D, n)})$ in 1D ($O(n \cdot 2^{O(D\sqrt{n})})$ in 2D). Cost **leaves polynomial growth** at **$D = \omega(\log n)$ in 1D** and **$D = \omega(1)$ in 2D**, reaching $\Theta(2^n)$ at $D \sim n/2$ (1D) or $D \sim \sqrt{n}$ (2D).

### Theorem F3.2 — Lower bounds and a linear cross-entropy ($F_{\text{XEB}}$) ceiling
Let $P_{\text{ideal}}(x) = |\langle x|\psi\rangle|^2$ on $x \in \{0, 1\}^n$ and $F_{\text{XEB}}(Q) := 2^n \mathbb{E}_{x\sim Q}[P_{\text{ideal}}(x)] - 1$.
1. **Counting bound (Haar-random $n$-qubit states; proof sketch):** Reproducing $P_{\text{ideal}}$ to total-variation error $\varepsilon < 1/4$ requires $\Omega(2^n)$ description bits in the readout law.
2. **Exact $k$-body Walsh–Fourier ceiling (2-design theorem):** For any Haar-random (or 2-design deep random circuit) state $|\psi\rangle$, any cheap substrate whose output distribution $Q_{\le k}$ matches all Walsh–Fourier correlations up to $k$-qubit order (and sets higher orders $> k$ to $0$) achieves expected linear cross-entropy **exactly**:
   $$\mathbb{E}_{\psi \sim \text{Haar}}\!\big[F_{\text{XEB}}(Q_{\le k})\big] \;=\; \frac{\sum_{j=1}^{k} \binom{n}{j}}{2^n + 1}.$$
3. **Bounded-bond-dimension (MPS) ceiling (stated without proof):** Across a middle cut of $n/2$ qubits after depth $D$ in 1D (entanglement $\approx \min(2D, n/2)$ bits), a bond-dimension-$\chi$ substrate satisfies $F_{\text{XEB}}(\chi) \le \min(1, O(\chi / 2^{\min(D, n/2)}))$, decaying exponentially once $D > \log_2 \chi$.
4. **Conjecture F3.2a (deep universal circuits):** No local deterministic readout law with $\operatorname{poly}(n)$ local work per trial achieves $F_{\text{XEB}} \ge 1/\operatorname{poly}(n)$ on generic depth-$D \ge c n$ 1D (or $D \ge c\sqrt{n}$ 2D) universal random circuits.

### F3 numerical predictions
- **Readout-law scaling ($n = 3 \dots 8$):**
  - **GHZ:** $O(1)$ description, $O(n)$ cells read, defect tolerance $\propto 1/(n g^{1.6})$.
  - **Clifford (depth 2–6):** $O(n^2)$ tableau bits ($18$ to $128$ bits), flat in depth $D$.
  - **Free-fermion T6 ($\theta_P$):** $O(n^2)$ matrix entries, flat in depth $D$.
  - **Universal random circuits (depth $D = 2, 4, 6$):** Required Fourier/table terms grow as $\sim 2^{\min(2D, n)}$ (at $n = 8, D = 6$, dense across all $2^8 = 256$ bitstrings; description and work grow exponentially with $n$ once $D \ge n/2$).
- **Linear cross-entropy $F_{\text{XEB}}$ of a cheap $k$-body substrate on deep random circuits ($D \ge n$):**
  - $n = 4$: $k = 1 \to \mathbf{0.235}$, $k = 2 \to \mathbf{0.588}$, $k = 3 \to \mathbf{0.824}$;
  - $n = 6$: $k = 1 \to \mathbf{0.092}$, $k = 2 \to \mathbf{0.323}$, $k = 3 \to \mathbf{0.631}$;
  - $n = 8$: $k = 1 \to \mathbf{0.031}$, $k = 2 \to \mathbf{0.140}$, $k = 3 \to \mathbf{0.358}$;
  - $n = 12$: $k = 2 \to \mathbf{0.019}$, $k = 3 \to \mathbf{0.073}$;
  - $n = 20$: $k = 2 \to \mathbf{2.0\times 10^{-4}}$, $k = 3 \to \mathbf{1.3\times 10^{-3}}$.
- **What counts against F3:** Any constructive local deterministic readout law achieving $F_{\text{XEB}} \ge 0.5$ on generic depth-$6$ universal random circuits for $n = 6, 8$ whose table/description size and local compute stay polynomial in $n$ (comparable to Clifford/free-fermion growth).

### Checks of F3
- The formula $\mathbb{E}[F_{\text{XEB}}(Q_{\le k})] = \sum_{j \le k}\binom{n}{j}/(2^n + 1)$ reproduces every value listed above. Sampled Haar states with $n = 6$–$12$ and $k = 1$–$3$ match it within sampling error.
- The readout-law scaling predictions have not been tested.

---

## F4. Selecting the Cosine

### Theorem F4.1 — Which Natural Principles Select a Pure First Harmonic?
Over even, antiperiodic ($E(\Delta + \pi) = -E(\Delta)$), rotation-invariant correlators $E(\Delta) = \sum_{k \ge 1\text{ odd}} a_k \cos(k\Delta)$ with $|E(\Delta)| \le 1$:

| Candidate principle | Selects exact $\cos(\Delta)$? | Exact mathematical result |
|---|---|---|
| **Maximal hidden-variable entropy** (minimal $I(XY;\Lambda)$ at fixed $S = 2\sqrt{2}$) | **No** | Minimizers sit at polytope extreme points: a discrete minimum-information mixture on the 4 settings ($0.0463$ bits) or piecewise-linear $(1-p)E_{\text{tri}} + p E_{\text{sq}}$ ($p = \sqrt{2}-1$) on the circle, never $\cos$. |
| **Minimal description length** | **No** | Square wave ($\lvert\Delta\rvert < \pi/2$, $S = 4$), triangle wave ($S = 2$), and 4-bit binary `0000111111010010` ($S = 3$) all have shorter descriptions than $\cos$ + threshold. |
| **Smoothness: $\min \int (E')^2$ at fixed $E(0)=1$** | **No** | Unique minimizer has $a_k \propto 1/k^2$: the **triangle wave** $1 - \frac{2}{\pi}\lvert\Delta\rvert$ ($S = 2$, Bell-local). |
| **Smoothness: $\min \int (E')^2 / \int E^2$** (Laplacian Rayleigh quotient) | **Yes** | Uniquely selects $\cos(\Delta)$, but requires an $L^2$-norm constraint not intrinsic to binary outputs. |
| **Gaussian angular diffusion** of a square wave ($a_k \mapsto a_k e^{-k^2\sigma^2/2}$) | **No** | Damps higher harmonics to $\eta_1 = 99.6\%$ at $\sigma = 0.65$, yet **still overshoots $2\sqrt{2}$** ($S = 3.091$); by the time $S \le 2\sqrt{2}$ ($\sigma \ge 0.744$), visibility has already dropped ($E(0) \le 0.930 < 1$). |
| **$SO(2)$-equivariant linear response** ($E(a,b) = \langle R(a)u_0, R(b)v_0\rangle$ in the 2D vector irrep) | **Yes** | By Schur's lemma, uniquely forces $E(a,b) = \lambda\cos(a - b + \theta_0)$ with $\lvert\lambda\rvert \le 1 \implies S \le 2\sqrt{2}$. Compatible with F1–F2, but requires an auxiliary threshold variable $\tau$ in binary cells (taking $\operatorname{sgn}$ breaks linearity) and does not cure F3's exponential $n$-party cost. |

### F4 numerical predictions
- **Gaussian-diffused square wave $E_\sigma(\Delta) = \sum_{k\text{ odd}} \frac{4}{\pi k}(-1)^{(k-1)/2} e^{-k^2\sigma^2/2}\cos(k\Delta)$:**
  - $\sigma = 0.50$: $\eta_1 = \mathbf{0.9851}$, $S = \mathbf{3.5351}$ (already $>98.5\%$ pure cosine, yet $S$ far above $2\sqrt{2}$);
  - $\sigma = 0.65$: $\eta_1 = \mathbf{0.9962}$, $E(0) = 0.9687$, $S = \mathbf{3.0911}$ (still $> 2\sqrt{2}$);
  - $\sigma = 0.78$: $\eta_1 = \mathbf{0.9991}$, $E(0) = 0.9119$, $S = \mathbf{2.7340}$.
- **What counts against F4:** Any local binary rule (without a linear-projection threshold $\tau$ or $L^2$ Laplacian constraint) whose natural dynamics or minimal-entropy optimization spontaneously converges to $E(\Delta) = \cos(\Delta)$ with $E(0) \ge 0.99$ and $S \in [2.80, 2.83]$ without passing through $S > 2.9$.

### Checks of F4
For the Gaussian-diffused square wave, $\eta_1 = 0.9851, 0.9962, 0.9991$ and $S = 3.535, 3.091, 2.734$ at $\sigma = 0.50, 0.65, 0.78$, as stated. $S$ crosses $2\sqrt{2}$ at $\sigma = 0.744$, where $E(0) = 0.930$.

---

# Part II — Proofs

## Proofs for F1 (Hot Start)

### Proof of Theorem F1.1
Shift the rule's coordinates (`A=(0,0), B=(0,-2), X=(0,2), Y=(2,-2)`, `off=[(0,0),(0,-2),(-2,0),(0,2)]`) at scale $s = 2^k$ by $(+2s, +4s)$ into the first quadrant:
$$A = (2s, 4s), \quad B = (2s, 2s), \quad X = (2s, 6s), \quad Y = (4s, 2s).$$
The seven distinct lattice sites involved are $c_1 = (2s, 0)$, $c_2 = (0, 2s)$, $c_3 = (2s, 2s)$, $c_4 = (0, 4s)$, $c_5 = (2s, 4s)$, $X = (2s, 6s)$, and $Y = (4s, 2s)$, with $u_A = (c_5, c_3, c_4, X)$ and $u_B = (c_3, c_1, c_2, c_5)$.

Over $\mathbb{F}_2[z]$, $s_0(y, x) = z^x(1+z)^y$. Since $2s = 2^{k+1}$, $(1+z)^{2s} = 1 + z^{2s}$, giving two exact $\mathbb{F}_2$-linear relations (and checking RREF confirms rank $5$ on the 7 vectors, so no other relations exist):
1. $c_3 \oplus c_2 \oplus c_4 = (1+z^{2s})z^{2s} \oplus z^{2s} \oplus z^{4s} = 0$, enclosing the side-$2s$ Sierpinski triangle $\mathcal{T}_1$ in rows $y \in [0, 2s-1]$ ($|\mathcal{T}_1| = 3^{k+1}$ elementary triangles).
2. $Y \oplus c_3 \oplus c_5 = (1+z^{2s})^2 z^{2s} \oplus (1+z^{2s})z^{2s} \oplus (1+z^{2s})z^{4s} = 0$, enclosing the side-$2s$ Sierpinski triangle $\mathcal{T}_2$ in rows $y \in [2s, 4s-1]$ ($|\mathcal{T}_2| = 3^{k+1}$ elementary triangles).

Let $d_1 := c_3 \oplus c_2 \oplus c_4$ and $d_2 := Y \oplus c_3 \oplus c_5$ be the two defect parities. Exact enumeration of `f = 0000111111010010` over the 5 independent bits $(c_1, c_2, c_4, c_5, X)$ for each $(d_1, d_2) \in \{0, 1\}^2$ gives the CHSH value matrix:
$$S(d_1 = 0, d_2 = 0) = +3, \quad S(d_1 = 1, d_2 = 0) = -3, \quad S(d_1 = 0, d_2 = 1) = 0, \quad S(d_1 = 1, d_2 = 1) = 0.$$
Equivalently, $S(d_1, d_2) = \frac{3}{2}(-1)^{d_1}\big(1 + (-1)^{d_2}\big) = \frac{3}{2}\big((-1)^{d_1} + (-1)^{d_1 \oplus d_2}\big)$.

1. **Thermal Newman–Moore:** Because $\mathcal{T}_1$ and $\mathcal{T}_2$ lie in **disjoint** row bands $[0, 2s-1]$ and $[2s, 4s-1]$, their triangle-defect sums $d_1$ and $d_2$ are independent with $\mathbb{E}[(-1)^{d_1}] = \mathbb{E}[(-1)^{d_2}] = \eta^{3^{k+1}} =: \mu_k$. Hence
   $$S_{\text{thermal}}^{\text{4-ch}} \;=\; \frac{3}{2}\big(\mu_k + \mu_k^2\big) \;=\; \frac{3}{2}\,\mu_k(1 + \mu_k).$$
   Since $d = 6s = 3\cdot 2^{k+1}$, $3^{k+1} = (d/3)^{\log_2 3}$, giving exact decay exponent $a = \log_2 3$.
2. **Site-flip noise:** Let $f_1, \dots, f_5, f_X, f_Y \sim \text{Bernoulli}(p)$ be independent flips on the 7 cells (applied to the initial slice, so $c_3$ and $c_5$ share the same flip at $A$ and $B$, and $X$ shares $f_X$ between setting and $u_A$). Then $d_1 = f_2 \oplus f_3 \oplus f_4$ (weight 3) and $d_2 = f_3 \oplus f_5 \oplus f_Y$ (weight 3), so $d_1 \oplus d_2 = f_2 \oplus f_4 \oplus f_5 \oplus f_Y$ (weight 4, because $f_3$ cancels). Thus $\mathbb{E}[(-1)^{d_1}] = q^3$ and $\mathbb{E}[(-1)^{d_1 \oplus d_2}] = q^4$ ($q = 1 - 2p$), yielding
   $$S_{\text{site}}^{\text{4-ch}} \;=\; \frac{3}{2}\big(q^3 + q^4\big) \;=\; \frac{3}{2}\, q^3(1 + q),$$
   strictly independent of $k$ and $d$. $\blacksquare$

### Proof of Theorem F1.2
1. **Exact duality & pairwise independence:** In the thermal Newman–Moore model, $P_\eta(s) = Z^{-1} \prod_\triangle \frac{1 + \eta \chi_\triangle(s)}{2}$ where $\chi_\triangle(s) = (-1)^{s_{y+1,x}\oplus s_{y,x}\oplus s_{y,x+1}}$. Expanding the product and averaging over uniform $s$, a subset $\mathcal{F}$ of triangles contributes $\eta^{|\mathcal{F}|}$ to $\mathbb{E}[(-1)^{\bigoplus_{p \in U} s(p)}]$ iff its $\mathbb{F}_2$-boundary $\partial\mathcal{F} = U$. Representing $\mathcal{F}$ as a finite Laurent polynomial $F(x, y) \in \mathbb{F}_2[x^{\pm 1}, y^{\pm 1}]$, $\partial \mathcal{F}$ is the support of $(1 + x + y) F(x, y)$. Because $\mathbb{F}_2[x^{\pm 1}, y^{\pm 1}]$ is an integral domain, multiplication by $(1+x+y)$ is injective, so $\mathcal{F}(U)$ is unique if it exists. Moreover, for any nonzero $F$, the Newton polygon of $(1+x+y)F$ is the Minkowski sum of $\operatorname{Newt}(F)$ with the unit triangle $\operatorname{conv}\{(0,0),(1,0),(0,1)\}$, which has at least 3 extreme vertices (each with coefficient $1$); hence $|\partial \mathcal{F}| \ge 3$ for every nonempty finite $\mathcal{F}$. Therefore $\mathbb{E}[(-1)^{s(X)\oplus s(Y)}] = 0$ for every $X \neq Y$, proving $P(X, Y) = \frac{1}{4}$ identically.
2. **Universal $m$-channel decoding bound:** Expanding $P(y, u) = 2^{-(m+1)}\sum_{\alpha \in \mathbb{F}_2^m} (\hat{P}(0,\alpha) + (-1)^y \hat{P}(1,\alpha))(-1)^{\alpha\cdot u}$ with $\hat{P}(1,\alpha) = \mathbb{E}[(-1)^{s(Y)\oplus \alpha\cdot u_A}]$, every nonzero $\hat{P}(1,\alpha)$ corresponds to a finite $\mathcal{F}$ with $\partial\mathcal{F} \subseteq \{Y\} \cup u_A \subset \{Y\} \cup (\mathbb{Z}^2 \setminus B_1^{\circ}(Y, g_A))$, so $|\mathcal{F}| \ge N_{\min}(g_A)$ and $|\hat{P}(1,\alpha)| \le \eta^{N_{\min}(g_A)}$. By Cauchy–Schwarz and Parseval on $\mathbb{F}_2^m$:
   $$\operatorname{TV}\big(P(Y, u_A), \tfrac{1}{2}P(u_A)\big) \;=\; \frac{1}{2}\sum_{u \in \mathbb{F}_2^m}\left|\frac{1}{2^m}\sum_{\alpha} \hat{P}(1,\alpha)(-1)^{\alpha\cdot u}\right| \;\le\; \frac{1}{2}\sqrt{\sum_{\alpha \in \mathbb{F}_2^m} \hat{P}(1,\alpha)^2} \;\le\; \frac{1}{2}\, 2^{m/2}\, \eta^{N_{\min}(g_A)}.$$
3. **Unconditional lower bound $N_{\min}(g) \ge \lceil g/2 \rceil$ and cone formulas:** Every elementary triangle $\{(ty, tx), (ty+1, tx), (ty, tx+1)\}$ has $L_1$-diameter $2$ (between $(ty+1,tx)$ and $(ty,tx+1)$). In the hypergraph of triangles in $\mathcal{F}$, every site in $B_1^{\circ}(0, g) \setminus \{(0,0)\}$ has even degree while $(0,0)$ has odd degree, so the connected component of $\mathcal{F}$ containing $(0,0)$ must reach a boundary vertex at $L_1 \ge g$, requiring at least $\lceil g/2 \rceil$ triangles. Expanding $(1+x+y)^{-1} = \sum_{k \ge 1} y^{-k}(1+x)^{k-1}$ in the up-right cone and truncating to $k + j \le g$ gives an explicit filling at $g = 2^r$ with $\sum_{k=1}^{2^r} \#\{0 \le j \le 2^r-k : \binom{k-1}{j}\equiv 1\} = \frac{3^r + 1}{2}$ triangles, matching exact MILP optima for $g = 1, 2, 4, 8, 12, 16$. $\blacksquare$

### Proof of Theorem F1.3
1. **Site-flip error correction:** By Hoeffding's inequality, majority over $r$ independent $\text{Bernoulli}(p)$ copies ($p < \frac{1}{2}$) has error $p_{\text{eff}}(r) \le \exp(-2r(\frac{1}{2}-p)^2)$. Substituting $q_r = 1 - 2p_{\text{eff}}(r)$ into Theorem F1.1 gives $S(r, p) = \frac{3}{2}q_r^3(1+q_r) \to 3$ exponentially in $r$, independent of $d$. Inside one single 2D Newman–Moore layer, for any $Y$ outside $B_1(A, t)$ at gap $g$, choose $r$ distinct scales $k_j = 2^{n_j}$ such that the corner pairs $\{(Y + (k_j, 0),\, Y + (0, k_j))\}$ lie inside $B_1(A, t)$ and are pairwise disjoint ($t$ scaled to accommodate the largest $k_r$). Each pair's XOR equals $Y$ with independent flip error $p_2 = 2p(1-p) = \frac{1}{2}(1 - (1-2p)^2) < \frac{1}{2}$, so majority voting achieves error $\le \exp(-2r(\frac{1}{2}-p_2)^2) = \exp(-\frac{1}{2}r(1-2p)^4) \le \varepsilon$ using $m = O(\log(1/\varepsilon)/(1-2p)^4)$ channels.
2. **Thermal Newman–Moore impossibility:** In uncoupled parallel layers, layers $2\dots r$ are independent of layer 1's setting $Y$, giving zero mutual information. In $r$ coupled layers sharing row $0$ with independent triangle defects at fixed $\eta < 1$, each layer's parity check for $Y$ has bias $\mu \le \eta^{N_{\min}(g)}$. The optimal (majority) decoder of $r$ independent $\text{Bernoulli}(\frac{1-\mu}{2})$ bits achieves bias $\mu_r \le \sqrt{2/\pi}\cdot \sqrt{r}\,\mu$ (for $\sqrt{r}\mu \ll 1$, by Stirling's approximation on the central binomial $\binom{r-1}{(r-1)/2} 2^{-(r-1)} \sim \sqrt{2/(\pi r)}$), so achieving $\mu_r = \Omega(1)$ requires $r = \Omega(\mu^{-2}) = \Omega(\eta^{-2 N_{\min}(g)})$. $\blacksquare$

### Proof of Theorem F1.4
Let $Z$ be the pre-inflation patch ($H(Z) \le H_0$). For $M$ independent Bell trials with settings $(X_1, Y_1, \dots, X_M, Y_M)$ and post-inflation noise $N_A, N_B$ that is product across the two wings' non-shared pasts, conditioning on $Z$ makes the wings' private post-inflation noises independent across wings. By the data-processing (van Dam–Gill–Grünwald) bound summed across $M$ trials, $M \cdot I_{\min}(S) \le I((X_1,Y_1,\dots,X_M,Y_M); Z) \le H(Z) \le H_0$. If no post-inflation randomness enters the settings, $2M = H(X_1,Y_1,\dots,X_M,Y_M) \le H(Z) \le H_0$. $\blacksquare$

---

## Proofs for F2 (Settings from Complicated Processes)

### Proof of Theorem F2.1
1. **Contiguous parity ($K = 2^r$):** Over $\mathbb{F}_2[z]$, $s_0(2^r-1, 0) = (1+z)^{2^r - 1} = \sum_{j=0}^{2^r-1} z^j$ (since $\binom{2^r-1}{j} \equiv 1 \pmod 2$ for all $0 \le j < 2^r$ by Lucas's theorem). Thus the $K$-cell parity is already a single cell of the Newman–Moore start, so the four-channel rule of F1.1 gives $S = 3$.
2. **Depth-2 bent $h(z) = \bigoplus_{i=1}^{K/2} z_{2i-1} z_{2i}$:** The alternating bilinear form $B_h(u, v) = h(u+v) \oplus h(u) \oplus h(v)$ is nondegenerate symplectic of rank $K$ on $\mathbb{F}_2^K$. Conditioning on $r$ linear forms $W z = w$ restricts $z$ to an affine coset $z_0 + W^\perp$ of codimension $r$. On $W^\perp$ (dimension $K - r$), the radical $W^\perp \cap (W^\perp)^{\perp_B} = W^\perp \cap W$ has dimension at most $\dim W = r$, so the restricted symplectic form has rank $2t \ge (K - r) - r = K - 2r$. A quadratic Boolean function of symplectic rank $2t$ has bias $0$ (if a linear term lies on the radical) or $\pm 2^{-t}$ (by standard Walsh spectrum of quadratic forms over $\mathbb{F}_2$). Hence $|\mathbb{E}[(-1)^{h(z)} \mid W z = w]| \le 2^{-t} \le 2^{-(K/2 - r)}$ for every $w$. Since $m$ linear channels span at most $r \le m$ linear forms of the distant wing's $K$ cells, the maximum CHSH excess is bounded by $S - 2 \le 4\cdot 2^{-(K/2 - m)}$ (via the optimal bias-to-CHSH bound), forcing $m \ge \frac{K}{2} - \log_2(4/\delta)$.
3. **Chaotic / random balanced $h$:** For a uniformly random balanced $h: \mathbb{F}_2^K \to \{0, 1\}$, on each coset of size $2^{K-r}$ the conditional sum is a hypergeometric/binomial random walk with standard deviation $2^{-(K-r)/2}$, so the expected absolute bias is $\sqrt{2/\pi}\,2^{-(K-r)/2}$, forcing $m \ge K - O(\log(1/\delta))$. $\blacksquare$

### Proof of Theorem F2.2
Write $B$'s output as $B(Y, \lambda) \in \{\pm 1\}$ where $Y = h(\vec{y})$ is balanced ($\Pr[h(\vec{y})=0] = \Pr[h(\vec{y})=1] = \frac{1}{2}$), and write $A$'s output as $A_x(\vec{y}, \lambda) := f(u_A(x, \vec{y}, \lambda)) \in \{\pm 1\}$ for $x \in \{0, 1\}$. For each fixed $\lambda$, let $B_0 := B(0, \lambda), B_1 := B(1, \lambda) \in \{\pm 1\}$, and denote the indicator functions $h_+(\vec{y}) = \frac{1 + (-1)^{h(\vec{y})}}{2}$ and $h_-(\vec{y}) = \frac{1 - (-1)^{h(\vec{y})}}{2}$. Then the conditional CHSH value at fixed $\lambda$ is
$$S_\lambda \;=\; 2 B_0\,\mathbb{E}_{\vec{y}}\big[(A_0 + A_1)\, h_+\big] \;+\; 2 B_1\,\mathbb{E}_{\vec{y}}\big[(A_0 - A_1)\, h_-\big].$$
Substituting $h_\pm = \frac{1 \pm (-1)^h}{2}$ splits $S_\lambda$ into two terms:
$$S_\lambda \;=\; \underbrace{\mathbb{E}_{\vec{y}}\big[A_0(B_0 + B_1) + A_1(B_0 - B_1)\big]}_{\le\; 2 \text{ since } |B_0+B_1| + |B_0-B_1| = 2} \;+\; \mathbb{E}_{\vec{y}}\!\left[(-1)^{h(\vec{y})}\,\Big(A_0(B_0 - B_1) + A_1(B_0 + B_1)\Big)\right].$$
For any $B_0, B_1 \in \{\pm 1\}$, exactly one of $B_0 + B_1, B_0 - B_1$ equals $\pm 2$ and the other equals $0$. Thus $A_0(B_0 - B_1) + A_1(B_0 + B_1) = 2\sigma_\lambda A_{x_\lambda}(\vec{y}, \lambda)$ for a single choice $\sigma_\lambda \in \{\pm 1\}$ and $x_\lambda \in \{0, 1\}$. Taking the expectation over $\lambda$ and maximizing over $(\lambda, x_*)$ yields
$$S - 2 \;\le\; 2\,\max_{\lambda, x_*}\Big|\mathbb{E}_{\vec{y}}\big[f(u_A(x_*, \vec{y}, \lambda))\,(-1)^{h(\vec{y})}\big]\Big|.$$
Since $\Pr[g(\vec{y}) = (-1)^{h(\vec{y})}] = \frac{1}{2} + \frac{1}{2}\mathbb{E}[g(\vec{y})(-1)^{h(\vec{y})}]$, hard-wiring $(\lambda, x_*)$ (and optionally negating the output) turns one evaluation of $f$ into a circuit computing $h$ with success probability $\ge \frac{1}{2} + \frac{S-2}{4}$. $\blacksquare$

**Proof of F2.2(3).** The near outcome is the noise average $A_x(\vec y) = \sum_{\vec n} P(\vec n)\, g_x(\vec y \oplus \vec n)$, with $|g_x| \le 1$. Substituting $\vec u = \vec y \oplus \vec n$ and using $(-1)^{\oplus(\vec u \oplus \vec n)} = (-1)^{\oplus \vec u}(-1)^{\oplus \vec n}$,
$$\sum_{\vec y} A_x(\vec y)\,(-1)^{\oplus \vec y} = \Big(\sum_{\vec n} P(\vec n)(-1)^{\oplus \vec n}\Big)\sum_{\vec u} g_x(\vec u)(-1)^{\oplus \vec u} = \prod_i \beta_i \sum_{\vec u} g_x(\vec u)(-1)^{\oplus \vec u},$$
since the noise is a product of independent flips, each with mean sign $\beta_i$. The last sum is at most $2^K$ in absolute value, so the right-hand side of F2.2(1) is at most $\prod_i \beta_i$, and $S \le 2 + 2\prod_i \beta_i$. $\blacksquare$

---

## Proofs for F3 (Large Coherent Systems)

### Proof of Theorem F3.1
1. **Setting delivery:** As in the $n$-party GHZ construction: on $b$ independent $\mathbb{F}_2$ bit-planes of Newman–Moore, wing $k$ places its $b$-bit setting $a_k$ and $1$-bit outcome $b_k$ into $b+1$ decoupled planes; wing $n$ recovers every $(a_k, b_k)$ ($k < n$) across gap $g$ via the exact $\mathbb{F}_2$ diagonal decoder using $(g+1)$ cells per plane, totaling $(n-1)(g+1)$ angle cells and $(n-1)$ outcome bits ($O(n)$ at fixed $g$).
2. **Four readout tiers:**
   - *GHZ:* the explicit GHZ law ($O(1)$ description, $O(n)$ sum $\sum a_j$).
   - *Clifford (Pauli settings):* By Gottesman–Knill, tracking an $n$-qubit stabilizer state requires $2n^2 + n$ tableau bits and updating/computing each conditional marginal $P(b_k \mid a_1\dots a_k, b_1\dots b_{k-1})$ takes $O(n^2)$ Gaussian elimination steps per wing ($O(n^3)$ total), independent of depth $D$.
   - *Free-fermion T6 ($\theta = \theta_P$):* By `PROOF_triangle_theorem.md` Step 1, $D|\psi(t)\rangle$ is a Gaussian fermionic state characterized by its $2(n+1)\times 2(n+1)$ real skew-symmetric Majorana covariance matrix $M$ ($O(n^2)$ parameters). Every computational-basis or Gaussian-rotated marginal is a Pfaffian of a principal submatrix of $M$, computable in $O(n^3)$ time independent of depth $D$.
   - *Universal depth-$D$ circuits:* In 1D brickwork of depth $D$, the light cone / entanglement across any cut is at most $\min(2D, n)$ qubits, so exact MPS contraction computes every sequential conditional probability $P(b_k \mid b_1\dots b_{k-1})$ in $O(n\cdot 2^{\min(2D, n)})$ operations (treewidth $\le \min(2D, n)$ in 1D, $O(D\sqrt{n})$ in 2D). $\blacksquare$

### Proof of Theorem F3.2
1. **Counting bound:** An $\varepsilon$-packing of projective Hilbert space $\mathbb{CP}^{2^n-1}$ in trace distance contains $\exp(\Omega(2^n))$ states whose computational-basis distributions are pairwise separated in TV distance by $> 2\varepsilon$ (after random single-qubit measurement bases), requiring $\Omega(2^n)$ description bits.
2. **Exact $k$-body Walsh–Fourier $F_{\text{XEB}}$ formula:** Write $P_{\text{ideal}}(x) = 2^{-n}\sum_{S \subseteq [n]} c_S (-1)^{S\cdot x}$ with $c_\emptyset = 1$ and $c_S = \langle\psi|Z_S|\psi\rangle$ where $Z_S = \bigotimes_{i \in S} Z_i$. For any distribution $Q(x) = 2^{-n}\sum_S q_S (-1)^{S\cdot x}$ with $q_\emptyset = 1$, Parseval gives
   $$F_{\text{XEB}}(Q) \;=\; 2^n \sum_{x \in \{0,1\}^n} Q(x) P_{\text{ideal}}(x) - 1 \;=\; \sum_{S \neq \emptyset} q_S\, c_S.$$
   For the truncated $k$-body approximation $q_S = c_S$ ($1 \le |S| \le k$) and $q_S = 0$ ($|S| > k$), $F_{\text{XEB}}(Q_{\le k}) = \sum_{1 \le |S| \le k} c_S^2$. For $|\psi\rangle$ drawn from a unitary 2-design (or Haar measure on $\mathbb{C}^{2^n}$), Weingarten calculus gives for every traceless Pauli $Z_S$ ($S \neq \emptyset$, $\operatorname{Tr}(Z_S) = 0$, $\operatorname{Tr}(Z_S^2) = 2^n$):
   $$\mathbb{E}_{\psi \sim \text{Haar}}\!\big[\langle\psi|Z_S|\psi\rangle^2\big] \;=\; \frac{\operatorname{Tr}(Z_S)^2 + \operatorname{Tr}(Z_S^2)}{2^n(2^n + 1)} \;=\; \frac{1}{2^n + 1}.$$
   Summing over all $\sum_{j=1}^k \binom{n}{j}$ nonempty subsets $S$ of size $\le k$ yields $\mathbb{E}[F_{\text{XEB}}(Q_{\le k})] = \frac{\sum_{j=1}^k \binom{n}{j}}{2^n + 1}$. $\blacksquare$

---

## Proofs for F4 (Selecting the Cosine)

### Proof of Theorem F4.1
1. **Maximal hidden-variable entropy fails:** On the 4 CHSH settings, the van Dam–Gill–Grünwald minimum-information distribution ($I_{\min}(2\sqrt{2}) = 0.04627$ bits) is a discrete step strategy with no cosine structure off the 4 points. On the full circle, the convex mixture $E_{\text{mix}}(\Delta) = (1-p)E_{\text{tri}}(\Delta) + p E_{\text{sq}}(\Delta)$ with $p = \sqrt{2}-1$ uses $0$ correlation on the $(1-p)$ triangle-wave branch and attains $S = 2\sqrt{2}$ while remaining piecewise-linear with jump discontinuities at $\pm\pi/2$.
2. **Minimal description length fails:** The square wave $\operatorname{sgn}(\cos\Delta)$ requires a single comparison $|\Delta| < \pi/2$ ($S = 4$), strictly shorter than computing $\cos\Delta$ and comparing with a threshold $\tau$.
3. **Dirichlet smoothness at fixed $E(0) = 1$ selects the triangle wave, not $\cos$:** For $E(\Delta) = \sum_{k \ge 1\text{ odd}} a_k \cos(k\Delta)$ with $E(0) = \sum_{k\text{ odd}} a_k = 1$, Cauchy–Schwarz gives
   $$1 \;=\; \left(\sum_{k\text{ odd}} a_k\right)^2 \;\le\; \left(\sum_{k\text{ odd}} k^2 a_k^2\right)\left(\sum_{k\text{ odd}} \frac{1}{k^2}\right) \;=\; \mathcal{E}[E]\cdot \frac{\pi^2}{8},$$
   with unique equality at $a_k = \frac{8}{\pi^2 k^2}$ — the Fourier series of the **triangle wave** $E_{\text{tri}}(\Delta) = 1 - \frac{2}{\pi}|\Delta|$ ($S = 2$). Only fixing the $L^2$ norm $\sum_{k\text{ odd}} a_k^2 = 1$ gives $\sum k^2 a_k^2 \ge \sum a_k^2 = 1$ with unique equality at $a_1 = \pm 1$ ($\cos\Delta$).
4. **Gaussian angular diffusion fails to stop at $2\sqrt{2}$:** Convolving the square wave $\operatorname{sgn}(\cos\Delta) = \sum_{k\text{ odd}} \frac{4}{\pi k}(-1)^{(k-1)/2}\cos(k\Delta)$ with a Gaussian of variance $\sigma^2$ multiplies $a_k$ by $e^{-k^2\sigma^2/2}$. At $\sigma = 0.65$, $a_1 = \frac{4}{\pi}e^{-0.21125} = 1.0308$, $a_3 = -\frac{4}{3\pi}e^{-1.90125} = -0.0634$, giving harmonic purity $\eta_1 = 0.9962$ while $S = 4 E(\pi/4) = 3.0911 > 2\sqrt{2}$. As $\sigma$ grows, $S(\sigma)$ decreases smoothly past $2\sqrt{2}$ (crossing at $\sigma = 0.744$, where $E(0) = 0.930 < 1$) down to $0$.
5. **$SO(2)$-equivariant linear response selects the cosine:** Let $E(a, b) = B(R(a)u_0, R(b)v_0)$ where $R(\theta) \in SO(2)$ is the 2D rotation matrix and $B$ is a rotation-invariant bilinear form on $\mathbb{R}^2$ ($B(R(\phi)u, R(\phi)v) = B(u, v)$). By Schur's lemma on the irreducible real representation $\mathbb{R}^2$ of $SO(2)$, $B(u, v) = \alpha (u \cdot v) + \beta (u \wedge v)$, so $E(a, b) = \lambda \cos(a - b + \theta_0)$ with $|\lambda| \le \max_{a,b}|E(a,b)| \le 1$, hence $S \le 2\sqrt{2}|\lambda| \le 2\sqrt{2}$. $\blacksquare$
