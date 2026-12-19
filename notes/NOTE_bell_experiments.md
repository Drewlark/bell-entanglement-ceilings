# Bell experiments and the exclusion plot for superdeterministic laws

## Purpose

A superdeterministic law reproduces Bell correlations by correlating the measurement settings with the hidden state. Such laws come in classes, and each class has a dial: how well the law must predict the sources of the settings, how much it may bias the setting frequencies, or how much error it may accumulate per light-year. Each experiment rules out the dial settings that cannot reproduce what it observed. Collecting these limits gives an exclusion plot, in the style of the plots used for collapse models: which classes the published experiments already rule out, and which new experiment would cut into what is left.

This note supplies the data for that plot. It tabulates ten bipartite Bell tests and seven multipartite (GHZ-type) tests, each number read in the primary source, and derives limits for three classes:

- **noisy access** (the bias $\beta$ with which a law must predict each fresh source of a setting);
- **varying normaliser** (how much the normaliser $Z(x, y)$ may vary across setting pairs);
- **transport decay** (the error $\varepsilon$ per light-year allowed to a law whose correlation travels with the setting photon).

Every number carries one of four status labels:

- **verified from source**: read in the paper, its supplement or the journal page;
- **computed (script)**: derived by `verification/experiments/exclusion.py` from the verified data in `verification/experiments/bell_experiments.json`;
- **Lean**: a bound checked in `lean/BellCeilings/ComplicatedSettings.lean`;
- **assumption**: a modelling choice that defines a class.

## Terms

- **CHSH value $S$.** The combination $E_{11} + E_{12} + E_{21} - E_{22}$ of the four setting-pair correlations, up to sign conventions. Local laws with independent settings give $S \le 2$; quantum mechanics reaches $2\sqrt2$.
- **CH-Eberhard $J$.** The Clauser-Horne-Eberhard statistic used by the photonic loophole-free tests. A value $J > 0$ (or $J < 0$, depending on the sign convention) violates local realism. $J$ is not converted to $S$ here.
- **Fresh source.** A random event, inside a setting generator, that happens outside the past light cone of the other wing's measurement. A predetermined file, or a bit recorded before the trial, lies in both pasts: a local law can read it exactly, so it does not count.
- **$K$ (fresh sources per setting).** The number of independent fresh random events combined into one setting bit. In a laser phase-diffusion generator each laser pulse acquires an independent random phase from spontaneous emission, and the experimenters count the raw bits from pulses inside the window as the fresh randomness. $K$ follows that count. **$K_{\text{dev}}$** counts distinct physical devices instead; it is the stricter reading for a law whose prediction errors could be correlated across the pulses of one laser.
- **Bias $\beta$.** A law predicts a source with bias $\beta$ if it guesses the bit correctly with probability $(1 + \beta)/2$. The experimenters' "excess predictability" $\epsilon_{\text{RNG}}$ is on the same scale: no agent knowing all prior conditions guesses the bit with probability above $(1 + \epsilon_{\text{RNG}})/2$.

## 1. Bipartite experiments

All entries are **verified from source** unless marked otherwise. "Pair counts" are trials per setting pair $(a_1b_1, a_1b_2, a_2b_1, a_2b_2)$.

| Experiment | Platform | Reported statistic | Setting generation and combiner | $K$ / $K_{\text{dev}}$ | Setting statistics |
|---|---|---|---|---|---|
| Handsteiner 2017 | photons, free space | $S = 2.425$ (run 1, 136,332 coincidences), $2.502$ (run 2, 88,779); no error bar | colour of one photon from a Milky Way star; no combiner. Emission 604 ± 35 yr (run 1) and 577 ± 40 yr (run 2) before the trial | 1 / 1 | marginals $p(a_1) = 0.6193$, $p(b_1) = 0.2257$ (run 1); $0.7333$, $0.4854$ (run 2); $\chi^2$ independence $p = 0.287$, $0.282$ |
| Rauch 2018 | photons, free space | $S = 2.6457$ (pair 1, 17,633 coincidences), $2.6281$ (pair 2, 12,420); no error bar | colour of one quasar photon; no combiner. Lookback 7.78 Gyr (pair 1) and 3.22 Gyr (pair 2) on the nearer side | 1 / 1 | joint fractions $0.1486, 0.2774, 0.2018, 0.3721$ (pair 1); $\chi^2$ independence $p = 0.698$ (pair 1), $0.121$ (pair 2) |
| Li 2018 | photons, fibre, 183 m, detection and locality loopholes closed | $J = -1.405\times10^{-4}$ over 31,448,708 trials; no $S$ | arrival-time bin of one star photon; no combiner | 1 / 1 | pair counts within $7.4\times10^{-4}$ of 1/4 (computed (script) from Table VI); per-star bias 0.002–0.007 |
| Hensen 2015 | NV spins, event-ready, 1.3 km | $S = 2.42 \pm 0.20$, 245 trials | one laser phase-diffusion QRNG per side, running parity (XOR) of raw bits; the supplement counts $k = 32$ space-like separated raw bits in a 160 ns window | 32 / 1 | Bell-trial pair counts 53, 79, 62, 51; all 19,762,613 recorded settings within $9.1\times10^{-5}$ of 1/4 (computed (script)) |
| Hensen 2016 | NV spins, event-ready, 1.3 km | run 2: $S = 2.35 \pm 0.18$, 300 trials; runs 1 + 2: $S = 2.38 \pm 0.136$ | QRNG bit as in run 1, XOR 8 bits from Twitter messages. The Twitter bits predate the trial; the paper: "strictly speaking only the quantum-RNG is providing fresh random bits" | 32 / 1 | Bell-trial pair counts 69, 69, 78, 84; parity bias of the 8 Twitter bits 0.44% (A), 0.95% (B) |
| Giustina 2015 | photons, TES detectors | $J = 7.27\times10^{-6}$, $p \le 3.74\times10^{-31}$; no $S$ | one laser phase-diffusion RNG per side, parity of the 4 most recent raw bits ("only the most recent k raw bits will still be space-like separated … k = 4"); $\epsilon_{\text{RNG}} \le 2.4\times10^{-4}$ | 4 / 1 | pair counts over 3,502,784,150 trials within $5.3\times10^{-5}$ of 1/4 (computed (script)); $\chi^2$ independence $p = 0.787$ |
| Shalm 2015 | photons, SNSPDs | CH-Eberhard $p$-values down to $5.9\times10^{-9}$; no $S$ | phase-diffusion RNG (running parity, $k = 5$ fresh raw bits) XOR photon-sampling RNG (1 fresh bit) XOR predetermined file of movies, TV shows and digits of $\pi$ (not fresh) | 6 / 2 | phase-diffusion bias $(1.08 \pm 0.07)\times10^{-4}$; Alice's setting frequency 0.500059–0.500138 over six runs; independence $p$ = 0.67, 0.04, 0.27, 0.37, 0.52, 0.68 |
| Rosenfeld 2017 | $^{87}$Rb atoms, event-ready, 398 m | $S = 2.221 \pm 0.033$, 10,000 events | parity of the photon count of one LED/photomultiplier QRNG in a 20 ns bin; no XOR of several bits ("the time budget allows for combining at least 13 bits") | 1 / 1 | largest observed bias $8.74\times10^{-6}$ over all runs |
| BIG Bell Test 2018 | 13 experiments; ETHZ: two transmons about 1 mm apart | ETHZ: $S = 2.3066 \pm 0.0012$ | one human keypress per setting, relayed over the internet. Not space-like separated: "human choices are too slow to be space-like separated from the measurements" | 0 / 0 | humans favour 0: $P(0) \approx 0.5237$; ETHZ: (1, 0) and (0, 1) entered about twice as often as (1, 1); NIST (experiment 13): 11,126,350 trials at $ab$ against 9,202,147 at $a'b'$ |
| Storz 2023 | transmons, 30 m cryogenic link | $S = 2.0747 \pm 0.0033$, $n = 2^{20}$ trials | XOR of the simultaneously generated raw bits of eight laser phase-diffusion sources per side, one fresh raw bit each; per-source bounds $\epsilon_{\text{RNG}} \le$ 0.165–0.283 | 8 / 8 | pair counts 262,200, 261,703, 262,304, 262,369 (row sums of SI Table SV; computed (script)) |

Notes on the table.

- **Recomputed $S$.** The published coincidence tables reproduce the reported values: Handsteiner 2.4251 and 2.5018, Rauch 2.6457 and 2.6281, Storz 2.0747 (computed (script)). For the cosmic tests, which report no error bar, an i.i.d. binomial error from the same tables is $\sigma = 0.0107$, $0.0118$ (Handsteiner runs 1, 2) and $0.0240$, $0.0280$ (Rauch pairs 1, 2) (computed (script); not the authors' figure). For Storz the same estimate gives 0.0033, equal to the reported error.
- **Hensen 2016 inherits $k = 32$.** Its quantum bit is "generated as previously", and the added XOR delays only the start of the readout, "resulting in the same locality conditions as in the first test". The count $k = 32$ is therefore taken from the run-1 supplement.
- **One fresh raw bit per Storz source.** The trial's time margin is 2.08 ns (Storz SI, Table SIII), shorter than the 2.5 ns pulse period of each source, so each running parity gains one fresh raw bit per trial.
- **Running parity.** The phase-diffusion generators (Abellán et al. 2015) output $x_i = x_{i-1} \oplus d_i$, so a setting bit is the XOR of all raw bits so far. Only the last $k$ raw bits are fresh; the older parity lies in the other wing's past and contributes nothing.
- **Every multi-source test combines by XOR.** Hensen, Giustina, Shalm and Storz all combine sources by XOR (running parity, plus XOR across generators or with stored bits). No experiment uses a nonlinear combiner.

## 2. Noisy access

**Class (assumption).** On each side the law predicts each fresh source of the other side's setting through a private channel with bias $\beta$. The channel errors are independent across sources, and the hidden state is otherwise independent of the sources. Counting the raw bits of one laser as separate sources ($K$) adds the assumption that the errors are independent across successive pulses of one device; the device count $K_{\text{dev}}$ drops it, and the bounds that hold under both counts are the robust ones.

**Bound (Lean).** If one side's setting is the XOR of $K$ fresh sources, read with biases $\beta_i$, then $S \le 2 + 2\prod_i \beta_i$ (`noisy_access_chsh_le`). When both sides read the other's sources, $S \le 2 + 2\max(\prod \beta_A, \prod \beta_B)$ (`two_sided_noisy_access_le`). With equal biases, an experiment with CHSH value $S$ and $K$ fresh sources per setting therefore requires

$$\beta \;\ge\; \left(\frac{S - 2}{2}\right)^{1/K}.$$

**General channels (numerical).** If the channels are any private channels with the same average bias, erasure channels do best, and the symmetric two-sided maximum is $S = 2 + 4e(1 - e)$ with $e = \beta^K$ (`verification/emulators/two_sided_leakage.py`; the symmetric erasure case is rechecked by brute force in `exclusion.py`). The required bias is then $\beta \ge e^{1/K}$ with $e = \tfrac12\big(1 - \sqrt{3 - S}\big)$.

**Bounds from existing experiments** (computed (script)). $\sigma$ is the reported error except where marked i.i.d. (ours). A dash means $S - n\sigma \le 2$, so no bound.

| Experiment | $K$ | $S$ | $\beta$ at $S$ | at $S - 2\sigma$ | at $S - 3\sigma$ | general channels, at $S$ | with $K_{\text{dev}}$, at $S$ |
|---|---|---|---|---|---|---|---|
| Storz 2023 | 8 | 2.0747 ± 0.0033 | **0.663** | 0.655 | **0.651** | 0.609 | 0.663 ($K_{\text{dev}} = 8$) |
| Hensen 2015 | 32 | 2.42 ± 0.20 | 0.952 | 0.866 | – | 0.936 | 0.210 |
| Hensen 2016, run 2 | 32 | 2.35 ± 0.18 | 0.947 | – | – | 0.930 | 0.175 |
| Hensen 2015 + 2016 combined | 32 | 2.38 ± 0.136 | **0.949** | **0.913** | – | 0.932 | 0.190 |
| Rauch 2018, pair 1 | 1 | 2.6457 ± 0.024 (i.i.d.) | 0.323 | 0.299 | 0.287 | 0.202 | same |
| Rauch 2018, pair 2 | 1 | 2.6281 ± 0.028 (i.i.d.) | 0.314 | 0.286 | 0.272 | 0.195 | same |
| Handsteiner 2017, run 2 | 1 | 2.502 ± 0.012 (i.i.d.) | 0.251 | 0.239 | 0.233 | 0.147 | same |
| Handsteiner 2017, run 1 | 1 | 2.425 ± 0.011 (i.i.d.) | 0.212 | 0.202 | 0.197 | 0.121 | same |
| Rosenfeld 2017 | 1 | 2.221 ± 0.033 | 0.111 | 0.078 | 0.061 | 0.059 | same |

No bound comes from Giustina 2015 ($K = 4$), Shalm 2015 ($K = 6$) or Li 2018, which report no CHSH value, or from the BIG Bell Test, whose settings are not fresh ($K = 0$): a local law can read a keypress made milliseconds before the trial.

![Excluded per-source bias](../verification/experiments/exclusion_noisy_access.png)

*Figure (computed (script)).* For each experiment, biases below the marker are excluded at that experiment's $K$; the whisker shows the bound at $S - 2\sigma$ where the paper reports $\sigma$. Only the run with the larger $S$ is drawn for Rauch and Handsteiner. The hollow marker places Hensen at $K_{\text{dev}} = 1$. The two dashed curves show what a test at Storz's $S$ and at $S = 2\sqrt2$ would exclude with $K$ fresh XORed sources.

**Reading the bounds.**

- Storz 2023 gives the strongest bound at three standard deviations: $\beta \ge 0.651$, so the law must guess each of the eight sources correctly at least 83% of the time (computed (script)). It holds under both counts of $K$, because the eight sources are separate devices. With general channels it relaxes to $\beta \ge 0.609$.
- The NV-centre tests XOR 32 fresh raw bits, which gives a stronger central bound ($\beta \ge 0.949$ for the combined runs, a 97.5% guess rate), but their larger errors leave $\beta \ge 0.913$ at two standard deviations and no bound at three. Counted by devices ($K_{\text{dev}} = 1$), the same data give only $\beta \ge 0.19$.
- The experimenters' own certification of their generators uses the same product rule: Storz et al. multiply per-source bounds of 0.165–0.283 into $\epsilon_{\text{RNG}} = 5.24\times10^{-6}$, and the phase-diffusion generators of Hensen, Giustina and Shalm bound each raw bit by about 0.12 before XOR ($\epsilon_{\text{RNG}} \le 0.12$ per raw bit in the Shalm supplement; $\epsilon^4 \le 2.0\times10^{-4}$ for four raw bits under "fully paranoid" assumptions in Abellán et al., Table I) (verified from source). A law in this class must therefore predict each source far better than any agent holding all prior classical information can, according to the generators' physical models. The step that is ours is the reduction from $S$ to the required bias.
- The class is narrow on purpose. A law whose prediction errors are correlated across sources is outside it; for such laws XOR does not reduce predictability at all (Santha and Vazirani, as the Storz supplement notes), and no experiment of this kind can constrain them.

## 3. Varying normaliser ($\Delta Z$)

**Class (assumption).** An all-at-once law with positive weights has a normaliser $Z(x, y)$ for each setting pair. If the global measure also samples the settings, then the setting-pair frequencies are proportional to $Z(x, y)$, and observed frequencies bound how much $Z$ can vary across the pairs an experiment measures.

**What such laws need.** The flattest symmetric positive-weight law found that reproduces the cosine on a 16-angle grid has $Z_{\min}/Z_{\max} = 0.891$ (numerical, `notes/NOTE_spacetime_action.md`, Section 4). That is an upper bound on the variation the class needs, about 11% achievable, not a floor. What is certified concerns all pairs of settings, including equal ones, which no two-setting test logs: at least 1.73% at $S = 2\sqrt2$ from $S$ alone, and 9.17% for the full table on four angles (below).

**What a setting log can see.** In the rotor class, $Z(x, y) = \sum_\theta w(\theta - x)\,w(\theta - y)$ with $w(\theta + \pi) = w(\theta)$ (the flip symmetry of the measurement weights). So $Z$ depends only on $\Delta = x - y$ (the rotor, or Bloch-sphere, angle, which is twice the polariser angle), is even, and has period $\pi$. At canonical CHSH angles the four measured pairs have $\vert\Delta\vert \in \{\pi/4, 3\pi/4\}$, and $Z(3\pi/4) = Z(-\pi/4) = Z(\pi/4)$: $Z$ is identical across the four pairs, and the setting log cannot see it at all. The argument that a flat normaliser limits symmetric positive weights to $S \le 2$ needs $Z$ flat across every pair of settings, including pairs from the same side, which no Bell test measures.

Each row folds the four measured $\vert\Delta\vert$ into $[0°, 90°]$ (computed (script) from angles verified from source). "Log allows" is the largest variation of $Z$ across the measured pairs that the setting-pair frequencies permit at three standard deviations (computed (script)).

| Experiment | Angles and state | Folded $\vert\Delta\vert$ for the four pairs | Visible to the log | Log allows |
|---|---|---|---|---|
| Storz 2023 | canonical CHSH, fixed offset angle $\theta = -\pi/4$; maximally entangled | 45°, 45°, 45°, 45° | no | $1.1\times10^{-2}$ |
| Rosenfeld 2017 | $\alpha = 0°, 90°$; $\beta = -45°, 45°$; maximally entangled | 45°, 45°, 45°, 45° | no | not reported per pair |
| Giustina 2015 | polariser $a = 94.4°, 62.4°$; $b = -6.5°, 25.5°$; state with $r \approx -2.9$ (maximal is $r = -1$) | 21.8°, 42.2°, 42.2°, 73.8° | yes, but see below | $5.6\times10^{-4}$ |
| Li 2018 | polariser $A = -83.5°, -119.38°$; $B = 6.5°, -29.38°$; state $\cos(22.05°)\vert HV\rangle + \sin(22.05°)\vert VH\rangle$ | 0°, 71.8°, 71.8°, 0° | yes, but see below | $7.0\times10^{-3}$ |
| Shalm 2015 | angles not extracted; pump state $\cos(16°)\vert H\rangle + \sin(16°)\vert V\rangle$ | – | – | $1.0\times10^{-3}$ |
| Hensen 2015 | angles not extracted | – | – | $2.6\times10^{-3}$ (all recorded settings) |

**Verdict: no current exclusion.** The canonical-angle tests (Storz, Rosenfeld) cannot see a rotor-class normaliser. At Giustina's non-canonical angles, state ($r \approx -2.9$) and detection efficiencies (0.786, 0.762), a rotation-covariant positive law reproduces the full click/no-click table to $10^{-8}$ while keeping $Z$ flat on the four logged pairs to about $10^{-8}$, at visibilities 0.981, 0.990 and 1.000 (computed (script), pre-registered: `verification/spacetime_action/eberhard_delta_z.py`). It does this by moving about 88% variation into pairs that a test with two settings per side never logs: equal settings on both sides, and pairs of one side's own settings. A general symmetric law does the same. So the setting logs of every existing test constrain nothing in this class.

**What logging every pair would certify (Lean: `chsh_le_all_pairs` in `lean/BellCeilings/MeasurementDependence.lean`; checked numerically).** Suppose both labs draw from one set $X$ of settings and every pair is logged, including equal settings. Normalise $Z$ so that $Z_{\max} = 1$ and $Z(u, v) \in [1 - \Delta Z, 1]$ for all $u, v \in X$. Then for any $x_0, x_1, y_0, y_1 \in X$

$$S \;\le\; 2 + 4\,\delta(\Delta Z), \qquad \delta(\Delta Z) = \frac{\sqrt{2\Delta Z} + \Delta Z}{1 - \Delta Z}.$$

*Proof.* Write $P_{xy} = P(\cdot \mid x, y)$ and $E_u(s) \in [-1, 1]$ for the outcome mean given the latent state. Each latent state has local CHSH value at most 2, so taking $P_{x_0y_0}$ as reference, $S \le 2 + \lVert P_{01} - P_{00}\rVert_1 + \lVert P_{10} - P_{00}\rVert_1 + \lVert P_{11} - P_{00}\rVert_1$, and $\lVert P_{11} - P_{00}\rVert_1 \le \lVert P_{11} - P_{01}\rVert_1 + \lVert P_{01} - P_{00}\rVert_1$. Each of the four distances changes one setting. For $P(s \mid x, y) = f_x(s) f_y(s)/Z(x, y)$ with $Z_1 = Z(x, y_1) \le Z_2 = Z(x, y_2)$, Cauchy–Schwarz with $\lVert f_x \rVert_2^2 = Z(x, x) \le 1$ gives $\lVert P_{xy_1} - P_{xy_2}\rVert_1 \le \lVert f_{y_1}/Z_1 - f_{y_2}/Z_2 \rVert_2 \le \big(\lVert f_{y_1} - f_{y_2}\rVert_2 + (1 - Z_1/Z_2)\lVert f_{y_2}\rVert_2\big)/Z_1 \le \delta(\Delta Z)$, because $\lVert f_{y_1} - f_{y_2}\rVert_2^2 = Z(y_1, y_1) + Z(y_2, y_2) - 2Z(y_1, y_2) \le 2\Delta Z$. The proof uses $Z(x, x)$ and $Z(y_1, y_2)$: pairs of equal settings and of one side's own settings. $\square$

| CHSH value $S$ | $2\sqrt2$ | 2.6 | 2.4 | 2.2 | 2.0747 (Storz) |
|---|---|---|---|---|---|
| certified $\Delta Z$ over all pairs | 1.73% | 0.96% | 0.45% | 0.12% | $1.7\times10^{-4}$ |

For small violations the bound behaves like $\Delta Z \ge (S - 2)^2/32$. No random model (2000) and no optimiser point exceeds it (computed (script), `verification/spacetime_action/chsh_all_pairs_check.py`). This bound uses only $S$. Using the whole table on every pair is much stronger. Perfect correlation at equal angles forces each latent state to answer deterministically. The class then becomes $W = \sum_\lambda E_\lambda(G_\lambda)$ over assignments $\lambda$, with each $G_\lambda$ a $4\times4$ completely positive matrix. For $4\times4$ that is the same as PSD and non-negative. So the least variation is an exact SDP: $\Delta Z = 9.17\%$ for a maximally entangled pair on the four canonical angles at $V = 1$. In the optimum, every equal-angle pair is about 10% more frequent than every unequal one (computed (script), `verification/spacetime_action/allpairs_sdp.py`). With eight angles $k\pi/8$ the SDP certifies at least 10.86%, against 10.90% for Neon's rotor law, so that minimum is pinned. For $V < 1$ the bounds come from a relaxation, certified lower bounds of 4.93%, 2.20%, 0.56% and 0.071% at $S$ = 2.602, 2.404, 2.206 and 2.0747 ($V$ = 0.92, 0.85, 0.78, 0.7335).

*Why the relaxation bounds the class when $V < 1$.* Each latent state $s$ answers setting $x$ with weight $f_x(s)$ and outcome probabilities $p_x(a \mid s)$, so it contributes $W_s(x,a;y,b) = f_x f_y\, p_x(a \mid s)\, p_y(b \mid s)$ to every pair, equal settings included. Write $p_x(a \mid s) = \sum_\lambda q_s(\lambda)\,[\lambda_x = a]$ with $q_s(\lambda) = \prod_z p_z(\lambda_z \mid s)$, a mixture of deterministic assignments $\lambda$. The two labs draw independently, so $p_x(a \mid s)\,p_y(b \mid s) = \sum_{\lambda,\mu} q_s(\lambda)\,q_s(\mu)\,[\lambda_x = a][\mu_y = b]$ for all $x, y$, including $x = y$. Hence $W = \sum_{\lambda,\mu} E_{\lambda\mu}(G_{\lambda\mu})$ with $G_{\lambda\mu} = \sum_s q_s(\lambda)\,q_s(\mu)\, f_s f_s^{\mathsf T}$. Because $q_s(\lambda)$ is one number per latent state and full assignment, not per setting, every block, mixed ($\lambda \ne \mu$) or not, is a non-negative combination of the same Gram matrices $f_s f_s^{\mathsf T}$. So each block is symmetric and completely positive, and $G_{\lambda\mu} = G_{\mu\lambda}$. A cross-Gram matrix, possibly asymmetric, would arise only if the mixing weights depended on the setting, and they do not. Random laws confirm it: 300 random laws, each decomposed this way, satisfy every constraint of the relaxation to machine precision (computed (script), `verification/spacetime_action/allpairs_relaxation_check.py`). Every law in the class is therefore a feasible point of the relaxation with the same $Z$, so the relaxation's least $\Delta Z$ is a lower bound for the class. The relaxation forgets only that the block weights factorise as $q_s(\lambda)\,q_s(\mu)$. At $V = 1$ the equal-angle constraints force every block with $\lambda \ne \mu$ to vanish on the settings where $\lambda$ and $\mu$ differ, which recovers the exact problem.

*Exact certificates.* Each bound comes with a dual certificate: rational multipliers $y$ on the table constraints such that, for every block, $-C_b(y)$ is a PSD matrix plus a non-negative one. That gives $\Delta Z \ge 1 - \sum \max(-r, 0)/\sum \max(r, 0)$ with $r_{xy} = \sum_{ab} y_{xyab} P_{xyab}$. The certificates are verified in exact rational arithmetic, with rigorous rational bounds on the cosines, so the solver's tolerance does not enter (computed (script), `verification/spacetime_action/allpairs_certificate.py`). The plain $8\times8$ PSD-and-non-negative relaxation gives 0, because the quantum table with flat $Z$ is itself a Gram matrix.

*Direction (certified).* The spread $\Delta Z$ says how much the frequencies must vary, not where. A second certificate settles the direction. The contrast $D$ is the mean equal-angle frequency minus the mean unequal one, divided by the mean over all 16 pairs. Over every law in the class it is at least $+7.34\%$, $+3.59\%$, $+1.52\%$ and $+0.37\%$ at $S$ = $2\sqrt2$, 2.602, 2.404 and 2.206 (verified in exact arithmetic, `allpairs_certificate.py`). So every such law over-represents equal-angle pairs. The fraction of trials in which both labs choose the same angle is $\tfrac14 + \tfrac{3}{16}D$: at least 26.38%, 25.67%, 25.28% and 25.07%, against exactly 25% in quantum mechanics.

*As an independence test.* Uneven generators would raise the equal-angle fraction above 25% with no superdeterminism at all. So the statistic to use is $E = f_{\text{eq}} - \sum_i \hat p_A(i)\,\hat p_B(i)$, which quantum mechanics puts at 0 for any marginals. In the class, with setting frequencies $Z/T$, $E = A/T - \sum_x p_x^2$. The class can lower it only by making its own marginals uneven, so the certified bound is conditional on the measured marginals: if they lie within $\varepsilon$ of $\tfrac14$, then $E \ge A_{\min}(\varepsilon)/T - \tfrac14 - 4\varepsilon^2$, with $A_{\min}$ a linear SDP and exact certificate. At $\varepsilon = 0.1\%$: $E \ge$ +1.376%, +0.672%, +0.284% and +0.070% at $S$ = $2\sqrt2$, 2.602, 2.404 and 2.206. At $\varepsilon = 1\%$: +1.336%, +0.632%, +0.245% and +0.030% (verified in exact arithmetic, `allpairs_certificate.py`). Removing the effect at $S \approx 2.4$ would take marginal unevenness of about 3% per angle, which would itself be visible.

*Which laws are in the class.* The class asks that the two labs carry the same weight function. Three results say when a physical law gives that, and how much departure from it the prediction survives.

1. **Mirror symmetry through a plane of sites gives the class (on paper; checked in `verification/spacetime_action/reflection_scope.py`).** Take a local all-at-once law with positive weights, that is, a Markov random field on a lattice. Suppose it is invariant under a reflection $\theta$ that swaps the two labs and fixes a plane $P$ of sites, with no interaction term touching both sides, and suppose lab B's apparatus is the mirror image of lab A's. Split the weight as $\Phi_L(\sigma_L, \sigma_P)\,\Phi_P(\sigma_P)\,\Phi_L(\theta\sigma_R, \sigma_P)$. Then
$$W(i, j) = \sum_{s} m_i(s)\, m_j(s), \qquad m_i(s) = \sqrt{\Phi_P(s)} \sum_{\sigma_L \text{ read as } i} \Phi_L(\sigma_L, s),$$
with $s$ running over configurations of the mirror plane. This is the symmetric positive class, with the latent state equal to the configuration on the plane. The argument is the site reflection positivity of Fröhlich, Israel, Lieb and Simon (Commun. Math. Phys. **62**, 1 (1978)). Reflection positivity alone is weaker. Through a plane of sites the two halves are independent given the plane, so $Z$ is a Gram matrix of non-negative vectors. A mirror that cuts bonds gives a crossing kernel $K$ that reflection positivity makes positive semidefinite, but not necessarily completely positive, and then the Gram vectors $K^{1/2}F_x$ can have negative entries. So the class is a mirror through sites, or more generally a completely positive crossing.

2. **Mirror symmetry alone does not (computed, same script).** Reflection-positive crossings that are not completely positive are treated in `NOTE_reflection_positivity.md`: with flat setting frequencies they reach exactly Tsirelson's bound and show no signature. If the mirror plane cuts bonds instead of passing through sites, the crossing term $K(u, v) = K(v, u) \ge 0$ gives $W = \sum_{u,v} A(u)\,K(u,v)\,A(v)^{\mathsf T}$. A completely positive $K$ keeps the law in the class. A $K$ that is not positive semidefinite does not: with $K$ the permutation matrix of an involution, every symmetric non-negative $W$ is reachable. An explicit law of this kind, with 56 boundary states and a swap across the cut, reproduces the four-angle table at $S = 2\sqrt2$ with exactly flat setting frequencies.

3. **The prediction survives sizeable asymmetry (numerical, `verification/spacetime_action/asymmetry_sdp.py`).** Let the labs' weights differ, $M_B = M_A(1 + \eta D)$ entrywise with $\lvert D\rvert \le 1$, so that for every latent state, setting and outcome the two weights agree within a factor $1 \pm \eta$. A lifted SDP relaxation, keeping the per-latent-state structure ($v = [f; d]$ with $\lvert d\rvert \le f$, each block PSD with non-negative image under the cone's inequalities), bounds the signature from below. Explicit laws with exactly flat $Z$ bound the needed asymmetry from above.

| $\eta$ | 0 | 1% | 5% | 10% | 20% | 30% |
|---|---|---|---|---|---|---|
| least spread, $S = 2\sqrt2$ | 9.17% | 9.16% | 9.05% | 8.70% | 7.25% | 4.68% |
| least $E$, $S = 2\sqrt2$ | +1.376% | +1.375% | +1.356% | +1.295% | +1.049% | +0.625% |
| least spread, $S = 2.404$ | 2.20% | 2.19% | 2.07% | 1.67% | 0.05% | none |
| least $E$, $S = 2.404$ | +0.284% | +0.284% | +0.267% | +0.214% | ≈ 0 | none |

($E$ with marginals within 0.1% of uniform.) The bound falls quadratically at small $\eta$, so a few per cent of asymmetry costs almost nothing. It reaches zero at $\eta \approx 41\%$ at $S = 2\sqrt2$ and $\eta \approx 20\%$ at $S = 2.404$ (at $15\%$ the spread is still at least 1.00% and $E$ at least +0.125%). Explicit laws with no setting signature at all exist at $\eta = 59.5\%$ and $34.9\%$. So an escape by asymmetry needs the two labs' weights to differ by between 20% and 35% per latent state at $S \approx 2.4$, and between 41% and 60% at Tsirelson's bound. For the Eberhard statistic the same steps give $J \le 2\,\delta(\Delta Z)$, so $\Delta Z \gtrsim J^2/8$ (Neon); at Giustina's four angles that certifies only $5\times10^{-6}$ over all 16 pairs, while the flattest law found needs 3.9%.

Two further conditions apply to any future exclusion (assumption). If $Z$ varies only on trials that carry an entangled pair, the allowed variation is diluted by the fraction of such trials: about $3.5\times10^{-3}$ in Giustina's experiment (verified from source), which turns $5.6\times10^{-4}$ into $0.16$. Laws with a flat normaliser (asymmetric weights, or a transport chain) are untouched, as is a reading in which the settings are clamped rather than sampled. Cosmic and human-choice tests constrain nothing here: their setting frequencies are far from uniform for ordinary reasons (stellar spectra, human habits).

## 4. Transport decay ($\varepsilon$)

**Class (assumption).** The correlation travels with the setting photon through a lattice law that loses a fraction $\varepsilon$ of it per unit distance, so $S(d) = 2\sqrt2\,(1 - \varepsilon)^d$ (`notes/NOTE_spacetime_action.md`, bulk-softening law). Distance is the light-travel distance $c\,t_{\text{lb}}$ to the nearer setting source, which is shorter than the comoving distance and so gives the weaker bound.

| Test | $S$ | $d$ | $\varepsilon$ per light-year, at $S$ | at $S - 3\sigma$ (i.i.d.) |
|---|---|---|---|---|
| Rauch 2018, pair 1 | 2.6457 | $7.78\times10^9$ ly | $8.6\times10^{-12}$ | $1.2\times10^{-11}$ |
| Rauch 2018, pair 2 | 2.6281 | $3.22\times10^9$ ly | $2.3\times10^{-11}$ | $3.3\times10^{-11}$ |
| Handsteiner 2017, run 2 | 2.502 | 577 ly | $2.1\times10^{-4}$ | $2.4\times10^{-4}$ |

$S$ and $d$ are verified from source; $\varepsilon$ is computed (script). The Rauch pair-1 bound, $\varepsilon \le 8.6\times10^{-12}$ per light-year, holds whatever the lattice spacing below a light-year. At Planck spacing ($5.9\times10^{50}$ steps per light-year) it is $1.5\times10^{-62}$ per step: such a law must be exact.

## 5. What existing experiments exclude

- **Noisy access.** At three standard deviations: laws that predict each fresh source with bias below 0.651 (Storz, $K = 8$; 0.609 with general channels). At two standard deviations, and counting raw bits as sources: bias below 0.913 at $K = 32$ (Hensen 2015 + 2016). Single-source tests exclude bias below 0.29 (Rauch, i.i.d. error) or 0.061 (Rosenfeld). All computed (script) from the Lean bound.
- **Varying normaliser.** Nothing. At canonical CHSH angles a rotor-class normaliser is identical across the four logged pairs. At Giustina's non-canonical angles the class keeps the four logged pairs flat to $10^{-8}$ by moving its variation into pairs no two-setting test logs (computed (script)). A test that logs every pair would show it: the setting-pair frequencies must differ by at least 9.17% (max to min) at $S = 2\sqrt2$ and 2.20% at $S = 2.404$, and the settings must fail an independence test through excess coincidences: equal-angle fraction minus the product of the measured marginals at least +1.38% and +0.28%, given marginals within 0.1% of uniform (certified; Section 3; proposal in `notes/PROPOSAL_common_angle_bell_test.md`).
- **Transport decay.** Laws that lose more than $8.6\times10^{-12}$ of the correlation per light-year are excluded (Rauch pair 1). Computed (script).

Outside these classes nothing is excluded: laws with correlated prediction errors across sources, varying-normaliser laws at the angles tested so far, flat-normaliser laws, and any law whose starting state already encodes every setting.

## 6. Experiments that would cut further

1. **More fresh sources per setting, with good statistics.** The bound tightens as $\beta \ge ((S - 2)/2)^{1/K}$. At Storz's $S$, $K = 32$ would force $\beta \ge 0.902$ and $K = 128$ would force $\beta \ge 0.975$ (both still 0.898 and 0.974 at $S - 3\sigma$); at $S = 2\sqrt2$, $K = 32$ forces 0.973 (computed (script)). For running-parity generators $K$ is the raw-bit rate times the space-like window: Hensen's 200 MHz generator fitted 32 fresh bits into 160 ns. Rosenfeld's paper states its time budget allows XORing at least 13 bits; at its $S$ that would force $\beta \ge 0.844$ (0.806 at $S - 3\sigma$; computed (script)). The event-ready tests have time budgets of 1.3 µs (Rosenfeld) and 4.3 µs (Hensen) (Storz SI, Table SIII), and a 400 MHz source like each of Storz's yields 400 raw bits per microsecond, so $K$ in the hundreds is within reach if the generator may use a large part of the budget (projection). The gain counts only if $S - 3\sigma > 2$, which the NV tests do not reach.
2. **Separate devices.** To make the bound hold under the stricter device count, XOR bits from $K$ physically separate sources, as Storz did with eight.
3. **A nonlinear combiner.** Every multi-source test XORs. A parity of $K$ bits is a single linear form, so a law with linear access to the sources decodes it with $O(K)$ channels, or with one channel when the sources sit in a contiguous block (`notes/PROOF_feasibility.md`, Theorem F2.1(2)). A bent combiner, $h(z) = z_1z_2 \oplus z_3z_4 \oplus \dots$, leaves bias at most $2^{-(K-r)/2}$ to a law reading $r$ linear forms, so keeping $S \ge 2 + \delta$ needs $r \ge K - 2\log_2(2/\delta)$ (Theorem F2.1(3), on paper, checked by exhaustive enumeration in `verification/emulators/f2_bias_check.py`). A bent function is not exactly balanced (its bias is $2^{-K/2}$, negligible for $K \ge 32$). No experiment has tested this linear-access class. The noisy-access bound for a nonlinear combiner is not derived here.
4. **Log every setting pair.** Both labs draw from one common set of angles, including equal ones, on a platform with an entangled pair in every trial and both loopholes closed. Every Gram-matrix entry becomes a logged frequency, and the symmetric positive class must show $\Delta Z \ge 9.17\%$ at $S = 2\sqrt2$ and $2.20\%$ at $S = 2.404$ for the full table (certified in exact arithmetic); from $S$ alone, $1.73\%$ and $0.45\%$ (Lean). See `notes/PROPOSAL_common_angle_bell_test.md` for the statistics this needs.

## 7. Multipartite experiments

Multipartite tests use GHZ-type states of $n$ parties and the Mermin, MABK or Svetlichny inequalities. They connect to two parts of this project: the cost of $n$-party statistics for local laws (`notes/PROOF_feasibility.md`, F3, where GHZ statistics are the cheapest tier), and the multipartite ceilings (`notes/NOTE_multipartite_ceiling.md`), which bound such a Bell value by the state's genuine multipartite entanglement. A reported fidelity gives a second, separate handle on the same state. None of them enters the exclusion plot: only one closes the locality loophole, it uses one random-number generator per party, and no noisy-access bound for Mermin-type inequalities is derived here.

The table lists tests that report both a Bell value and a fidelity to the target state. Values and fidelities are verified from source; "ratio" is the value divided by the quantum maximum (computed (script)). The bounds are given as (local bound / quantum maximum) in each paper's normalisation.

| Experiment | Platform | $n$ | Inequality (local / quantum max) | Value | Ratio | Fidelity (method) | Locality closed |
|---|---|---|---|---|---|---|---|
| Lavoie 2009 | photons | 3 | Svetlichny (4 / $4\sqrt2$) | 4.51 ± 0.14 | 0.797 | 0.84 ± 0.01 (full tomography) | no |
| Erven 2014 | photons, stations up to 0.8 km from the source | 3 | Mermin (2 / 4) | 2.77 ± 0.08 | 0.693 | 0.829 ± 0.003 (full tomography at the source, before distribution) | yes: one QRNG per party; fair sampling assumed |
| Hamel 2014 | photons, cascaded down-conversion | 3 | Mermin (2 / 4); Svetlichny (4 / $4\sqrt2$) | 3.04 ± 0.10; 4.88 ± 0.16 | 0.760; 0.863 | 0.862, no uncertainty given (full tomography) | no |
| Zhao 2003 | photons | 4 | MABK (2 / $4\sqrt2$) | 4.433 ± 0.032 | 0.784 | 0.840 ± 0.007 (populations plus a coherence inferred from the Bell value) | no |
| DiCarlo 2010 | superconducting transmons | 3 | Mermin (2 / 4) | 3.4 ± 0.1 (largest over a phase sweep) | 0.850 | 0.87 ± 0.01 (full tomography, same sweep) | no |
| Neeley 2010 | superconducting phase qubits | 3 | Mermin (2 / 4) | 2.076, no uncertainty given (evaluated on the reconstructed state) | 0.519 | 0.62 (maximum-likelihood tomography) | no |
| Barreiro 2013 | trapped ions, one trap | 3, 4, 6 | two-setting device-independent witness, equivalent to Svetlichny ($2^{n-1}$ / $2^{n-1}\sqrt2$) | 4.78 ± 0.06; 10.42 ± 0.06; 40 ± 1 | 0.845; 0.921; 0.884 | $n = 6$: 0.919 ± 0.003 (full tomography) | no; crosstalk raises the local bounds to 4.070, 8.43, 34.0 |

What the table shows.

- **Bell value and fidelity measure overlapping things.** At their optimal settings, the three-party Mermin and Svetlichny operators equal the quantum maximum times $\vert 000\rangle\langle 111\vert + \vert 111\rangle\langle 000\vert$ (checked numerically in `exclusion.py`). When both numbers come from the same state, with settings matched to the target state's phase, the ratio is therefore $2\,\mathrm{Re}\,\rho_{000,111} = 2F - P$, where $P$ is the population of $\vert 000\rangle$ and $\vert 111\rangle$. The dephasing prediction $2F - 1$ (all population in those two states) is then the floor, and white noise is one value of $P$ among others.
- **The data sit above the floor, mostly near white noise.** For five of the seven independent comparisons (Lavoie, Hamel's Svetlichny value, DiCarlo, Neeley, Barreiro at $n = 6$) the ratio is closer to the white-noise prediction $(2^nF - 1)/(2^n - 1)$ than to $2F - 1$; Erven (fidelity measured before distribution) and Hamel's Mermin value are closer to $2F - 1$ (computed (script)). Zhao's fidelity is derived partly from the Bell value, so it is not an independent comparison.
- **The ratio does not fall with $n$ in these data.** The ion test reaches 0.845, 0.921 and 0.884 of the quantum maximum at $n = 3, 4, 6$; the three-party photonic and superconducting values run from 0.52 to 0.86.
- **No multipartite test combines several sources per setting.** Only Erven 2014 closes the locality loophole, with one quantum random-number generator per party.

## Sources

Bipartite experiments (each verified from the arXiv text, its supplement, and the journal page):

- J. Handsteiner et al., "Cosmic Bell Test: Measurement Settings from Milky Way Stars", Phys. Rev. Lett. **118**, 060401 (2017), arXiv:1611.06985, doi:10.1103/PhysRevLett.118.060401.
- D. Rauch et al., "Cosmic Bell Test Using Random Measurement Settings from High-Redshift Quasars", Phys. Rev. Lett. **121**, 080403 (2018), arXiv:1808.05966, doi:10.1103/PhysRevLett.121.080403.
- M.-H. Li et al., "Test of Local Realism into the Past without Detection and Locality Loopholes", Phys. Rev. Lett. **121**, 080404 (2018), arXiv:1808.07653, doi:10.1103/PhysRevLett.121.080404.
- B. Hensen et al., "Loophole-free Bell inequality violation using electron spins separated by 1.3 kilometres", Nature **526**, 682–686 (2015), arXiv:1508.05949, doi:10.1038/nature15759 (Supplementary Information, section I, for $k = 32$).
- B. Hensen et al., "Loophole-free Bell test using electron spins in diamond: second experiment and additional analysis", Sci. Rep. **6**, 30289 (2016), arXiv:1603.05705, doi:10.1038/srep30289.
- M. Giustina et al., "Significant-Loophole-Free Test of Bell's Theorem with Entangled Photons", Phys. Rev. Lett. **115**, 250401 (2015), arXiv:1511.03190 (supplement as arXiv ancillary file), doi:10.1103/PhysRevLett.115.250401.
- L. K. Shalm et al., "Strong Loophole-Free Test of Local Realism", Phys. Rev. Lett. **115**, 250402 (2015), arXiv:1511.03189 (supplement as arXiv ancillary file), doi:10.1103/PhysRevLett.115.250402.
- W. Rosenfeld et al., "Event-Ready Bell Test Using Entangled Atoms Simultaneously Closing Detection and Locality Loopholes", Phys. Rev. Lett. **119**, 010402 (2017), arXiv:1611.04604, doi:10.1103/PhysRevLett.119.010402.
- The BIG Bell Test Collaboration, "Challenging local realism with human choices", Nature **557**, 212–216 (2018), arXiv:1805.04431, doi:10.1038/s41586-018-0085-3.
- S. Storz et al., "Loophole-free Bell inequality violation with superconducting circuits", Nature **617**, 265–270 (2023), doi:10.1038/s41586-023-05885-0 (Supplementary Information, sections II, VIII and X).

Random-number generators and theory:

- C. Abellán, W. Amaya, D. Mitrani, V. Pruneri, M. W. Mitchell, "Generation of Fresh and Pure Random Numbers for Loophole-Free Bell Tests", Phys. Rev. Lett. **115**, 250403 (2015), arXiv:1506.02712, doi:10.1103/PhysRevLett.115.250403.
- M. Santha and U. V. Vazirani, "Generating quasi-random sequences from semi-random sources", J. Comput. Syst. Sci. **33**, 75–87 (1986).
- M. Matsui, "Linear cryptanalysis method for DES cipher", EUROCRYPT '93, LNCS **765**, 386–397 (1994) (piling-up lemma).

Multipartite experiments (each verified from the arXiv text; journal data from the publisher record):

- J. Lavoie, R. Kaltenbaek, K. J. Resch, "Experimental violation of Svetlichny's inequality", New J. Phys. **11**, 073051 (2009), arXiv:0909.0789, doi:10.1088/1367-2630/11/7/073051.
- C. Erven et al., "Experimental three-photon quantum nonlocality under strict locality conditions", Nat. Photon. **8**, 292–296 (2014), arXiv:1309.1379, doi:10.1038/nphoton.2014.50.
- D. R. Hamel et al., "Direct generation of three-photon polarization entanglement", Nat. Photon. **8**, 801–807 (2014), arXiv:1404.7131, doi:10.1038/nphoton.2014.218.
- Z. Zhao et al., "Experimental Violation of Local Realism by Four-Photon Greenberger-Horne-Zeilinger Entanglement", Phys. Rev. Lett. **91**, 180401 (2003), arXiv:quant-ph/0302137, doi:10.1103/PhysRevLett.91.180401.
- L. DiCarlo et al., "Preparation and measurement of three-qubit entanglement in a superconducting circuit", Nature **467**, 574–578 (2010), arXiv:1004.4324, doi:10.1038/nature09416.
- M. Neeley et al., "Generation of three-qubit entangled states using superconducting phase qubits", Nature **467**, 570–573 (2010), arXiv:1004.4246, doi:10.1038/nature09418.
- J. T. Barreiro et al., "Demonstration of genuine multipartite entanglement with device-independent witnesses", Nat. Phys. **9**, 559–562 (2013), arXiv:1303.2433, doi:10.1038/nphys2705.

Data and code: `verification/experiments/` (`bell_experiments.json`, `exclusion.py`, `exclusion_noisy_access.png`).
