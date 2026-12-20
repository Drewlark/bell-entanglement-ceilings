# Emulators of Quantum Dynamics: Classes, Resources, and Where the Cost Sits

Draft, 18 December 2026.

This note puts the results of the other notes in this repository, and of the companion experiments (16–18 December 2026, not included here), into one framework. Apart from one bound (the entropy-deficit bound in Section 2, class B, checked in Lean) it proves nothing new. It gives one definition of an emulator and one list of resources, and then says which result constrains which resource. The guiding question is how much it costs a classical or deterministic substrate to reproduce the observable statistics of quantum dynamics.

## Status

- **The definitions** (Sections 1–2) are new here.
- **Theorems** have the status given in their own notes: checked in Lean, or proved on paper. The entropy-deficit bound is new here and checked in Lean (`lean/BellCeilings/CorrelationBudget.lean`).
- **Figures marked (num.)** come from simulations. Where a script is named, for example (num., `budget.py`), the figure is reproduced by that script in `verification/emulators/`; each runs in seconds to a few minutes on a laptop. The other (num.) figures come from the companion experiments, whose code is not in this repository.
- **The summary in Section 4** describes the evidence; it is not a theorem.

---

## 1. Setting

No observers are assumed.
- **World.** A lattice of cells, a local deterministic update rule $F$, and an initial measure $\mu$ on the first slice. One sample of $\mu$ is one universe.
- **Bell trial.** Four regions: settings $X, Y$ and outcomes $A, B$. $X$ lies in $A$'s past light cone and not in $B$'s, and $Y$ lies in $B$'s and not in $A$'s. Each outcome's distribution must not depend on the distant setting. These are the strict conditions of `NOTE_telescoping_bell.md`.
- **Target.** A quantum process: a unitary rule $U$ on a chain (mostly the T6 automaton here), a state, and a set of observables with their Born-rule statistics.
- **Emulator.** A world $(F, \mu)$ together with a readout $R$, a map from ontic configurations to outcomes. The readout statistics must match the target's to accuracy $\varepsilon$ (total variation, or fidelity where stated) up to a horizon $T$.

**Correlation budget.** In a local world each outcome is a function of the initial data in its past light cone. Every way of writing the outcomes as $A = f(X, \Lambda)$, $B = g(Y, \Lambda)$ is a hidden-variable representation of the trial. The correlation budget is $I(XY; \Lambda)$; the lower bound $I \ge I_{\min}(S)$ in class B holds for every representation. Measurement independence means that some representation has $I = 0$.

**Resources.** Every emulator is scored on the same list; these are the columns of the companion experiments' ledger of emulators.

| Resource | Meaning |
|---|---|
| ontic bits | bits of state, per site or in total |
| description | bytes needed to specify $F$ and $\mu$ |
| work | operations per step, and per readout |
| readout locality | the region $R$ reads to produce one site's outcome |
| correlation budget $I$ | the mutual information $I(XY; \Lambda)$, in bits per trial, between a trial's settings and a hidden variable $\Lambda$ that fixes each outcome together with that wing's own setting: $A = f(X, \Lambda)$, $B = g(Y, \Lambda)$ (defined below) |
| order of the start | defect rate or noise in the initial slice that the emulator tolerates |
| quantum pockets $k$, $p$ | largest entangled pocket, and its infidelity $p$ to a product across the cut between the measured regions |
| accuracy $\varepsilon$, horizon $T$ | as above |

---

## 2. Classes

### A. Local, measurement-independent
$F$ is local, the readout is local, and there are no quantum pockets. Each setting's source cells are independent of the other setting's source cells and of the rest of the two past light cones. Then some representation has $I = 0$. Take $\Lambda$ to be the rest of the two pasts together with, for each setting, the information in its source cells beyond the setting itself, chosen independent of the setting; the functional representation lemma allows this. Bell's theorem gives $S \le 2$ whatever the other resources are, so nothing can be traded. (num., `budget.py`) An emulator that draws its settings from an independent random stream gives $S = 1.997 \pm 0.004$, while the same emulator with settings that depend on $\lambda$ gives $2.826 \pm 0.003$.

### B. Local, superdeterministic
This is class A, except that the setting sources may be correlated with each other or with the rest of the two pasts, so that every representation can have $I > 0$.
- **Reach.** $S = 3$ with four channels at every dyadic gap. $S \to 4$, and an exact $\cos(a - b)$, with the telescoping rule (`NOTE_telescoping_bell.md`). Nothing in the class selects $2\sqrt2$.
- **Correlation budget, settings from private data.**
  - With uniform settings, a trial at CHSH value $S$ needs $I \ge I_{\min}(S) = 2 - h(q) - q\log_2 3$, $q = (4+S)/8$: $0.0463$ bits at $2\sqrt2$. Hall and Branciard (arXiv:2007.11903, Eq. 29) prove this is the minimum for every $S$ and call it the retrocausal minimum, because it needs settings that are correlated with each other given the hidden variable. (num., `budget.py`) A certified convex minimization reproduces it at nine values of $S$.
  - If a trial's two settings are independent given the hidden variable, the minimum is larger: $I_C(S) = 2 - 2h\big(\sqrt{(4-S)/8}\big)$ for $S \le 3.62$, about $0.080$ bits at $2\sqrt2$ (their causal case, Eq. 41). A start that is a Gibbs state of a local interaction at positive temperature has this property when the two setting cells are far apart, so natural starts pay the larger price.
  - **The budget is paid from the entropy deficit (Lean).** Take a world with finitely many configurations $\Omega$ and a distribution $p$ on them. Suppose each trial's outcomes depend only on that trial's own settings $Z_m$ and on the rest $W$ of the world, not on other trials' settings. Then the budgets of all trials together are at most the entropy deficit: $\sum_m I(Z_m; W) \le \log|\Omega| - H(p)$ (`CorrelationBudget.sum_mutualInfo_le_deficit`).
    - A reversible rule conserves the deficit, and doubly stochastic noise only lowers it (`deficit_comp_equiv`, `deficit_bistochastic_le`).
    - Both assume a bijection on a fixed state space. An injective map into a larger space, as in an expanding universe, raises the deficit for free (D. Layzer, "The Arrow of Time", *Scientific American* **233**(6), 56 (1975), doi:10.1038/scientificamerican1275-56; S. Frautschi, "Entropy in an Expanding Universe", *Science* **217**, 593 (1982)): the per-trial Bell price is unchanged, but the budget that pays for it can grow (Lean: `deficit_embed`, an increase of $\log(\lvert\Omega'\rvert/\lvert\Omega\rvert)$).
    - So a reversible world whose start falls $\Delta H$ bits short of maximum entropy can run at most $\Delta H / I_{\min}(S)$ trials at CHSH value $S$ (`chsh_trials_le_deficit`, which also formalizes the per-trial minimum for CHSH). That is 21.6 trials per bit of deficit at Tsirelson's bound, or 12.5 when the setting cells are independent given the rest.
    - No independence between trials is needed. The restriction that no outcome reads another trial's settings is needed: with two independent settings and $W = X_1 \oplus X_2$, both trials look fully measurement-dependent on one bit of correlation.
    - This is the reversible-world form of F1.4 in `PROOF_feasibility.md`.
  - **Consequences.**
    - A world that starts at maximum entropy supports no Bell violation at all: the uniform distribution is invariant under a reversible rule, so every cell stays independent of every other.
    - The correlations a superdeterministic world uses come from the same low-entropy start as its arrow of time.
    - For a universe like ours the deficit is astronomically large, so the bound is a conservation law, not a no-go.
- **Settings from the common past only (a typical start).** The cost moves into the rule. A single evaluation of the rule must predict the setting function $h$ with accuracy at least $\frac12 + \frac{S-2}{4}$ (F2.2; Lean: `circuit_agreement`). For quadratic bent $h$ the number of channels must grow as $K/2$ (F2.1). Alternatively the start can precompute $h$. (num.) That makes it fragile: once the dynamics scrambles, one flipped bit destroys the correlation.
- **Order of the start.**
  - *Thermal formation.* On a thermally formed Newman–Moore start, $S$ decays as $\exp(-c\, d^{\log_2 3})$ with the distance $d$ (F1). (num., `hot_start.py`) At $\eta = 0.99$ the simulated $S$ matches $\frac32\mu(1+\mu)$, $\mu = \eta^{3^{k+1}}$, to within 0.02 for $d = 6$ to 96; (num.) fits over several $\eta$ give exponents 1.57–1.60.
  - *Site flips after formation* cost a constant that does not depend on $d$, and a majority over a few copies removes it (num., `hot_start.py`). A majority per cell, the decoder a uniform local rule can run, does not restore distance independence on a thermally formed start.
  - *Equilibrium starts* (num., Baxter–Wu) face a trilemma. Ordered states give distance-independent violations only across an ensemble of universes. Disordered states give them only within a correlation length. Critical states give neither at finite size.
  - *Zero-temperature Newman–Moore starts* escape the trilemma ($S = 4$ at every $d$), but settings that combine several noisy cells lose the violation fast. (num.) With site noise tuned so that single-cell settings give Tsirelson's value, settings of $m = 1, 2, 3, 5$ cells on both wings give $S = 3.32, 2.64, 2.28, 2.04$.
  - *Stretching a small ordered patch* gives distance independence. (num.) Trial independence is then capped by the patch's entropy, at about 2 bits per independent trial.

### C. Hybrid: classical background with capped quantum pockets
Quantum pockets hold at most $k$ parties. Their state has overlap at least $1 - p$ with a product across the cut between the measured regions.
- **Bell.** $S \le 2\sqrt{1 + 4p(1-p)}$ (Lean for a pure product reference state; on paper for a mixed one). So reaching $S$ needs $p \ge p_{\min}(S) = \frac{1 - \sqrt{2 - S^2/4}}{2}$, and Tsirelson's bound needs $p = \frac12$.
- **$n$ parties.** $M_n \le 2^{n/2}\sqrt{1 + 4p(1-p)}$ across any cut (Lean for cuts that split the party order). At $p = 0$, equal pockets of $k \ge 2$ parties cap $M_n$ at $2^{-(r-1)}Q_n$ (Nagata–Koashi–Imoto).
- **Random circuits.** A $k$-body truncation has $\mathbb{E}[F_{\text{XEB}}] = \sum_{j \le k}\binom{n}{j}/(2^n + 1)$ (F3.2, proved).
- **Where the work goes.** (num.) In a toy 2D cosmology whose pockets decohere by scattering, the top 1% of the area by collision rate holds 73% of the pocket compute.
- **Records are cheap.** (num.) A classical emulator reproduces a detector's macroscopic record while getting its microstate wrong.

### D. Deterministic dynamics for the unitary itself
$F$ is a permutation of ontic states, with any number of ancillas. The target is $U$'s action on all states. The readout is an isometry $V$ into the Hilbert space, with $PV = VU$.
- **Exact: impossible for T6.** It fails at every rational $\cos(\theta/2) \ne 0$ and every $N \ge 2$, for any number of ancillas and any global phase (Lean: `t6_no_finite_order_dilation`, `t6_no_phase_dilation`). It also fails at every fixed angle once $N$ is large (proof sketch).
- **Approximate, with a nonlocal readout (the "cogwheel").**
  - Round the eigenphases to multiples of $2\pi/L$. This gives a permutation on $D \cdot L$ states, which tracks $U$ to $\varepsilon$ for $T$ steps when $L \approx \pi T/\varepsilon$. (num., `cogwheel.py`) For $T = 1000$, $\varepsilon = 0.01$, $N = 12$ and $\theta = \pi/2$: $L = 312{,}339$ (free) and $313{,}512$ (interacting, $\phi = 0.2$), against $\pi \cdot 10^5 = 314{,}159$.
  - Memory is cheap, $\log_2 D + \log_2(\pi T/\varepsilon)$ bits, and so is the description, a 587-byte program.
  - But $V$ is $U$'s eigenbasis, spread over 12–27% of the basis states for the interacting rules (num., `cogwheel.py` for one of them). A readout therefore costs about $D^2$ operations, after about $20D^3$ once. The exponential moves from memory into readout work. (num., `cogwheel.py`) $L$ is the same for free and interacting rules, to within 0.5%.
- **Approximate, with a local readout: open.** (num.) At generic angles, local deterministic substrates lose a fixed fraction per site per step: 3–7% at large angles for $N = 6$–$12$. These substrates are shallow brickworks and local reversible automata, with up to two hidden ancilla bits per site.
  - Ancillas recover at most 0.2–0.9% per site.
  - The circuit depth needed to reach the spectral floor grows with $N$.
  - Near the classical point $\theta = \pi + \delta$, the error per site per step grows as $\delta^2$. Depth lowers the prefactor but not the power.

  The T6 theorems explain why a local route cannot become exact: no choice of the local gate angle gives finite order (Part 1 for rational cosines, Part 3 for large $N$).
- **Near $\theta = \pi$ a cyclic shift is a good emulator.** Match the eigenphases of one wall's step to a single ladder of $N + 1$ levels. The resulting cyclic shift has states that sit almost entirely on single bonds, so it is essentially the $\theta = \pi$ rule. (num., `near_pi.py`) At $c = 2/\pi$ it reproduces one wall for $1.9\times10^4$, $6.1\times10^5$ and $1.0\times10^7$ steps at $N = 128, 256, 512$, a fitted exponent of 4.6, roughly $N^4$; at $c = 0.5$ the horizon grows about as $N^2$. (num.) Coarse observables (wall densities) last $10^7$ steps at $N = 512$.

---

## 3. Two prices for the same violation

To reach a CHSH value $S$, class C pays in pocket infidelity, $p_{\min}(S)$. Class B, with settings from private data, pays in correlation budget: $I_{\min}(S)$ bits per trial for an unrestricted start, and $I_C(S)$ when the two settings are independent given the hidden variable.

| $S$ | $p_{\min}(S)$ (class C) | $I_{\min}(S)$, bits per trial (class B) | $I_C(S)$, bits per trial (class B, causal) |
|---|---|---|---|
| 2.05 | 0.013 | 0.00015 | 0.00023 |
| 2.1 | 0.026 | 0.0006 | 0.0009 |
| 2.2 | 0.056 | 0.0025 | 0.0038 |
| 2.4 | 0.126 | 0.0101 | 0.0161 |
| 2.6 | 0.222 | 0.0234 | 0.0387 |
| 2.8 | 0.400 | 0.0429 | 0.0739 |
| $2\sqrt2$ | 0.500 | 0.0463 | 0.0802 |
| 3 | not reachable | 0.0696 | 0.126 |
| 3.5 | not reachable | 0.177 | 0.377 |
| 4 | not reachable | 0.415 | (Eq. 42 of Hall and Branciard) |

- **Near $S = 2$:** $p_{\min} \approx (S-2)/4$ grows linearly, while $I_{\min} \approx 0.06\,(S-2)^2$ grows quadratically.
- **Not interchangeable:** the two numbers measure different things, an infidelity and bits per trial.
- **In common:** both vanish at $S = 2$ and grow continuously, so a nearly classical world is cheap on either route.
- **Beyond $2\sqrt2$:** class B goes past Tsirelson's bound at modest cost. A cheap superdeterministic world needs some other reason to stop at $2\sqrt2$.
- **Against a quantum world:** a quantum pair at value $S$ costs at least $2h(p_{\min}(S))$ bits between the labs, 2 at Tsirelson's bound. On that same cut a local model carries only the outcome correlation the data show, 0.399 bits at Tsirelson's bound (`NOTE_bell_trial_prices.md`, Section 3). The measurement dependence $I_{\min}$ above is a separate cost, on the cut between settings and hidden variable.

---

## 4. Where the cost sits

- **No class makes Bell correlations free.** Under the strict light-cone conditions the cost can be moved but not removed:
  - into the start's correlation (class B, settings from private data);
  - into the rule's predictive power or the start's precision (class B, settings from the common past);
  - into quantum pockets and their fidelity (class C);
  - for the dynamics itself, into readout work or a finite horizon (class D).
- **For superdeterministic emulators the cheapest place for the cost is the initial state.** The rule can stay a short local automaton (four channels, a 16-entry table). The start must instead be correlated, at $I_{\min}(S)$ bits per trial, and ordered to a precision that tightens with distance. On a thermally formed start this means $\tanh\beta J \ge 1 - O(d^{-\log_2 3})$.
- **The dynamics (class D) is the opposite.** Short descriptions exist. But either the readout is nonlocal and exponentially expensive, or the local version loses a fixed fraction per site.
- **What this predicts.** A cheap world of this kind is consistent with the tests here where coherent pockets stay small and records are macroscopic. It predicts two failures:
  - large coherent computations, through class C's $F_{\text{XEB}}$ ceiling;
  - long-range Bell tests whose settings combine many noisy cells, through class B.

  This is a conditional prediction for the toy models, not a statement about our universe.

---

## 5. Open questions

1. **Local readout for T6 (class D).** Can a local deterministic rule track T6 at a generic angle to accuracy $\varepsilon$ for $T$ steps, with a local readout and $\operatorname{polylog}(T/\varepsilon)$ bits per site? Searches say no at $N \le 12$ and depth $\le 6$, but no lower bound is proved. A proof would need to turn the per-site loss into a bound that grows with $N$.
2. **Typical start, short rule (class B).** Suppose the settings are hard functions of common-past data. Must the rule then be long, the start special, or only the computation long? F2 gives the accuracy a single evaluation needs; it does not say which resource pays.
3. **Conjecture F1.2a.** Is the decay exponent exactly $\log_2 3$ for every finite filling? It is confirmed for gaps $g \le 16$.
4. **How much of the deficit is usable.** The deficit bound is reached only if the whole deficit sits in correlations between settings and hidden variables. How much of a natural start's deficit (a Newman–Moore ground state, an inflated patch) can be spent on Bell trials is open.
5. **A natural start.** Is there a start with an $O(1)$ description that gives distance-independent violations with fair, independent settings inside one universe? Equilibrium Baxter–Wu starts do not. Zero-temperature Newman–Moore starts do, but they are fragile to settings that combine several cells.

## Sources

- **In this repository:** `NOTE_ceiling_theorem.md`, `NOTE_multipartite_ceiling.md`, `NOTE_t6_arithmetic_nogo.md`, `NOTE_telescoping_bell.md`, `PROOF_feasibility.md`.
- **Companion experiments, not included:**
  - the ledger of emulators, experiments E1–E8;
  - natural starts (Baxter–Wu, Newman–Moore, inflation);
  - the hot-start checks;
  - the Flatland lazy-cosmos stages;
  - detector records.
- **Literature:**
  - M. J. W. Hall, PRA 84, 022102 (2011);
  - J. Barrett and N. Gisin, PRL 106, 100406 (2011);
  - M. J. W. Hall and C. Branciard, "Measurement-dependence cost for Bell nonlocality: causal versus retrocausal models", arXiv:2007.11903 (2020);
  - W. van Dam, R. D. Gill and P. D. Grünwald, IEEE Trans. Inf. Theory 51 (2005);
  - M. Nagata, M. Koashi and N. Imoto, PRL 89, 260401 (2002).
