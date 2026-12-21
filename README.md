# Pricing Superdeterminism: Bell Ceilings, a Correlator Tsirelson Bound and a Falsifiable Prediction

This project asks whether our universe could be **superdeterministic**, with the Bell correlations produced by a shared past rather than by anything travelling faster than light, and what that would cost. It also asks whether the quantum pattern (the cosine law, the ceiling at 2√2) comes out naturally or has to be put in by hand. The results are machine-checked in Lean 4 where possible, with notes and scripts for the rest. Background for non-specialists is [below](#background-the-question).

## Main results, most important first

### 1. The quantum correlators can come from structure, but the coupling across the source must already have the shape of a quantum state

Ordinary local models obey Bell's limit S ≤ 2. Quantum mechanics reaches 2√2 ≈ 2.83 and no further, and its correlations follow a cosine law. A superdeterministic law with positive weights can reach any value up to the logical maximum of 4 (`NOTE_spacetime_action.md`), so why would nature stop at 2√2? For one natural family of laws there is an answer. Take an all-at-once law with positive weights that is mirror-symmetric about the source, and whose setting frequencies are flat, as observed. Then the coupling across the source decides the ceiling:

| Coupling across the source | CHSH ceiling |
|---|---|
| completely positive (a mixture of mirror-symmetric independent pairs) | 2, Bell's limit |
| reflection positive (positive semidefinite) | 2√2, Tsirelson's bound, and reached |
| non-negative only | 4 |

If rotations also act through their smallest faithful representation, the correlations are exactly the cosine. The same structure gives exactly the quantum value for every correlation inequality (CHSH and all XOR games). It does not reproduce the full quantum set. When both labs draw from the union of the two parties' settings, these laws exceed quantum mechanics and equal NPA level 1 on both inequalities tested (I₃₃₂₂: 0.366 against 0.251; CGLMP with three outcomes: 3.155 against 2.915). When both labs use the inequality's own settings, they stay at or below quantum mechanics, and CGLMP stays local (2.000). The union class is exactly the set Corr(DNN) of Sikora and Varvitsiotis (Math. Programming 162, 431 (2017); arXiv:1506.07297), who prove it lies inside NPA level 1 and leave strictness open; our two equalities are evidence on that question, not a proof. What is new here is the physical reading: these are exactly the tables of mirror-symmetric positive laws with a reflection-positive coupling and flat setting frequencies. Matching the full quantum set needs a stronger, completely positive semidefinite coupling.

So the quantum correlators do not have to be written into the law as numbers, but the coupling across the source must have the shape of a quantum state: after coarse-graining, positive semidefinite but not completely positive. Exact dynamics (all weights 0 or 1, counting measure) can produce that shape: one exact law reaches S = 82/29 ≈ 2.8276, and such laws approach 2√2 as the source grows (gap about 10⁻⁷ at 215,232 states; a finite counting law has rational S, so it can only approach the irrational 2√2). In those laws, though, nothing enforces the cap: the table was chosen to respect it, and the same construction reaches 4. For the cap to come from the law itself, the law must be reflection positive in its own weights, and an exact law of that kind is capped at 2 unless the shape sits in its initial measure at the source. Why a law would have that shape is now the main open question. For a rotation-invariant start on a rotor the candidate is sharp. The ferromagnetic XY coupling $e^{J\cos\Delta}$ ($J \ge 0$), and every coupling that factors through an intermediate state, is completely positive and stays at 2. The lowest-harmonic coupling $1 + V\cos\Delta$ is completely positive exactly for $V \le \tfrac12$ (on $N$ angles, $V \le 1/(2\cos^2(\pi/N))$), exceeds 2 for $V > 1/\sqrt2$ and reaches $2\sqrt2$ at $V = 1$. It needs a Boltzmann weight with no harmonic above the first, which the local interactions, maximum-entropy measures and Markov transport examined here do not give. Classical wave intensities do have only the first harmonic, but two separately recorded intensities give at most $V = \tfrac12$, which is completely positive (the 50% classical visibility bound of two-photon interference). $V = 1$ needs one field to pass both analysers, so that one record reads what the other prepared. Over every readout this coupling gives $S \le \max(2, 2\sqrt2\,V)$, so $S > 2$ needs $V > 1/\sqrt2$ (the 70.7% Bell threshold). Nor do simple exact laws produce the shape on their own. In 90 000 random nearest-neighbour chain laws with a 0/1 crossing (up to 8 states and 8 sites), every positive semidefinite coupling is certified completely positive, and none is positive semidefinite but not completely positive. The quantum shape is non-generic, so the start or the law has to be chosen to get it.

**Status.** Lean for the 2√2 ceiling (`reflection_positive_chsh_le`) and for the first row (`chsh_le_all_pairs`); computed for reaching each ceiling, for the I₃₃₂₂ and CGLMP values (`beyond_correlators.py`) for the exact laws (`exact_laws.py`); Lean for one direction of the rotor threshold on $N$ angles (`rotor_cp_le_threshold`), on paper for the rest and for the readout bound and the classical-wave bound, with exact and numerical checks (`rotor_kernels.py`, `wave_intensity.py`); computed, with exact certificates for every class, for the chain-law ensemble (`rule_ensemble.py`); on paper for the cosine and for exact laws that are reflection positive in their own weights; the completely positive semidefinite case is Sikora and Varvitsiotis's Theorem 3.7. Details: `notes/NOTE_reflection_positivity.md`.

### 2. A falsifiable prediction

> In a loophole-free Bell test where both labs draw uniformly from the same four angles, with a maximally entangled pair of the Φ⁺ type in every trial (perfectly correlated at equal angles; a singlet works with one lab's outcomes relabelled), quantum mechanics predicts the two labs' settings are statistically independent. Symmetric positive superdeterministic laws, with settings sampled by the global measure, predict they fail that independence test through excess coincidences. The fraction of trials in which both labs choose the same angle exceeds the product of the measured marginals by at least 0.28% at S ≈ 2.4 and 1.38% at Tsirelson's bound, provided the marginals are within 0.1% of uniform. The setting-pair frequencies also differ by at least 2.2% and 9.2% max to min. All bounds are certified in exact arithmetic. About 10⁶ trials resolve the S ≈ 2.4 case. No current experiment combines loophole-free operation, S ≳ 2.4 and that trial count.

**What a null result would mean.** A null result rules out only this completely positive (symmetric positive) class. The reflection-positive laws of result 1 keep their setting frequencies flat and are invisible to the test.

**In plain terms.** The laws in question fix the whole history at once with ordinary positive probabilities, treat the two labs alike, and let the same probability rule decide how often each setting is chosen. To beat Bell's limit such a law must make some setting pairs more frequent than others, and every such law makes the two labs choose the same angle slightly too often. A law that tried to hide the excess would have to make each lab's own choices uneven, and the experiment measures those too. Quantum mechanics predicts no excess, so the test tells the two apart. "Treat the two labs alike" has a precise physical form: the law is mirror-symmetric about a plane between the labs, and once the state on that plane is fixed, the two sides are independent. The excess also survives if the two labs' weights differ by up to about 20% at S ≈ 2.4. Laws that differ by more, forward-in-time laws, and the reflection-positive laws of result 1 are outside its reach (see *What it cannot test* in the proposal).

**Status.** The class is an assumption. The bounds are dual certificates of semidefinite programs, checked in exact rational arithmetic (`verification/spacetime_action/allpairs_certificate.py`). A weaker analytic form, $S \le 2 + 4\delta(\Delta Z)$, is in Lean (`chsh_le_all_pairs`). Design, trial counts and scope: `notes/PROPOSAL_common_angle_bell_test.md`; derivation: `notes/NOTE_bell_experiments.md`, Section 3.

### 3. Where superdeterminism's costs sit, and what experiments already rule out

Costs are counted in **bits** of correlation (mutual information): roughly, how many yes/no answers' worth of information two things share.

| Result | Status |
|---|---|
| **The correlation itself is cheap.** At S = 2√2 the hidden state needs only about 0.046 bits of correlation with the settings per trial, or 0.080 bits if the two settings come from separate sources. A start one bit below maximum entropy pays for about 20 such trials, and the early universe was very far below maximum entropy. | Lean (0.046, and the budget); published (0.080, Hall and Branciard) |
| **Compared like for like, quantum mechanics is the expensive option.** Across the same divide, between the two labs, an entangled pair at S = 2√2 carries 2 bits, while a local superdeterministic model needs only the 0.399 bits that the outcomes visibly share: 4–5 times less over the whole range of S. | Lean (both prices at 2√2); numerical (the local minimum at other S) |
| **Exactness is required.** Any small error per step along the path that carries the correlation compounds with distance, so the error a law can tolerate shrinks in proportion to the distance. Cosmic Bell tests then require the law to be essentially exact. Exact laws, such as reversible (permutation) cellular automata, meet this for free. | Numerical + on paper (`NOTE_spacetime_action.md`) |
| **A shared past isn't enough by itself.** In chaotic reversible toy universes, correlation from a shared past survives in conserved quantities, like total energy, but disappears within a few steps from microscopic variables, the kind a Bell test uses. What survives is set once by the start, not renewed for each trial. A working superdeterministic start tolerates only O(1) errors in its entire backward light cone. | Numerical (`NOTE_scrambling_and_emitters.md`) |
| **Existing experiments already constrain some laws.** One recent test combined eight independent random sources into each setting (Storz et al., Nature 2023). A law that predicts each source with independent errors must then get each one right at least 83% of the time; combining more sources would push this towards 100%. | Lean (the bound) + published data (`NOTE_bell_experiments.md`) |
| **Complicated settings cost computation, for some kinds of law.** If each setting is computed from many independent random sources, a forward-in-time superdeterministic law must in effect predict that computation. All-at-once laws can avoid this, at the price of exactness. | Lean (core reduction) + on paper (`NOTE_spacetime_action.md`, `PROOF_feasibility.md`) |
| **Entanglement ceilings.** Exact limits on how much Bell violation a quantum state can produce, given how entangled it is, for two particles (CHSH) and for many (MABK, Svetlichny). They hold in any dimension, and give entanglement certificates that don't require trusting the measuring devices. | Lean |
| **No exact classical shortcut for a simple quantum automaton.** For every rational gate cosine, the one-step matrix of the free T6 quantum cellular automaton has no finite order and is similar to no integer matrix (in particular no permutation), even with ancillas. So no exact classical bijection reproduces it: a classical emulation is approximate, or moves the cost into readout work or a finite horizon. | Lean (Part 1 and the ancilla form); on paper (Part 2) (`NOTE_t6_arithmetic_nogo.md`) |

## What we have *not* shown

- We haven't ruled out superdeterminism. Exact all-at-once models remain very hard to distinguish from quantum mechanics experimentally, and any version can retreat to "the starting state already encoded everything". What we can do is put a price on that retreat.
- The quantum correlators do not have to be written into the law as numbers, but the coupling across the source must have the right shape, and for the law itself to enforce the cap, that shape must come from its own weights (`NOTE_reflection_positivity.md`). We have not explained why a law would have that shape: correlations across the source that are positive semidefinite but not completely positive, or, for the full quantum set, completely positive semidefinite. That is now the main open problem, and it is the question a superdeterministic theory would have to answer.
- The prediction (result 2) covers a single class of law: positive all-at-once laws that are mirror-symmetric through a plane of sites between the labs (more generally, whose coupling across the mirror is completely positive), or within about 20% of that (`NOTE_bell_experiments.md`, Section 3). Laws whose two labs differ by more, mirror laws whose coupling across the mirror is not completely positive (`NOTE_reflection_positivity.md`), laws whose settings are fixed from outside rather than sampled by the law's own measure, and forward-in-time laws all escape it (`PROPOSAL_common_angle_bell_test.md`). An exclusion plot, in the style of tests of collapse models, shows which classes existing experiments already rule out (`NOTE_bell_experiments.md`). For forward-in-time laws the test that would cut further is settings that combine many independent sources, or combine them nonlinearly, which no experiment has done; every multi-source test so far combines its sources by XOR.

## Background: the question

Two particles prepared together are sent to two distant labs. In each lab an experimenter chooses one of two measurements (the *setting*) and records an outcome of +1 or −1. Bell's theorem says: if the outcomes were fixed by some ordinary instructions the particles carry with them (the *hidden state*), and the settings were chosen independently of those instructions, then a particular combination of the correlations, the CHSH value **S**, could never exceed 2. Quantum mechanics predicts values up to 2√2 ≈ 2.83, and experiments find them. These include "loophole-free" tests and "cosmic" tests whose settings were chosen by the colour of quasar light emitted billions of years ago.

So one of Bell's assumptions must fail. The usual choice is to give up locality, or the idea that a measurement has a single definite outcome. Another option is to give up *statistical independence*: the assumption that the settings are uncorrelated with the hidden state. Strictly, no two physical systems are exactly independent, since everything shares a past. **Superdeterminism** is the view that this shared past is what produces the Bell correlations, with nothing travelling faster than light. Most physicists reject it, often because it seems to need an implausible "conspiracy". Few have tried to work out what such a conspiracy would actually cost.

This project treats superdeterminism as a live hypothesis and asks concretely: **could our universe be superdeterministic, and if so, what would that cost**, in the starting state, in the laws of motion, and in correlation? And does the specific quantum pattern (the cosine law, the 2√2 ceiling) come out naturally, or does it have to be put in by hand? "Cheap", "expensive" and "impossible" are all acceptable answers.

### How we approach it

- **Prove bounds**, and check them in Lean 4, a proof assistant that verifies every step mechanically, so the results don't depend on trusting us.
- **Simulate toy universes**: grid worlds with simple local update rules (cellular automata), and "all-at-once" models that fix a whole history at once rather than step by step, as retrocausal proposals do. They show what a superdeterministic rule or starting state actually has to look like.
- **Compare against real experiments**, to find which kinds of superdeterministic law are already ruled out and which new test would cut into what is left.

### Why it matters

The debate over superdeterminism has mostly been philosophical. This project turns it into numbers: how much correlation, how much exactness, how much computation, and where those costs become testable. Whatever the outcome (a cheap and viable picture, an expensive but consistent one, or a ruled-out one), it replaces an intuition with a measurement.

**How the results fit together.**
Every result here prices the same thing: what a world must spend to show quantum correlations. The unit is the **entropy deficit** of the start, $\log|\Omega| - H$. Reversible dynamics conserve it and noise only spends it (`CorrelationBudget.lean`). Each kind of world has its own price list:
- **Quantum worlds pay in entanglement.** The CHSH and GME ceilings say how much. A pure pair at CHSH value $S$ carries at least $2h(p_{\min}(S))$ bits of mutual information (Lean, any dimension). An $n$-party state at the MABK or Svetlichny maximum carries $n$ bits.
- **Local and superdeterministic worlds pay on two cuts.**
  - *Between the labs*, they must carry the outcome correlation the data show: 0.399 bits at Tsirelson's bound, against the quantum pair's 2 (Lean: `same_cut_price`, `tsirelson_same_cut_price`). That is 4–5× less across the CHSH range, and 3–10× less for GHZ statistics at the multipartite maximum.
  - *Between settings and hidden variable*, a superdeterministic model also needs measurement dependence, priced by a rate–distortion function (Hall and Branciard's $I_R$ for CHSH): 0.046 bits at Tsirelson's bound.
  - Their real costs lie elsewhere: a start ordered to a precision that tightens with distance, and fragile.
- **Local worlds with independent settings** cannot pay at any price (Bell's theorem).
- **Deterministic dynamics** cannot run the quantum price list exactly. The T6 no-go rules out finite-order dynamics, so a classical bijection reproduces the automaton only approximately, with the cost moved into readout work or a finite horizon.

`NOTE_emulators.md` gives the definitions, and `NOTE_bell_trial_prices.md` gives the price tables.

## Formal results and where they live

Machine-checked Lean 4 formalizations, self-contained mathematical notes, and Python verification scripts for a series of exact results on:

1. **Reflection Positivity Gives Tsirelson's Bound for the Correlators of Mirror-Symmetric Positive Laws** (`NOTE_reflection_positivity.md`, `ReflectionPositivity.lean`, `crossing_cones.py`)
2. **A Falsifiable Prediction: Excess Setting Coincidences in a Common-Angle Bell Test** (`PROPOSAL_common_angle_bell_test.md`, `NOTE_bell_experiments.md`, `MeasurementDependence.lean`, `allpairs_certificate.py`)
3. **The Measurement Dependence of Bell Trials Is Bounded by the Entropy Deficit of the Start** (`NOTE_emulators.md`, `CorrelationBudget.lean`)
4. **Bell Trials Priced in One Currency: Quantum Versus Superdeterministic Worlds** (`NOTE_bell_trial_prices.md`, `EntanglementPrice.lean`)
5. **Tight Device-Independent CHSH–Geometric-Entanglement Ceiling** (`NOTE_ceiling_theorem.md`, `CHSHCeiling.lean`, `JordanLemma.lean`, `TwoQubitSchmidt.lean`, `QuantumStrategyCHSH.lean`)
6. **Exact $n$-Party Genuine Multipartite Entanglement (GME) Ceilings for MABK and Svetlichny Inequalities** (`NOTE_multipartite_ceiling.md`, `CHSHCeiling.lean`, `QuantumStrategyCHSH.lean`)
7. **Fixed-Angle $n \ge 3$ Fully-Separable Mermin Ceilings & $r$-Pocket Reduction** (`NOTE_multipartite_ceiling.md`, `FixedAngleMermin.lean`)
8. **Arithmetic No-Go for Exact Determinism in the Free T6 Quantum Cellular Automaton** (`NOTE_t6_arithmetic_nogo.md`, `T6ArithmeticNoGo.lean`)

---

## Formalization Scope & Theorem Hypotheses

All 20 Lean 4 modules (138 audited theorems) compile with **zero `sorry`s** and **zero custom axioms** (verified via `#print axioms`: only `propext`, `Classical.choice`, and `Quot.sound`).

- **T6 Arithmetic No-Go (`T6ArithmeticNoGo.lean`)** is formalized **end-to-end from the explicit brickwork matrix to basis-independent non-determinism**: `G_even`, `G_odd`, and `W = G_odd * G_even` are defined as explicit `Matrix (Fin (N + 1)) (Fin (N + 1)) R`, we prove `Matrix.trace (W N c s) = T₁ N c` and `Matrix.trace (W N c s * W N c s) = T₂ N c` for all `N ≥ 2` and `c² + s² = 1`, and we deduce via similarity invariance of trace that `W` is not similar over `ℝ` (`t6_no_integer_similarity`) or `ℂ` (`t6_no_complex_integer_similarity`) to any integer-entry matrix (in particular, no permutation or signed-permutation matrix). `T6FiniteOrder.lean` extends this to ancillas and dilations: no power `W^m` (`m ≥ 1`) is the identity (`t6_no_finite_order`, `t6_no_finite_order_real`; eigenvalues would be roots of unity, making the rational traces algebraic integers), and `W` is not the restriction of any finite-order matrix of any size, such as a permutation or signed permutation with ancillas, to an isometrically embedded invariant subspace (`t6_no_finite_order_dilation`). A global phase is covered too: `W^m ≠ λ·1` for every `‖λ‖ = 1` (`t6_no_phase_finite_order`; `W` is real, so `λ` would be `±1`), so `W` is not the restriction of `e^{iα}` times a permutation or signed permutation, for any `α` (`t6_no_phase_dilation`). That a unitary compression of a unitary forces invariance remains on paper.
- **Arbitrary-Dimension Bipartite CHSH Ceiling (`JordanLemma.lean`, `TwoQubitSchmidt.lean`, `CHSHCeiling.lean`, `QuantumStrategyCHSH.lean`)** is formalized **end-to-end for pure states and general finite-dimensional POVM strategies**: we prove Jordan's lemma for pairs of Hermitian involutions from Mathlib's spectral theorem (`jordan_lemma`), explicit 2×2 Schmidt decomposition and finite-matrix two-qubit CHSH (`two_qubit_matrix_chsh_bound`), the cone-projection + block-Jensen lift to arbitrary finite dimensions `dA, dB` (`arbitrary_dim_involution_chsh_bound`), spectral convex-hull reduction from Hermitian contractions to involutions (`hermitian_contraction_convex_hull`, `arbitrary_dim_contraction_chsh_bound`), and the Born-rule POVM `QuantumStrategy` ceiling and `E_G` lower bound (`quantum_strategy_chsh_ceiling`, `quantum_strategy_EG_lower_bound`) with **no Bloch, Schmidt, Jordan, or block-diagonal hypotheses**. Mixed states are formalized in `MixedStateCHSH.lean` for a density matrix `ρ` with overlap `⟨u ⊗ v| ρ |u ⊗ v⟩ ≥ 1 - p` to a pure product state (`mixed_contraction_chsh_bound`): diagonalize `ρ` with Mathlib's spectral theorem, apply the pure-state ceiling to each eigenvector, and combine with Jensen (`mixed_lift`). The convex-roof form is formalized for any decomposition `ρ = ∑ₖ rₖ |wₖ⟩⟨wₖ|` with a product state per component (`ensemble_contraction_chsh_bound`); minimizing over decompositions gives the bound in terms of the convex-roof `E_G`. Fidelity to a *mixed* product state `σ_A ⊗ σ_B` needs Uhlmann's theorem and remains on paper in `notes/NOTE_ceiling_theorem.md`.
- **Multipartite GME & Fixed-Angle Mermin (`CHSHCeiling.lean`, `QuantumStrategyCHSH.lean`, `FixedAngleMermin.lean`)**: `mabk_matrix_gme_ceiling` (`n ≥ 2`) and `svetlichny_matrix_gme_ceiling` (`n ≥ 3`) discharge the `hchsh` hypothesis directly via `arbitrary_dim_contraction_chsh_bound` for any finite-dimensional bipartition contractions `U₀, U₁, V₀, V₁` with eigenvalues in `[-1, 1]`. `MultipartiteMABK.lean` builds the explicit `n`-party MABK/Svetlichny operators on Kronecker products from the recursion, proves `‖K_m‖ ≤ 2^((m-1)/2)` by induction (`mabk_norm_bound`), and makes the GME ceilings end-to-end for pure states (`kronecker_mabk_gme_ceiling`, `kronecker_svetlichny_gme_ceiling`, `n ≥ 3` and `|S| ≥ 2` for Svetlichny), for bipartitions that split the party order (`gS.append gT`). The mixed-state versions with a pure product reference state are formalized (`mixed_kronecker_mabk_gme_ceiling`, `mixed_kronecker_svetlichny_gme_ceiling`); components of `ρ` with infidelity above `1/2` are bounded by the operator norm. What remains on paper (in `notes/`) is: (a) fidelity to a mixed biseparable state (Uhlmann), (b) bipartitions that do not split the party order (they follow from the permutation symmetry of the operators), and (c) the GHZ-basis operator reduction for `FixedAngleMermin.lean`.

- **Correlation budget and entropy deficit (`CorrelationBudget.lean`)**: Shannon entropy of finite distributions from Mathlib's `negMulLog`, Gibbs' inequality (`gibbs`), invariance under bijections and monotonicity under doubly stochastic maps (`entropy_comp_equiv`, `entropy_le_bistochastic`), growth of the deficit under an injective map into a larger space (`deficit_embed`), and conditional subadditivity (`entropy_add_le`). The main theorem `sum_mutualInfo_le_deficit` bounds the total mutual information between the setting blocks of `M` Bell trials and the rest of the world by the entropy deficit `log |Ω| - H(p)`; `bell_trials_le_deficit` turns a per-trial requirement `c` into `M · c ≤ deficit`. A reversible rule conserves the deficit (`deficit_comp_equiv`). For CHSH the per-trial value is formalized too (`SuperdeterministicPrice.lean`), so `chsh_trials_le_deficit` is unconditional; see `notes/NOTE_emulators.md`.

- **Rotor threshold (`RotorThreshold.lean`)**: `rotor_cp_le_threshold` proves that for every $N \ge 3$ and $0 \le V \le 1/(2\cos^2(\pi/N))$ the matrix $1 + V\cos(2\pi(i - i')/N)$ is a sum of $N + 1$ rank-one matrices $w w^{\mathsf T}$ with $w \ge 0$ on the $N$ angles, via the explicit factors $2\sin(\pi d/N)\sin(\pi(d - 1)/N)$, $d = i - j$. The converse (not completely positive above the threshold) is on paper.

- **Entanglement price of a CHSH violation (`EntanglementPrice.lean`)**: for a normalized pure state in any finite dimension and Hermitian contractions, `chshCeil q < |CHSH|` with `0 ≤ q ≤ 1/2` forces the entanglement entropy of `ρ_A = ψψᴴ` to be at least the binary entropy `h(q)` (`entanglement_entropy_price`). The proof shows every positive eigenvalue of `ρ_A` is a product overlap (`eigenvalue_eq_overlap`), applies the CHSH ceiling, and uses a Shannon lemma (`binEntropy_le_entropy`: weights at most `t ∈ [1/2, 1]` give entropy at least `h(t)`). The quantum conservation law (total correlation at most `log D - S(ρ)`) needs von Neumann subadditivity and remains on paper.

- **Superdeterministic price of a CHSH trial (`SuperdeterministicPrice.lean`)**: every local deterministic strategy loses at one or more of the four setting pairs (`exists_loss`), so `S ≤ 4(1 − 2D)` with `D` the weight of the losing pairs (`chshValue_le`). Fano's inequality, proved from Gibbs, gives `H(Z | W) ≤ h(D) + (1 − D) log 3` (`fano_loss`), and the monotonicity of Mathlib's `qaryEntropy` finishes the bound (`fano_bound_mono`). Together: `I(Z; W) ≥ log 4 − h((4 − S)/8) − (1 − (4 − S)/8) log 3`, Hall and Branciard's `I_R(S)` (`trial_price`). Combined with the deficit bound: `M · I_R(S) ≤ log |Ω| − H(p)` for `M` CHSH trials with uniform settings whose outcomes read only their own settings and the rest of the world (`chsh_trials_le_deficit`). For a start uniform on a macrostate `Γ ⊆ Ω` (the Boltzmann form of a low-entropy start) the deficit is `log |Ω| − log |Γ|` (`deficit_uniformOn`), so `M · I_R(S) ≤ log(|Ω| / |Γ|)` (`chsh_trials_le_macrostate`; GHZ: `ghz_trials_le_macrostate`).

- **Price of any Bell game (`GamePrice.lean`)**: for a game with settings uniform on `α`, a `{0,1}` win indicator per local deterministic strategy, and local win fraction at most `p_loc`, Gibbs gives `I(X; W) ≥ t·p_win − log(p_loc eᵗ + 1 − p_loc)` for every `t ≥ 0` (`game_price_chernoff`). Hence `I ≥ D(p_win ‖ p_loc)` (`game_price_kl`), and `I ≥ log(1/p_loc)` for perfect play (`game_price_perfect`), with world versions bounded by the entropy deficit. This is the lower bound of Theorem 4.1 in `notes/NOTE_mixed_quantum_price.md`. As an instance, every local deterministic strategy loses one of the four GHZ inputs (`ghz_loses_one`), so `M` perfect three-party GHZ trials need a deficit of at least `M · log(4/3)` (`ghz_trials_le_deficit`), 0.415 bits per trial. The bound is attained whenever the strategies form a balanced cover, each winning a fraction `p_loc` of the settings and each setting won by a fraction `p_loc` of them (`game_price_attained`); for CHSH, four strategies that each lose at a different pair give one, so `D((4+S)/8 ‖ 3/4) = I_R(S)` is the exact minimum (`chsh_price_attained`).

- **Local entropy price of a mixed-state violation (`MixedMarginalPrice.lean`)**: for a mixed state in any finite dimension and Hermitian contractions, `|CHSH| ≤ chshCeil(1 − λ_max(ρ_A))` (`mixed_eigen_ceiling`; `mixed_local_ceiling` gives `chshCeil(1 − ⟨u|ρ_A|u⟩)` for any unit `u`, and the top eigenvector is the best choice). Since `chshCeil` is constant at `2√2` on `[1/2, 1]`, this is a purity bound: it constrains `S` only when `ρ_A` has an eigenvalue above `1/2`, and says nothing when `ρ_A` is maximally mixed. So a CHSH value above `chshCeil q` caps every eigenvalue of `ρ_A` at `1 − q` and forces `h(q) ≤ S(ρ_A)` (`mixed_marginal_entropy_price`; Theorem 3.1 of `notes/NOTE_mixed_quantum_price.md`). The proof diagonalizes `ρ`, gives each eigenvector its own product state `u ⊗ vₖ` (`exists_prod_overlap`), applies the pure ceiling, and uses Jensen.

- **Counting the configurations of one world (`AdaptiveCount.lean`)**: take `Ω = W × X^M`, with win indicators that read the register and the settings up to their own trial (`Causal`), each trial winning on at most a fraction `p_loc` of its own setting values given the rest (`LocalFrac`). The configurations whose trials win at a rate of at least `q` then number at most `|Ω|·exp(−M·D(q ‖ p_loc))` (`world_count_le`, from the exponential-moment induction `sum_prod_adaptive_le`). So `M·D ≤ log|Ω| − log|E|` (`world_count_log`), and a macrostate of such configurations has deficit at least `M·D` (`world_macrostate_le`). CHSH and GHZ trials whose outcomes read earlier settings (the memory loophole) are instances (`chsh_memory_count_le`, `ghz_memory_count_le`); for CHSH, `D(p_win ‖ 3/4) = I_R(S)`. Theorem 5.1(1) of `notes/NOTE_mixed_quantum_price.md`.

- **Settings computed by a function (`ComplicatedSettings.lean`)**: the far setting is a balanced function `Y = h(ȳ)` of an input `ȳ` uniform and independent of the hidden value, the far outcome reads `ȳ` only through `Y`, and the near outcome may read `ȳ` in any way. Then some hidden value, near setting and sign `σ` give `(S − 2)/2 ≤ avg σ·A_x(ȳ)·(−1)^{h(ȳ)}` (`circuit_reduction`). With `±1` outcomes, `σ·A_x` agrees with `(−1)^h` on at least `1/2 + (S − 2)/4` of the inputs (`circuit_agreement`): 70.7% at Tsirelson's bound. So whatever computes the near outcome computes `h` with that accuracy. Theorem F2.2(1) of `notes/PROOF_feasibility.md`. If `h` is the XOR of `K` source bits and the near outcome sees each source through a private noisy channel with bias `βᵢ`, then `S ≤ 2 + 2∏βᵢ` (`noisy_access_chsh_le`, by the piling-up lemma; F2.2(3)). When both outcomes read the other side's sources this way, `S ≤ 2 + 2 max(∏βᴬ, ∏βᴮ)` (`two_sided_noisy_access_le`): each side's averaged outcome lies in the diamond `|u| + |v| ≤ 1` (`diamond_chsh_le`).

- **Measurement dependence, distance form (`MeasurementDependence.lean`)**: with `P(w, x, y)` the joint law of the hidden value and the settings, every local deterministic strategy losing at one or more setting pairs gives `S ≤ 4 − 8 Σ_w min_{x,y} P(w, x, y)` (`chsh_le_min_pair`); if each pair keeps probability at least `l` given every hidden value, `S ≤ 4 − 8l` (`chsh_le_mdl`), so `S = 2√2` needs `l ≤ (2 − √2)/4`, the threshold for measurement-dependent locality (Pütz et al., arXiv:1407.5634). If only `x` depends on the hidden value, `S ≤ 2 + 2 Σ_w |P(w, x=0) − P(w, x=1)|` (`chsh_le_one_sided`); if the settings are independent given it, with biases `βₓ, β_y`, `S ≤ 2 + 2E[|βₓ| + |β_y| − |βₓ||β_y|]` (`chsh_le_product`). All three are attained (`verification/emulators/measurement_dependence_check.py`). This is the distance counterpart of the information price in `SuperdeterministicPrice.lean`. For positive all-at-once laws with the same weights at both labs, if the normaliser `Z(u, v) = ⟨f_u, f_v⟩` lies in `[1 − ΔZ, 1]` on every pair of settings, including equal ones, then `S ≤ 2 + 4δ(ΔZ)` with `δ = (√(2ΔZ) + ΔZ)/(1 − ΔZ)` (`chsh_le_all_pairs`): Tsirelson's bound needs `ΔZ ≥ 1.73%`.

- **The local price on the lab cut (`SameCutPrice.lean`)**: local maps on each side of a cut cannot raise the mutual information across it (`cutInfo_pushCut_le`, data processing via Gibbs). With independent settings and a no-signalling table, `I(X a : Y b) = Σ π(x)π(y) I(a:b | x, y)` (`cutInfo_labJoint`, by the chain rule). So every local model `a = f_A(X, W_A)`, `b = f_B(Y, W_B)` that reproduces the table carries at least that much across the cut between the labs (`same_cut_price`); `W_A = a`, `W_B = b` attains it, and it is at most `log |A|`, one bit for binary outcomes (`condInfo_le_log_card`). The isotropic table at CHSH value `S = 4c` (`isoTable_chsh`) costs `log 2 − h(1/2 + S/8)` (`isotropic_same_cut_price`): 0.399 bits at Tsirelson's bound (`tsirelson_same_cut_price`), against 2 bits for a pure pair.
- **Reflection positivity and Tsirelson's bound (`ReflectionPositivity.lean`)**: for a mirror-symmetric positive law with the same lab weights on both sides (`|G x| ≤ F x`) and a symmetric, entrywise non-negative, positive semidefinite crossing kernel `K`, flat setting frequencies `⟨F x, K F y⟩ = 1` give `|S| ≤ 2√2` (`reflection_positive_chsh_le`). The core is Tsirelson's sum of squares for a positive semidefinite form (`chsh_le_of_posSemidef`), with `|g| ≤ f ⇒ ⟨g, K g⟩ ≤ ⟨f, K f⟩` (`crossForm_le_of_abs_le`) and a bridge to Mathlib's `Matrix.PosSemidef` (`crossForm_nonneg_of_posSemidef`).

| Lean Theorem | Formalized Statement | Key Hypotheses |
| :--- | :--- | :--- |
| `T6.t6_trace_W`, `T6.t6_trace_W_sq` | `Tr(W) = T₁(N,c)` and `Tr(W²) = T₂(N,c)` for explicit `W = G_odd * G_even` | `2 ≤ N`, `c² + s² = 1` over any `CommRing R` |
| `T6.t6_matrix_rational_nogo` | `Tr(W)` and `Tr(W²)` cannot both be integers | `2 ≤ N`, `c : ℚ ∈ (-1, 1) \ {0}`, `c² + s² = 1` |
| `T6.t6_no_integer_similarity`, `t6_no_complex_integer_similarity` | `W` is not similar (over `ℝ` or `ℂ`) to any integer-entry matrix | `2 ≤ N`, `c : ℚ ∈ (-1, 1) \ {0}`, `c² + s² = 1` |
| `T6.t6_no_finite_order`, `t6_no_finite_order_real` | No power `W^m` (`m ≥ 1`) equals `1` (over `ℂ` and `ℝ`) | `2 ≤ N`, `c : ℚ ∈ (-1, 1) \ {0}`, `c² + s² = 1`, `0 < m` |
| `T6.pow_eq_one_of_isometric_intertwining`, `t6_no_finite_order_dilation` | `P V = V W`, `Vᴴ V = 1`, `P^m = 1` ⇒ `W^m = 1`; so no finite-order `P` of any size restricts to the T6 `W` | Isometry `V : k × (N+1)`, any finite index type `k` |
| `T6.t6_no_phase_finite_order`, `t6_no_phase_dilation` | `W^m ≠ λ·1` for `‖λ‖ = 1`; no `P` with `P^m = λ·1` (e.g. `e^{iα}` × signed permutation) restricts to `W` | `2 ≤ N`, `c : ℚ ∈ (-1, 1) \ {0}`, real `s`, `c² + s² = 1` |
| `T6.t6_conjugate_N_bound`, `T6.t6_sqrt2_minus_1_unique` | `N ≤ (‖c̃‖ + 1)/(‖c̃‖ - 1)`; `N = 2` unique for `c = √2 - 1` | `1 ≤ N`, `1 < ‖c̃‖`, `‖T₁ N c̃‖ ≤ N + 1` |
| `Jordan.jordan_lemma`, `JordanDecomp.parseval` | Orthogonal 1D/2D block decomposition for pairs of Hermitian involutions | Finite-dim `InnerProductSpace ℂ E`, `A₀, A₁` symmetric with `A₀² = A₁² = id` |
| `TwoQubit.schmidt_two_qubit`, `two_qubit_matrix_chsh_bound` | Explicit 2×2 Schmidt SVD & finite-matrix two-qubit CHSH ceiling | Normalized `M ∈ M₂(ℂ)`, traceless Hermitian involutions `A₀,A₁,B₀,B₁`, unit `u ⊗ v` |
| `Strategy.arbitrary_dim_involution_chsh_bound` | `\|chshExpect ψ A₀ A₁ B₀ B₁\| ≤ chshCeil p` in any `ℂ^{dA} ⊗ ℂ^{dB}` | Normalized `ψ`, Hermitian involutions `A₀,A₁,B₀,B₁`, unit `u ⊗ v` with overlap `≥ 1 - p` |
| `Strategy.hermitian_contraction_convex_hull`, `arbitrary_dim_contraction_chsh_bound` | Contraction convex hull of involutions & CHSH ceiling for contractions | Hermitian matrices with eigenvalues in `[-1, 1]` |
| `Strategy.QuantumStrategy.quantum_strategy_chsh_ceiling`, `*_EG_lower_bound` | Born-rule CHSH ceiling & `E_G` lower bound for finite-dim POVM strategies | `S : QuantumStrategy dA dB` (PSD `E, F` summing to `1`), unit `u ⊗ v` with overlap `≥ 1 - p` |
| `Strategy.mabk_matrix_gme_ceiling`, `svetlichny_matrix_gme_ceiling` | Matrix-level `M_n` (`n ≥ 2`) and `S_n` (`n ≥ 3`) GME ceilings (no `hchsh`) | Normalized `ψ` across bipartition `dS × dT`, Hermitian contractions `U₀,U₁,V₀,V₁`, overlap `≥ 1 - p` |
| `Multipartite.mabk_norm_bound`, `mabk_rescaled_contractions` | Explicit Kronecker-product `K_m, K'_m` have eigenvalues in `[-2^((m-1)/2), 2^((m-1)/2)]` | Every party's `A, A'` Hermitian involutions in any finite dimension |
| `Multipartite.kronecker_mabk_gme_ceiling`, `kronecker_svetlichny_gme_ceiling` | End-to-end `\|⟨M_n⟩\| ≤ 2^(n/2)√(1+4p(1-p))` and `\|⟨S_n⟩\| ≤ 2^((n+1)/2)√(1+4p(1-p))` | Normalized `ψ` on `gS.append gT`, unit `u ⊗ v` across the split with overlap `≥ 1 - p`; `2 ≤ \|gS\|` for Svetlichny |
| `Mixed.mixed_lift` | If every unit `ψ` has `\|Re⟨ψ\|M\|ψ⟩\| ≤ c·chshCeil(1 - \|⟨w,ψ⟩\|²)`, then `\|Re Tr(ρM)\| ≤ c·chshCeil p` | `ρ` PSD with `Tr ρ = 1`, unit `w`, `⟨w\|ρ\|w⟩ ≥ 1 - p`, `0 ≤ c` |
| `Mixed.mixed_contraction_chsh_bound` | Mixed-state CHSH ceiling `\|Tr(ρ·CHSH)\| ≤ chshCeil p` in any `ℂ^{dA} ⊗ ℂ^{dB}` | `ρ` PSD, `Tr ρ = 1`, Hermitian contractions, unit `u ⊗ v` with `⟨u⊗v\|ρ\|u⊗v⟩ ≥ 1 - p` |
| `Mixed.ensemble_contraction_chsh_bound` | Convex-roof form: `\|Tr(ρ·CHSH)\| ≤ chshCeil(∑ rₖ pₖ)` for any ensemble | `ρ = ∑ rₖ \|wₖ⟩⟨wₖ\|`, unit `wₖ`, product states `uₖ ⊗ vₖ` with overlap `≥ 1 - pₖ` |
| `Mixed.mixed_kronecker_mabk_gme_ceiling`, `mixed_kronecker_svetlichny_gme_ceiling` | Mixed-state `M_n` and `S_n` GME ceilings `(√(2^n)/2)·chshCeil p`, `(√(2^(n+1))/2)·chshCeil p` | `ρ` PSD, `Tr ρ = 1` on `gS.append gT`, unit `u ⊗ v` across the split; `2 ≤ \|gS\|` for Svetlichny |
| `CHSH.two_qubit_chsh_bound`, `two_qubit_chsh_tight` | `\|a₀·T(b₀+b₁) + a₁·T(b₀-b₁)\| ≤ chshCeil p` and tightness | `0 ≤ p ≤ 1/2`, Bloch vectors `‖aᵢ‖ ≤ 1`, `‖bⱼ‖ = 1` |
| `CHSH.cone_projection_le_residual` | `‖v‖² - \|⟨u,v⟩\|²/‖u‖² ≤ ‖v - u‖²` in any complex inner product space | `v, u : E` (`InnerProductSpace ℂ E`) |
| `CHSH.chsh_arbitrary_dim_lift`, `chsh_mixed_state_lift` | `\|∑ Sᵢ\| ≤ chshCeil p` via `chshCeil_jensen` | `∑ wᵢ = 1`, `∑ wᵢ qᵢ ≤ p`, block bounds `\|Sᵢ\| ≤ wᵢ chshCeil(qᵢ)` |
| `CHSH.contraction_convex_hull_involutions` | Every `λ ∈ [-1, 1]^d` is a finite convex combination of `{-1, +1}^d` | `∀ i, -1 ≤ lam i ≤ 1` |
| `CHSH.mabk_bipartition_chsh`, `svetlichny_bipartition_chsh` | Exact Collins et al. (2002) rescaled CHSH identities in any `ℝ`-algebra | `1 ≤ m, 1 ≤ r` (MABK); `2 ≤ m, 1 ≤ r` (Svetlichny) |
| `CHSH.mabk_r_pocket_scale`, `mabk_r_pocket_cap` | `∏ √(2^(mₐ-1)) = √(2^(n-r))` and Werner–Wolf `r`-pocket cap | `∀ a, 1 ≤ m a`; `hsplit` and `\|M_r_eff\| ≤ 2` |
| `FixedAngleMermin.fixed_angle_mermin_ceiling`, `fixed_angle_mermin_tight` | `Qₙ(α² - β²) ≤ f_{n,1}(p)` for all `n ≥ 3`, and GHZ tightness | `3 ≤ n`, normalized `(α,β,w)`, `(a,b,c_⊥)` obeying product GHZ overlap relations, `1 - p ≤ (aα+bβ+c_⊥ w)²` |
| `CorrelationBudget.sum_mutualInfo_le_deficit`, `bell_trials_le_deficit` | `∑ₘ I(Zₘ; W) ≤ log (card Ω) - H(p)`; per-trial cost `c` gives `M · c ≤ deficit` | `p` a distribution on `β × (Fin M → α)` (rest × setting blocks) |
| `CorrelationBudget.deficit_comp_equiv`, `deficit_bistochastic_le`, `deficit_embed` | The deficit is conserved by a bijection, never raised by a doubly stochastic map, and raised by `log \|κ\| − log \|ι\|` by an injective map into a larger space | Finite state space; nonnegative weights |
| `Price.entanglement_entropy_price`, `eigenvalue_eq_overlap` | `chshCeil q < abs (chshExpect ψ …)` ⇒ `h(q) ≤ S(ρ_A)`; each eigenvalue of `ρ_A` is a product overlap | Normalized `ψ` in `ℂ^{dA} ⊗ ℂ^{dB}`, Hermitian contractions, `0 ≤ q ≤ 1/2` |
| `CorrelationBudget.trial_price`, `chsh_trials_le_deficit` | `I(Z; W) ≥ I_R(S)` per CHSH trial; `M · I_R(S) ≤ log (card Ω) − H(p)` | Uniform settings, `±1` outcomes reading own settings and `W`, CHSH value `≥ S ≥ 2` |
| `CorrelationBudget.game_price_kl`, `game_price_perfect`, `ghz_trials_le_deficit` | `I(X; W) ≥ D(p_win ‖ p_loc)`; perfect play `≥ log(1/p_loc)`; `M · log(4/3) ≤ deficit` for perfect GHZ trials | Uniform settings, `{0,1}` win indicators with local win fraction `≤ p_loc` |
| `CorrelationBudget.deficit_uniformOn`, `chsh_trials_le_macrostate`, `ghz_trials_le_macrostate` | Uniform start on a macrostate `Γ`: deficit `log (card Ω) − log (card Γ)`; `M · I_R(S) ≤` that | `Γ` nonempty; trial hypotheses as above |
| `Price.mixed_eigen_ceiling`, `mixed_marginal_entropy_price` | `\|CHSH\| ≤ chshCeil(1 − λ_max(ρ_A))`, informative only if `λ_max > 1/2`; `chshCeil q < \|CHSH\|` ⇒ `h(q) ≤ S(ρ_A)` | `ρ` PSD with trace 1, Hermitian contractions, `0 ≤ q ≤ 1/2` |
| `CorrelationBudget.world_count_le`, `world_macrostate_le`, `chsh_memory_count_le`, `ghz_memory_count_le` | `\|E\| ≤ \|Ω\|·exp(−M·D(q ‖ p_loc))`; a macrostate inside `E` has deficit `≥ M·D(q ‖ p_loc)` | trial `m` reads settings `≤ m`; each trial wins `≤ p_loc` of its own settings; `0 < p_loc ≤ q ≤ 1` |
| `CorrelationBudget.circuit_reduction`, `circuit_agreement` | `(S − 2)/2 ≤ avg σ A_x (−1)^h`; agreement `≥ 1/2 + (S − 2)/4` | `h` balanced; `ȳ` uniform, independent of the hidden value; far outcome `±1` reads `ȳ` only through `h(ȳ)`; `\|A\| ≤ 1` |
| `CorrelationBudget.noisy_access_chsh_le`, `noisy_access_chsh_le_pow` | `S ≤ 2 + 2∏ᵢβᵢ`; equal biases `S ≤ 2 + 2β^K` | far setting the XOR of `K ≥ 1` uniform sources, independent of the hidden value; near outcome sees source `i` through a private channel with bias `βᵢ ∈ [0, 1]` |
| `CorrelationBudget.two_sided_noisy_access_le`, `diamond_chsh_le` | `S ≤ 2 + 2 max(∏βᴬ, ∏βᴮ)` | both settings XORs of `K ≥ 1` uniform sources; each outcome reads its own setting and the other side's sources through private channels; outcomes in `[−1, 1]` |
| `CorrelationBudget.game_price_attained`, `chsh_price_attained` | a model with uniform settings and win probability `p` has `I(X; W) = D(p ‖ p_loc)`; CHSH at any `S ∈ [2, 4]` with `I = D((4+S)/8 ‖ 3/4)` | strategies form a balanced cover; `0 < p_loc < 1` |
| `CorrelationBudget.chsh_le_min_pair`, `chsh_le_mdl`, `chsh_le_one_sided`, `chsh_le_product` | `S ≤ 4 − 8Σ_w min P(w,·,·)`; `S ≤ 4 − 8l`; `S ≤ 2 + 2Σ_w\|P(w,0)−P(w,1)\|`; `S ≤ 2 + 2E[\|βₓ\|+\|β_y\|−\|βₓ\|\|β_y\|]` | `P` a joint law of hidden value and settings; `±1` outcomes; structural hypothesis per theorem |
| `CorrelationBudget.chsh_le_all_pairs`, `l1_change_le` | `S ≤ 2 + 4δ(ΔZ)`, `δ = (√(2ΔZ) + ΔZ)/(1 − ΔZ)` | weights `f ≥ 0`, `\|D\| ≤ f`, same at both labs; `Z ∈ [1 − ΔZ, 1]` on every pair of settings |
| `CorrelationBudget.same_cut_price`, `isotropic_same_cut_price`, `tsirelson_same_cut_price` | local model's cut information `≥ Σ π(x)π(y) I(a:b\|x,y)`; isotropic table: `log 2 − h(1/2 + S/8)`; at `S = 2√2`: `log 2 − h((2+√2)/4)` | independent settings; no-signalling table (marginals `mA x`, `mB y`); model reproduces the table |
| `CorrelationBudget.reflection_positive_chsh_le`, `chsh_le_of_posSemidef` | `\|S\| ≤ 2√2` | crossing kernel symmetric, entrywise `≥ 0`, positive semidefinite; same lab weights both sides (`\|G x\| ≤ F x`); `⟨F x, K F y⟩ = 1` on every pair of settings |

---

## The mathematical results in detail

### 1. Bipartite CHSH Ceiling (`CHSHCeiling.lean`, `QuantumStrategyCHSH.lean`, `MixedStateCHSH.lean`)
For any state $\rho_{AB}$ in arbitrary finite dimension $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$ with overlap $\langle u \otimes v | \rho_{AB} | u \otimes v \rangle = 1 - p$ ($0 \le p \le \frac{1}{2}$) to a product state (or fidelity $\ge 1 - p$ to a mixed product state $\sigma_A \otimes \sigma_B$), every pair of $\pm 1$-valued observables obeys the **tight** bound:
$$S \;\le\; 2\sqrt{1 + 4p(1 - p)}.$$
Inverting yields a tight, device-independent lower bound on the convex-roof geometric measure of entanglement:
$$E_G(\rho_{AB}) \;\ge\; \frac{1 - \sqrt{2 - S^2/4}}{2} \qquad (2 < S \le 2\sqrt{2}),$$
improving the CHSH entries of Sun et al., *npj Quantum Inf.* **12**, 128 (2026) ([arXiv:2312.02588](https://arxiv.org/abs/2312.02588)) by **$8\times$** at Tsirelson's bound on their Jordan-tightened column and **$20\text{–}44\times$** on their generic column. For two qubits the bound follows from the concurrence bound $S \le 2\sqrt{1 + C^2}$ (Verstraete and Wolf 2002) and $E_G = (1 - \sqrt{1 - C^2})/2$ (Wei and Goldbart 2003), and the Jordan-lemma lift of Zhu, Zhang and Ma ([arXiv:2303.08407](https://arxiv.org/abs/2303.08407)) extends it to every dimension. We are not aware of a paper that states it; the proof here is self-contained and gives the fixed-product-state form.

### 2. Exact $n$-Party GME Ceilings for MABK & Svetlichny (`CHSHCeiling.lean`, `MultipartiteMABK.lean`, `MixedStateCHSH.lean`)
Combining the recursive MABK complex splitting (Collins, Gisin, Popescu, Roberts, and Scarani, *PRL* **88**, 170405, 2002) across any bipartition $S|\bar{S}$ with our bipartite CHSH ceiling yields **exact, tight, arbitrary-dimension, device-independent** ceilings for genuine multipartite geometric entanglement $E_G^{\text{GME}}$ for every $n \ge 2$ (MABK) and $n \ge 3$ (Svetlichny):
$$M_n(\rho) \;\le\; 2^{n/2}\sqrt{1 + 4\,E_G^{\text{GME}}(\rho)\big(1 - E_G^{\text{GME}}(\rho)\big)} \quad (n \ge 2), \qquad S_n(\rho) \;\le\; 2^{(n+1)/2}\sqrt{1 + 4\,E_G^{\text{GME}}(\rho)\big(1 - E_G^{\text{GME}}(\rho)\big)} \quad (n \ge 3).$$
*(Since $\mathcal{S}_{\text{full}} \subseteq \mathcal{S}_{\text{bisep}}$, Theorem 1 also immediately yields a proved, device-independent lower bound on $E_G^{\text{full}}(\rho)$ above the biseparable threshold—8× ($n = 3$) and 3.6× ($n = 5$) stronger than Sun et al. (2026) on odd-$n$ MABK trace distance, and 2.8–4.8× stronger on 3-party Mermin concurrence.)*
For any partition into $r$ disjoint pockets ($k$-producible states, $r = \lceil n/k \rceil$), the exact complex splitting gives $M_n = 2^{(n-r)/2} M_r(\hat{U}^{(1)}, \dots, \hat{U}^{(r)})$, extending the $p = 0$ Werner–Wolf (2001) / Gühne–Tóth–Briegel (2005) $k$-producibility bound to nonzero infidelity $p > 0$ (note that at $p = 0$ the sharp bound is Nagata–Koashi–Imoto, *PRL* **89**, 260401, 2002, where each extra multi-party pocket costs a factor of $2$ rather than $\sqrt{2}$). We also formalize the Jordan + separable-cone projection lift from $n$-qubits to arbitrary finite dimension for any separability class closed under local projections.

### 3. Fixed-Angle $n \ge 3$ Fully-Separable Mermin Ceiling (`FixedAngleMermin.lean`)
For every $n \ge 3$ and every $n$-qubit state $|\psi\rangle$ with $E_G^{\text{full}}(\psi) = p$, at the standard orthogonal MABK measurement angles $\phi_1 = \dots = \phi_n = \pi/4$:
$$M_n \;\le\; f_{n,1}(p) \;=\; \begin{cases} 2 + (2^n - 2)\,p, & 0 \le p \le \dfrac{1}{2^{n-1}+1}, \\[6pt] 2^{(n+3)/2}\sqrt{p(1-p)}, & \dfrac{1}{2^{n-1}+1} \le p \le \dfrac{1}{2}. \end{cases}$$
Proved via Legendre duality, the rank-2 secular equation, and the exact binomial AM–GM bound $1 - x^{2n} - y^{2n} \ge (2^n - 2)x^n y^n$. Conjecture 4 extends the ceiling to arbitrary measurement angles; numerical tests for $M_3$, $S_3$, $M_4$, $M_5$ and three qutrits find no counterexample.

### 4. T6 QCA Arithmetic No-Go (`T6ArithmeticNoGo.lean`, `T6FiniteOrder.lean`)
For the single-wall brickwork matrix $W = G_{\text{odd}} G_{\text{even}} \in SO(N+1)$ of the 1D free T6 brickwork quantum cellular automaton with $c = \cos(\theta/2) \in (-1, 1) \setminus \{0\}$:
- **Exact elimination identity ($N \ge 2$):** $T_2 + 2 T_1 = c^2(3 T_1 + 4 - 2c - 2c^2)$, where $T_1 = (N-1)c^2 + 2c$ and $T_2 = (3N-5)c^4 + 4c^3 - (2N-6)c^2 - 4c$.
- **Part 1 (Rational cosines):** For every rational $c = a/d$ ($\gcd(a, d) = 1, d \ge 2$) and every $N \ge 2$, at least one of $T_1, T_2$ is non-integral, ruling out any same-dimension similarity of $W$ to an integer (in particular permutation or signed-permutation) matrix, and (since $W^m = 1$ would make both traces algebraic integers) any finite order of $W$. Hence $W$ is not the restriction of any permutation or signed permutation, with any number of ancillas, to an invariant subspace, even up to a global phase $e^{i\alpha}$.
- **Part 2 (Algebraic-integer cosines):** Any algebraic-integer cosine with Galois conjugate $|\tilde{c}| > 1$ obeys the explicit system-size cap $N \le \frac{|\tilde{c}| + 1}{|\tilde{c}| - 1}$ (proving $N = 2$ is the unique exception for $c = \sqrt{2} - 1$).

### 5. Bell Trials Are Paid from the Entropy Deficit (`CorrelationBudget.lean`)
Take a world with finitely many configurations $\Omega$, a distribution $p$ on them, and $M$ Bell trials whose outcomes depend only on their own settings $Z_m$ and on the rest $W$ of the world. Then the measurement dependence of all trials together is bounded by the entropy deficit of the state:
$$\sum_{m} I(Z_m; W) \;\le\; \log|\Omega| - H(p).$$
A reversible rule conserves the deficit, and noise can only lower it. Each trial at CHSH value $S$ needs at least $I_{\min}(S)$ of measurement dependence: $0.0463$ bits at Tsirelson's bound, or $0.080$ bits if the two settings are independent given the hidden variable (Hall and Branciard, [arXiv:2007.11903](https://arxiv.org/abs/2007.11903)). So a reversible world whose start is $\Delta H$ bits below maximum entropy can run at most $\Delta H / I_{\min}(S)$ such trials, 21.6 per bit of deficit (12.5 in the independent case), and a start at maximum entropy supports none. For CHSH this is checked in Lean without hypotheses on the per-trial cost (`chsh_trials_le_deficit`).

### 6. Bell Trials Priced in One Currency (`EntanglementPrice.lean`, `CorrelationBudget.lean`)
In both classical and quantum worlds, the correlations Bell trials use are paid from the entropy deficit of the start. A pure quantum pair at CHSH value $S$ carries mutual information $I(A:B) = 2S(\rho_A) \ge 2h(p_{\min}(S))$ in any dimension (checked in Lean), which is 2 bits at Tsirelson's bound. On the same cut between the labs, a local model must carry only the outcome correlation the data show: 0.399 bits at Tsirelson's bound (checked in Lean, `SameCutPrice.lean`), so the quantum price is 4–5 times higher across $(2, 2\sqrt2]$. Quantum mechanics keeps a reserve, since a binary-outcome test reveals at most 1 bit. Measurement dependence, $I_R(S) = 0.046$ bits at Tsirelson's bound, or $0.080$ with settings independent given the hidden variable, is a separate requirement on the cut between settings and hidden variable. The real costs of superdeterminism sit in the order and fragility of the start (`notes/NOTE_emulators.md`). Slightly mixed two-qubit states undercut the pure-state price by up to 2% at intermediate $S$. For mixed states in every dimension, a rigorous lower bound (`notes/NOTE_mixed_quantum_price.md`, Neon) gives $I(A:B) \ge \max(0.43\,(S-2), L_0(S))$ bits, 2 at $2\sqrt2$; it uses strong subadditivity and Golden–Thompson, on paper. For any Bell inequality the superdeterministic minimum is a rate–distortion function. For MABK and Svetlichny it has the closed form $D_{\text{KL}}(p_{\text{win}} \| p_{\text{loc}})$. For GHZ statistics at the multipartite maximum, the local model's price between the labs is 1 bit (perfect correlations) or 0.399 bits, against $n$ bits for the GHZ state (`verification/emulators/same_cut_price.py`, `multipartite_price.py`).

---

## Repository Structure

```
.
├── README.md
├── lean/                              # Lean 4 + Mathlib formalizations (zero sorrys)
│   ├── lean-toolchain                 # leanprover/lean4:v4.37.0
│   ├── lakefile.toml
│   ├── BellCeilings.lean
│   └── BellCeilings/
│       ├── T6ArithmeticNoGo.lean      # T6 explicit brickwork W, traces, rational/integer-similarity no-go, N-bound
│       ├── T6FiniteOrder.lean         # T6: no finite order of W, no finite-order dilation (ancillas)
│       ├── FixedAngleMermin.lean      # Theorem 3: exact n >= 3 fixed-angle Mermin ceiling f_{n,1}(p)
│       ├── CHSHCeiling.lean           # Analytic CHSH ceiling, Jensen/cone lift, contraction hull, MABK/Svetlichny algebra
│       ├── JordanLemma.lean           # Jordan's lemma for pairs of Hermitian involutions (from Mathlib's spectral theorem)
│       ├── TwoQubitSchmidt.lean       # Explicit 2x2 Schmidt SVD, max product overlap, finite-matrix two-qubit CHSH
│       ├── QuantumStrategyCHSH.lean   # Arbitrary-dim Born-rule POVM QuantumStrategy CHSH & matrix-level GME ceilings
│       ├── MultipartiteMABK.lean      # Explicit n-party Kronecker MABK/Svetlichny operators, norm bound, end-to-end GME ceilings
│       ├── MixedStateCHSH.lean        # Mixed states: spectral decomposition + Jensen lift for CHSH, MABK and Svetlichny
│       ├── CorrelationBudget.lean     # Entropy deficit bounds the measurement dependence of Bell trials
│       ├── EntanglementPrice.lean     # CHSH value forces entanglement entropy >= h(p_min(S)), pure states, any dimension
│       ├── SuperdeterministicPrice.lean # CHSH trial needs >= I_R(S) measurement dependence; unconditional trial count
│       ├── GamePrice.lean             # Any Bell game: I >= D(p_win || p_loc); perfect GHZ trials cost log(4/3) each
│       ├── MixedMarginalPrice.lean    # Mixed states: local purity ceiling and S(rho_A) >= h(p_min(S)), any dimension
│       ├── AdaptiveCount.lean         # One world: |E| <= |Omega| exp(-M D(q || p_loc)), strategies may read earlier settings
│       ├── ComplicatedSettings.lean   # F2.2: a violation forces the near outcome to predict the setting function h
│       ├── MeasurementDependence.lean # S <= 4 - 8 sum_w min P(w,x,y); one-setting and product forms
│       ├── SameCutPrice.lean          # Local model pays >= I(a:b|X,Y) on the lab cut; 0.399 bits at Tsirelson
│       └── ReflectionPositivity.lean  # Reflection-positive mirror law with flat setting frequencies: |S| <= 2 sqrt 2
├── notes/
│   ├── NOTE_ceiling_theorem.md        # Standalone bipartite CHSH ceiling note + Sun et al. (2026) table
│   ├── NOTE_multipartite_ceiling.md   # Multipartite GME ceilings, r-pocket reduction, Theorem 3 & Conjecture 4
│   ├── NOTE_t6_arithmetic_nogo.md     # Standalone T6 Arithmetic No-Go (Parts 1–3)
│   ├── NOTE_telescoping_bell.md       # Bell correlations from one uniform rule on a linear fractal start
│   ├── NOTE_emulators.md              # Draft: emulator classes, one resource list, and where the cost sits
│   ├── NOTE_bell_trial_prices.md      # Bell trials priced in the entropy deficit: quantum versus superdeterministic
│   ├── NOTE_mixed_quantum_price.md    # Mixed-state quantum price in any dimension, closed-form multipartite minima, single-universe bound
│   ├── NOTE_spacetime_action.md       # Local spacetime actions (all-at-once): flat-Z equivalence, positive vs signed bounds, Hall S1/S2 checks, Spec C x F2
│   ├── NOTE_scrambling_and_emitters.md # 2D Q2R shared-past scrambling, chaotic emitters -> ballistic channel, backward-cone precision law
│   ├── NOTE_bell_experiments.md       # Verified table of cosmic, loophole-free and multipartite Bell tests; exclusion limits per class of law
│   ├── NOTE_reflection_positivity.md  # Crossing-kernel cone sets the ceiling: CP -> 2, reflection positive -> 2 sqrt 2, non-negative -> 4; beyond correlators, more than quantum
│   ├── PROPOSAL_common_angle_bell_test.md # One-page proposal: a Bell test that logs every setting pair, with certified predictions
│   ├── PROOF_feasibility.md           # Pricing correlated initial states (F1–F4), with numerical checks
│   ├── PROOF_triangle_theorem.md      # Tripartite free-fermion classification theorem (on paper)
│   └── SUMMARY_principal_findings.md  # Summary of all results, with what is checked in Lean, on paper, or numerically
└── verification/
    ├── verify_all.py                  # Standalone numerical verification of all theorems
    ├── emulators/                     # Reproduction scripts for NOTE_emulators.md & NOTE_scrambling_and_emitters.md (numpy/scipy only)
    ├── experiments/                   # Verified Bell-experiment data, bounds and the exclusion figure for NOTE_bell_experiments.md
    └── spacetime_action/              # Reproduction scripts for NOTE_spacetime_action.md (numpy/scipy/torch CPU)
```

---

## Building the Lean Proofs

Requires [Lean 4 / elan](https://github.com/leanprover/elan).

```bash
cd lean
lake exe cache get
lake build
```

All files compile with zero `sorry`s and only standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Running Python Verification

```bash
python3 verification/verify_all.py
```

The numbers in `notes/NOTE_emulators.md` that are marked with a script name are reproduced by the scripts in `verification/emulators/` (see its README; numpy and scipy only, seconds to a few minutes each).

## License

MIT
