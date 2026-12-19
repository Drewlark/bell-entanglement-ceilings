# Bell Trials Priced in One Currency: Quantum Versus Superdeterministic Worlds

18 December 2026.

## Status

- **Checked in Lean:**
  - the conservation law in a classical world (`CorrelationBudget.lean`). The correlations all Bell trials use are bounded by the entropy deficit; reversible dynamics conserve the deficit, and doubly stochastic noise lowers it;
  - the superdeterministic price of a CHSH trial, $I_R(S)$, by a Fano argument (`SuperdeterministicPrice.lean`). This gives the unconditional count: $M$ trials at CHSH value $S$ need $M\,I_R(S) \le$ deficit (`chsh_trials_le_deficit`);
  - the quantum price of a pure pair, in any dimension (`EntanglementPrice.lean`, `entanglement_entropy_price`). A CHSH value above $\operatorname{chshCeil}(q)$ forces entanglement entropy at least $h(q)$;
  - the local model's price on the lab cut (`SameCutPrice.lean`). Data processing gives $I(X W_A : Y W_B) \ge I(a:b \mid X, Y)$ for independent settings and a no-signalling table (`same_cut_price`), and $W_A = a$, $W_B = b$ attains it. The isotropic table at $S$ costs $1 - h(\tfrac12 + \tfrac S8)$ bits, 0.399 at Tsirelson's bound (`tsirelson_same_cut_price`);
  - the distance form of measurement dependence (`MeasurementDependence.lean`): $S \le 4 - 8\sum_\lambda \min_{x,y} P(\lambda, x, y)$, with one-setting and product corollaries;
  - the counting bound for one world (`AdaptiveCount.lean`). Even when strategies read all earlier settings, at most a fraction $2^{-M\,I_R(S)}$ of configurations show $M$ CHSH trials won at the rate of value $S$ (`chsh_memory_count_le`).
- **Published, cited:**
  - the superdeterministic minima $I_R(S)$ and $I_C(S)$ (Hall and Branciard 2020);
  - for two qubits, the pure-state price also follows from Verstraete–Wolf and Wootters' formula.
- **On paper, standard:** the conservation law in a quantum world. Total correlation is at most $\log D - S(\rho)$; unitaries conserve $S(\rho)$; the mutual informations of disjoint pairs add up to at most the total correlation, by subadditivity.
- **Numerical** (`verification/emulators/quantum_price.py`, `multipartite_price.py`, `same_cut_price.py`, `budget.py`):
  - the pure-state price holds on random states in $d = 2, 3, 4$, and is met with equality by two-qubit Schmidt states;
  - mixed two-qubit states undercut it by up to 2%.
- **Mixed states, closed forms, single universe:** see `NOTE_mixed_quantum_price.md` (Neon).
  - A rigorous lower bound on $I(A:B)$ for mixed states in every dimension: linear, $0.43\,(S-2)$ bits, near $S = 2$ and 2 bits at $2\sqrt2$. It uses strong subadditivity and Golden–Thompson, which are on paper.
  - Closed forms $D_{\text{KL}}(p_{\text{win}} \| p_{\text{loc}})$ for the superdeterministic minima of every MABK and Svetlichny inequality.
  - A counting version of the deficit bound for a single universe (checked in Lean, `AdaptiveCount.lean`).

## What is new here

The ingredients are known: Hall and Branciard's per-trial minima, the two-qubit relation between CHSH and entanglement, and the resource theory of nonuniformity. Combining them gives statements and numbers we have not found elsewhere:
1. **A conservation law for measurement dependence.** The total measurement dependence of all Bell trials in a world is bounded by the entropy deficit of its start. For CHSH the whole chain is checked in Lean, from the per-trial minimum to the trial count. The bound needs no independence between trials; it does need that no outcome reads another trial's settings, without which it fails.
2. **Trials per bit of deficit.** A reversible world can run at most 21.6 Tsirelson-level trials per bit of deficit, or 12.5 when the setting cells are independent given the rest.
3. **Which minimum natural starts pay.** A positive-temperature Gibbs start with local interactions makes far-apart setting cells independent given the rest. Such starts therefore pay Hall and Branciard's causal price, not the cheaper retrocausal one.
4. **The quantum price in any dimension, machine-checked.** The route goes through the geometric-measure ceiling, and as far as we know this is the first formalization.
5. **Prices for the two kinds of world on the same cut.** Across the cut between the two labs, a local model must carry the outcome correlation the data show: 0.399 bits at Tsirelson's bound, against 2 bits for a quantum pair. The ratio is 4–5× across $(2, 2\sqrt2]$, and both prices grow like $(S-2)\log\frac{1}{S-2}$ near $S = 2$ (Section 3). Measurement dependence (0.046 bits at Tsirelson's bound) is a separate requirement, on the cut between settings and hidden variable.
6. **Mixed states undercut pure ones (numerical).** Slightly mixed two-qubit states reach a given $S$ with up to 2.2% less mutual information than any pure state.
7. **Superdeterministic prices are rate–distortion functions.** The minimum measurement dependence for any Bell inequality is the rate–distortion function of the setting source, where the distortion is the hidden strategy losing at that input. For CHSH this recovers Hall and Branciard's $I_R$. Section 5 uses it to price multipartite trials.

---

## 1. The currency

The **entropy deficit** of a state is how far it is from maximum entropy:
- $\Delta = \log|\Omega| - H(p)$ for a classical world with configurations $\Omega$;
- $\Delta = \log D - S(\rho)$ for a quantum world of dimension $D$.

It is the nonuniformity of the resource theory of informational nonequilibrium (Gour, Müller, Narasimhachar, Spekkens and Yunger Halpern, Phys. Rep. 583 (2015)). Its free operations, reversible dynamics and noise (doubly stochastic, or unital, maps), never raise it, and reversible dynamics conserve it.

The total correlation of any partition of the world is at most $\Delta$. So the correlations Bell trials draw on are paid from the deficit of the start:
- In a **classical superdeterministic** world the trials spend mutual information between settings and the hidden variable: $\sum_m I(Z_m; W) \le \Delta$, provided no outcome reads another trial's settings (Lean).
- In a **quantum** world the trials spend the mutual information inside the measured pairs: $\sum_m I(A_m : B_m) \le \Delta$ for disjoint pairs.

**Which measure.** The deficit is a property of the distribution over starts. It is naturally read with a statistical postulate, such as a uniform measure on the low-entropy macrostate $\Gamma$ of the past hypothesis, for which $\Delta = \log(|\Omega|/|\Gamma|)$ (Lean: `deficit_uniformOn`). The trial counts then read $M\,I_R(S) \le \log(|\Omega|/|\Gamma|)$ (`chsh_trials_le_macrostate`): the macrostate must be at least $e^{M I_R(S)}$ times smaller than the configuration space, and equilibrium ($\Gamma = \Omega$) supports no violation. For a single fixed configuration $H = 0$, and the deficit bound says nothing. Counting configurations does. Whatever the strategies, even ones that read all earlier settings, at most a fraction $2^{-M\,I_R(S)}$ of the configurations show $M$ CHSH trials won at the rate that corresponds to value $S$ (`chsh_memory_count_le`; for CHSH, $D_{\text{KL}}(p_{\text{win}} \| \tfrac34) = I_R(S)$). A macrostate made only of such configurations has deficit at least $M\,I_R(S)$ (`world_macrostate_le`). This is the Chernoff form of the bound used for Bell tests with memory (Gill 2003; Elkouss and Wehner 2016 give sharper bounds of this kind). Memory buys nothing in the exponent: a memoryless strategy that wins on exactly three of the four setting pairs already reaches it, since the binomial tail is $2^{-M\,I_R(S) + o(M)}$. For a single world, then, $M$ trials cost $I_R(S)$ each, as in the distribution bound. The algorithmic version for one configuration, through its Kolmogorov complexity, is on paper (`NOTE_mixed_quantum_price.md`, Theorem 5.1(2)).

## 2. The price of one trial at CHSH value $S$

Write $h$ for the binary entropy in bits and $p_{\min}(S) = (1 - \sqrt{2 - S^2/4})/2$.

- **Superdeterministic, unrestricted start:** $I_R(S) = 2 - h\big(\tfrac{4-S}{8}\big) - \tfrac{4+S}{8}\log_2 3$. Hall and Branciard (arXiv:2007.11903, Eq. 29) prove this is the minimum for every $S$, and both directions are checked in Lean: the lower bound (`trial_price`) and a model attaining $D\big(\tfrac{4+S}{8} \,\|\, \tfrac34\big) = I_R(S)$ (`chsh_price_attained`); they call it retrocausal, because it needs settings correlated with each other given the hidden variable.
  - *As a rate–distortion function.* Coarse-grain the hidden variable to the 16 local deterministic strategies; this cannot raise the mutual information. The four setting pairs then form a uniform source, the strategy is the reconstruction, and the distortion is "the strategy loses at this input". Each strategy loses at one input or more.
  - So $I_R(S) = R(D)$, with $D = (4 - S)/8$, for a uniform four-valued source under the distortion "the reconstruction equals the input".
  - The same construction prices every Bell inequality, and Blahut–Arimoto computes it with a guarantee of the global minimum.
- **Superdeterministic, settings independent given the hidden variable:** $I_C(S) = 2 - 2h\big(\sqrt{(4-S)/8}\big)$ for $S \le 3.62$ (their Eq. 41). A positive-temperature Gibbs start with local interactions has this property when the setting cells are far apart.
- **Superdeterministic, distance form:** instead of bits, the price can be read as how far the hidden variable shifts the setting frequencies. Every local deterministic strategy loses at one or more setting pairs, so $S \le 4 - 8\sum_\lambda \min_{x,y} P(\lambda, x, y)$ (Lean, `chsh_le_min_pair`; attained). If only $x$ depends on $\lambda$, the laws of $\lambda$ under $x = 0$ and $x = 1$ must differ in total variation by at least $(S-2)/2$, which is $0.414$ at Tsirelson's bound (`chsh_le_one_sided`). If every setting pair keeps probability at least $l$ given every $\lambda$, then $S \le 4 - 8l$, so Tsirelson's bound needs $l \le (2-\sqrt2)/4 \approx 0.146$; this is the threshold of measurement-dependent locality (Pütz et al., arXiv:1407.5634; Aktas et al., arXiv:1504.08332).
- **Quantum, pure pair:** $I(A:B) = 2S(\rho_A) \ge 2h(p_{\min}(S))$ (Lean, any dimension).
  - *Proof.* The CHSH ceiling of `NOTE_ceiling_theorem.md` caps every Schmidt weight at $1 - p_{\min}(S)$. Every positive eigenvalue of $\rho_A$ is a product overlap, and a distribution whose weights are all at most $t \in [\frac12, 1]$ has entropy at least $h(t)$.
  - *Tightness.* For two qubits the bound is met with equality by $\sqrt{1-p}\,|00\rangle + \sqrt{p}\,|11\rangle$, and it agrees with Verstraete–Wolf and Wootters. Zhu, Zhang and Ma (arXiv:2303.08407) lift entanglement-of-formation bounds of this kind to every dimension with Jordan's lemma; the route here goes through the geometric-measure ceiling instead.
- **Quantum, mixed pair:** (num.) Slightly mixed two-qubit states undercut the pure-state price by up to 2% at intermediate $S$; the minimisers have top eigenvalue 0.97–0.99. In higher dimension a qutrit–qubit state undercuts two qubits further near $S = 2$. At $S = 2\sqrt2$ exactly, a violation self-tests a singlet (Summers and Werner 1987; Popescu and Rohrlich 1992), so the price there is 2 bits for every state.
  - A rigorous price for every mixed state in every dimension is in `NOTE_mixed_quantum_price.md`, Theorem 3.5. In addition, quantum data processing gives $I(A:B) \ge I(a:b \mid X, Y)$, the local model's price on the same cut (Section 3).

## 3. The two price lists, on the same cut

Two different cuts carry correlation in a Bell trial:
- **The lab cut**, lab A | lab B. A quantum world pays $I(A:B)$ here. A local model with outcomes $a = f_A(X, W_A)$, $b = f_B(Y, W_B)$ pays $I(X W_A : Y W_B)$.
- **The settings–hidden-variable cut.** A superdeterministic model pays its measurement dependence $I(Z; W)$ here. A quantum world, with settings independent of the state, pays nothing.

**The local model's price on the lab cut.** Data processing gives $I(X W_A : Y W_B) \ge I(X a : Y b)$. With independent settings (they need not be uniform) and no signalling, the chain rule reduces this to the outcome correlation $\sum_{x,y} \pi(x)\pi(y)\, I(a:b \mid x, y)$. The model $W_A = a$, $W_B = b$ attains it. All three steps are checked in Lean (`SameCutPrice.lean`: `cutInfo_pushCut_le`, `cutInfo_labJoint`, `same_cut_price`), as is the isotropic value $1 - h(\tfrac12 + \tfrac S8)$ bits (`isotropic_same_cut_price`). So a local model pays exactly the correlation visible in the data. Its measurement dependence lies on the other cut and is not added on top: for the Tsirelson table, the model $W_A = a$, $W_B = b$ has $I(XY : W_A W_B) = 0.307$ bits, while its lab-cut cost is still 0.399 bits.

| $S$ | quantum, pure pair | quantum, mixed two-qubit minimum (num.) | local model, lab cut: least $I(a:b \mid X,Y)$ over no-signalling tables (num.) | ratio pure / lab cut | measurement dependence $I_R$ | $I_C$ |
|---|---|---|---|---|---|---|
| 2.05 | 0.198 | | 0.0486 | 4.1 | 0.00015 | 0.00023 |
| 2.1 | 0.351 | 0.350 | 0.0848 | 4.1 | 0.00061 | 0.00093 |
| 2.2 | 0.619 | 0.616 | 0.1450 | 4.3 | 0.0025 | 0.0038 |
| 2.4 | 1.092 | 1.079 | 0.2417 | 4.5 | 0.0101 | 0.0161 |
| 2.6 | 1.526 | 1.493 | 0.3212 | 4.8 | 0.0234 | 0.0387 |
| 2.8 | 1.942 | 1.909 | 0.3900 | 5.0 | 0.0429 | 0.0739 |
| $2\sqrt2$ | 2 | 2 (self-testing) | 0.3991 | 5.0 | 0.0463 | 0.0802 |

All entries are in bits per trial (`verification/emulators/same_cut_price.py`, `quantum_price.py`).
- **The ratio.** On the lab cut the quantum price is 4–5 times the local one. Both grow like $(S-2)\log\frac{1}{S-2}$ near $S = 2$, with the local price about a quarter of the quantum one there.
- **Tsirelson's bound.** At $2\sqrt2$ the local price is the correlation of the Tsirelson table, $1 - h\big(\frac{2+\sqrt2}{4}\big) = 0.399$ bits.
- **Never below.** Quantum data processing gives $I(A:B) \ge I(a:b \mid X, Y)$ for every state, so the quantum price never falls below the local one on this cut.
- **Two minima that do not model the data.**
  - Allowing signalling marginals lowers the minimum to $\frac12\big(1 - h(S/4)\big)$, 0.064 bits at $2\sqrt2$. That is a lower bound only.
  - A single hidden variable copied to both labs, $W_A = W_B = W$, pays at least $H(W)$.
- **The isotropic table.** With equal correlators and unbiased marginals the table costs $1 - h\big(\frac12 + \frac S8\big)$: 0.199 bits at $S = 2.05$, as much as the cheapest pure quantum state. That state's table is not isotropic, though. The Werner state that produces the isotropic table spends 0.94 bits.

## 4. What the comparison says

- **On the same cut a quantum world pays 4–5 times what a local model pays.** The local model carries exactly the correlation visible in the data; at Tsirelson's bound that is 0.399 of the singlet's 2 bits.
- **Quantum mechanics keeps a reserve.** A binary-outcome test reveals at most 1 bit of classical correlation, since $I(a:b \mid X,Y) \le H(a) \le 1$, while a singlet carries 2 bits. The reserve is what lets the same pair pass every test, at any choice of angles. Pricing the singlet's whole set of correlations does not close the gap:
  - with measurement directions independent and uniform on the sphere, the visible correlation is $1 - \frac{1}{2\ln 2} = 0.279$ bits;
  - with aligned axes it is 1 bit.
- **Measurement dependence is a separate requirement.** It sits on the settings–hidden-variable cut: 0.046 bits at Tsirelson's bound for the retrocausal minimum, 0.080 for the causal one. It is what the Lean trial counts bound (`chsh_trials_le_deficit`, `game_trials_le_deficit`). It is 25–43 times below the quantum price, but it is measured on a different cut, so that comparison is not like for like.
- **The real costs of superdeterminism lie elsewhere.** The emulator note's class B lists them:
  - the precision with which the start must be ordered over the whole separation;
  - the fragility of starts built to correlate settings;
  - the rule's need to predict complicated setting functions;
  - for the retrocausal minimum, a start that correlates the two setting cells directly.

  None of these is measured by the deficit.
- **Both worlds pay from the same low-entropy start.** The deficit bounds every one of these correlations. For disjoint trials, the measurement dependences add up to at most the deficit (Lean), and so do the lab-cut correlations, when each trial's two labs are disjoint regions (on paper). A pure quantum world has the largest possible deficit, $\log D$, and so does any start concentrated on few configurations. Neither bound binds a world like ours; the comparison is per trial, in common units.
- **What the comparison covers.** It compares two mechanisms for the same CHSH table. A quantum world also reproduces every other quantum prediction. Reproducing all singlet correlations costs a superdeterministic model about $1/15$ bit of measurement dependence per trial (Hall, PRA 84, 022102 (2011)).

## 5. Multipartite prices

- **Superdeterministic side.** Take settings uniform over the setting combinations with nonzero coefficients, and compute the rate–distortion function by Blahut–Arimoto.
- **Quantum side, pure states above the biseparable threshold.** Theorem 1 of `NOTE_multipartite_ceiling.md` caps the largest eigenvalue of every single-party marginal at $1 - p_{\text{GME}}(B)$, where:
  - for MABK, $p_{\text{GME}}(B) = (1 - \sqrt{2 - B^2/2^n})/2$;
  - for Svetlichny, $p_{\text{GME}}(B) = (1 - \sqrt{2 - B^2/2^{n+1}})/2$.

  So the total correlation is at least $\sum_i S(\rho_i) \ge n\,h(p_{\text{GME}}(B))$, which is $n$ bits at the quantum maximum and is attained by GHZ. For parties in the middle of the order this uses the permutation symmetry of the operators, which is on paper.

(num., `multipartite_price.py`) Bits per trial at the quantum maximum:

| inequality | setting combinations | quantum maximum | quantum price (GHZ) | local model, cut between labs (GHZ statistics) | ratio | measurement dependence $I_{\min}$ |
|---|---|---|---|---|---|---|
| CHSH | 4 | $2\sqrt2$ | 2 | 0.399 | 5.0 | 0.0463 |
| Mermin, $n = 3$ | 4 | 4 | 3 | 1 | 3.0 | 0.415 |
| MABK, $n = 4$ | 16 | $4\sqrt2$ | 4 | 0.399 | 10.0 | 0.185 |
| MABK, $n = 5$ | 16 | 8 | 5 | 1 | 5.0 | 0.678 |
| Svetlichny, $n = 3$ | 8 | $4\sqrt2$ | 3 | 0.399 | 7.5 | 0.0463 |
| Svetlichny, $n = 4$ | 8 | 8 | 4 | 1 | 4.0 | 0.415 |

- **Checks.** Blahut–Arimoto reproduces $I_R$ for CHSH to $2\times10^{-12}$.
- **Closed form.** All these numbers are $D_{\text{KL}}(p_{\text{win}} \| p_{\text{loc}})$, with $p_{\text{loc}}$ the best local win fraction (`NOTE_mixed_quantum_price.md`, Theorem 4.1). At the quantum maximum this tends to 1 bit for odd MABK and to 0.399 bits for even MABK, so the ratio to the quantum price of $n$ bits grows linearly in $n$.
- **Shared loss structure.** Three-party Mermin, on its four setting combinations, gives exactly $I_R$ with $S \to M_3$, so $\log_2(4/3)$ at $M_3 = 4$, again to $2\times10^{-12}$. Every deterministic strategy loses at least one of the four inputs, as in CHSH. For the same reason, Svetlichny at $n = 3$ reproduces the CHSH numbers and at $n = 4$ the three-party Mermin numbers.
- **The cut between labs.** For GHZ statistics at the quantum maximum, the outcome table at each setting is $(1 + \prod_j a_j\,E_x)/2^n$, with uniform marginals below $n$ parties. Its total correlation, the local model's price on the cut separating all $n$ labs, is $1 - h\big(\frac{1 + |E_x|}{2}\big)$. That is 1 bit where the correlations are perfect (Mermin and MABK at odd $n$, Svetlichny at even $n$) and 0.399 bits where $|E_x| = 1/\sqrt2$ (`same_cut_price.py` for MABK). The quantum GHZ state carries $n$ bits, so the ratio is 3 to 10.
- **Measurement dependence.** On the settings–hidden-variable cut the minima are the last column. Their ratios to the quantum price, 7 to 65, compare different cuts.
- **Two caveats.** The setting convention, uniform over the combinations that appear, is a choice. Below the biseparable threshold the quantum side would need the fully separable ceiling of Theorem 3 and Conjecture 4.

## 6. Open questions

1. **The exact quantum minimum for mixed states.** `NOTE_mixed_quantum_price.md` gives a rigorous lower bound in every dimension, and the structure of the two-qubit minimiser (numerical). The exact minimum beyond two qubits, and a proof of the two-qubit structure, are open.
2. **The quantum conservation law in Lean.** It needs von Neumann entropy and its subadditivity (Klein's inequality), which Mathlib does not have.
3. **A single-universe version.** `NOTE_mixed_quantum_price.md`, Theorem 5.1, gives a counting bound (checked in Lean, `AdaptiveCount.lean`) and an algorithmic-information corollary for one fixed configuration. Connecting it to the dynamics beyond reversible maps is open.
4. **Multipartite prices below the biseparable threshold.** The superdeterministic minima have closed forms (`NOTE_mixed_quantum_price.md`, Theorem 4.1). Quantum prices below the biseparable threshold would need the fully separable ceiling of Theorem 3 and Conjecture 4.

## Sources

- **In this repository:** `NOTE_ceiling_theorem.md`, `NOTE_emulators.md`, `PROOF_feasibility.md` (F1.4); Lean `CorrelationBudget.lean`, `SuperdeterministicPrice.lean`, `EntanglementPrice.lean`, `GamePrice.lean`, `AdaptiveCount.lean`; scripts `verification/emulators/budget.py`, `quantum_price.py`, `multipartite_price.py`.
- **Literature:**
  - M. J. W. Hall and C. Branciard, arXiv:2007.11903 (2020);
  - M. J. W. Hall, PRL 105, 250404 (2010) and PRA 84, 022102 (2011);
  - J. Barrett and N. Gisin, PRL 106, 100406 (2011);
  - S. Pütz, D. Rosset, T. J. Barnea, Y.-C. Liang and N. Gisin, arXiv:1407.5634 (2014); E. Aktas et al., arXiv:1504.08332 (2015);
  - R. D. Gill, "Time, finite statistics, and Bell's fifth position", arXiv:quant-ph/0301059 (2003);
  - D. Elkouss and S. Wehner, npj Quantum Inf. 2, 16026 (2016), arXiv:1510.07233;
  - G. Gour, M. P. Müller, V. Narasimhachar, R. W. Spekkens and N. Yunger Halpern, Phys. Rep. 583, 1 (2015), arXiv:1309.6586;
  - F. Verstraete and M. M. Wolf, PRL 89, 170401 (2002);
  - W. K. Wootters, PRL 80, 2245 (1998);
  - Zhu, Zhang and Ma, arXiv:2303.08407;
  - S. J. Summers and R. Werner (1987); S. Popescu and D. Rohrlich (1992).
