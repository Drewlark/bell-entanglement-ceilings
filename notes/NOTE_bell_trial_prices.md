# Bell Trials Priced in One Currency: Quantum Versus Superdeterministic Worlds

18 December 2026.

## Status

- **Checked in Lean:**
  - the conservation law in a classical world (`CorrelationBudget.lean`). The correlations all Bell trials use are bounded by the entropy deficit; reversible dynamics conserve the deficit, and doubly stochastic noise lowers it;
  - the quantum price of a pure pair, in any dimension (`EntanglementPrice.lean`, `entanglement_entropy_price`). A CHSH value above $\operatorname{chshCeil}(q)$ forces entanglement entropy at least $h(q)$.
- **Published, cited:**
  - the superdeterministic minima $I_R(S)$ and $I_C(S)$ (Hall and Branciard 2020);
  - for two qubits, the pure-state price also follows from Verstraete–Wolf and Wootters' formula.
- **On paper, standard:** the conservation law in a quantum world. Total correlation is at most $\log D - S(\rho)$; unitaries conserve $S(\rho)$; the mutual informations of disjoint pairs add up to at most the total correlation, by subadditivity.
- **Numerical** (`verification/emulators/quantum_price.py`, `budget.py`):
  - the pure-state price holds on random states in $d = 2, 3, 4$, and is met with equality by two-qubit Schmidt states;
  - mixed two-qubit states undercut it by up to 2%.
- **Open:** the quantum minimum over mixed states in general dimension.

## What is new here

The ingredients are known: Hall and Branciard's per-trial minima, the two-qubit relation between CHSH and entanglement, and the resource theory of nonuniformity. Combining them gives statements and numbers we have not found elsewhere:
1. **A conservation law for measurement dependence.** The total measurement dependence of all Bell trials in a world is bounded by the entropy deficit of its start (Lean). The bound needs no independence between trials; it does need that no outcome reads another trial's settings, without which it fails.
2. **Trials per bit of deficit.** A reversible world can run at most 21.6 Tsirelson-level trials per bit of deficit, or 12.5 when the setting cells are independent given the rest.
3. **Which minimum natural starts pay.** A positive-temperature Gibbs start with local interactions makes far-apart setting cells independent given the rest. Such starts therefore pay Hall and Branciard's causal price, not the cheaper retrocausal one.
4. **The quantum price in any dimension, machine-checked.** The route goes through the geometric-measure ceiling, and as far as we know this is the first formalization.
5. **Prices for the two kinds of world side by side,** in one currency (Section 3). Superdeterminism is 25–43 times cheaper at Tsirelson's bound and hundreds of times cheaper near $S = 2$, where the quantum price grows like $(S-2)\log\frac{1}{S-2}$ and the superdeterministic price like $(S-2)^2$.
6. **Mixed states undercut pure ones (numerical).** Slightly mixed two-qubit states reach a given $S$ with up to 2.2% less mutual information than any pure state.

---

## 1. The currency

The **entropy deficit** of a state is how far it is from maximum entropy:
- $\Delta = \log|\Omega| - H(p)$ for a classical world with configurations $\Omega$;
- $\Delta = \log D - S(\rho)$ for a quantum world of dimension $D$.

It is the nonuniformity of the resource theory of informational nonequilibrium (Gour, Müller, Narasimhachar, Spekkens and Yunger Halpern, Phys. Rep. 583 (2015)). Its free operations, reversible dynamics and noise (doubly stochastic, or unital, maps), never raise it, and reversible dynamics conserve it.

The total correlation of any partition of the world is at most $\Delta$. So the correlations Bell trials draw on are paid from the deficit of the start:
- In a **classical superdeterministic** world the trials spend mutual information between settings and the hidden variable: $\sum_m I(Z_m; W) \le \Delta$, provided no outcome reads another trial's settings (Lean).
- In a **quantum** world the trials spend the mutual information inside the measured pairs: $\sum_m I(A_m : B_m) \le \Delta$ for disjoint pairs.

**Which measure.** The deficit is a property of the distribution over starts. It is naturally read with a statistical postulate, such as a uniform measure on the low-entropy macrostate $\Gamma$ of the past hypothesis, for which $\Delta = \log(|\Omega|/|\Gamma|)$. For a single fixed configuration $H = 0$, and the bound says nothing. A single-universe version would have to be algorithmic; it is open.

## 2. The price of one trial at CHSH value $S$

Write $h$ for the binary entropy in bits and $p_{\min}(S) = (1 - \sqrt{2 - S^2/4})/2$.

- **Superdeterministic, unrestricted start:** $I_R(S) = 2 - h\big(\tfrac{4-S}{8}\big) - \tfrac{4+S}{8}\log_2 3$. Hall and Branciard (arXiv:2007.11903, Eq. 29) prove this is the minimum for every $S$; they call it retrocausal, because it needs settings correlated with each other given the hidden variable.
- **Superdeterministic, settings independent given the hidden variable:** $I_C(S) = 2 - 2h\big(\sqrt{(4-S)/8}\big)$ for $S \le 3.62$ (their Eq. 41). A positive-temperature Gibbs start with local interactions has this property when the setting cells are far apart.
- **Quantum, pure pair:** $I(A:B) = 2S(\rho_A) \ge 2h(p_{\min}(S))$ (Lean, any dimension).
  - *Proof.* The CHSH ceiling of `NOTE_ceiling_theorem.md` caps every Schmidt weight at $1 - p_{\min}(S)$. Every positive eigenvalue of $\rho_A$ is a product overlap, and a distribution whose weights are all at most $t \in [\frac12, 1]$ has entropy at least $h(t)$.
  - *Tightness.* For two qubits the bound is met with equality by $\sqrt{1-p}\,|00\rangle + \sqrt{p}\,|11\rangle$, and it agrees with Verstraete–Wolf and Wootters. Zhu, Zhang and Ma (arXiv:2303.08407) lift entanglement-of-formation bounds of this kind to every dimension with Jordan's lemma; the route here goes through the geometric-measure ceiling instead.
- **Quantum, mixed pair:** (num.) Slightly mixed two-qubit states undercut the pure-state price by up to 2% at intermediate $S$; the minimisers have top eigenvalue 0.97–0.99. At $S = 2\sqrt2$ exactly, a violation self-tests a singlet (Summers and Werner 1987; Popescu and Rohrlich 1992), so the price there is 2 bits for every state.

## 3. The two price lists

| $S$ | quantum, pure pair | quantum, mixed two-qubit minimum (num.) | superdet., $I_R$ | superdet., $I_C$ | ratio pure / $I_R$ | ratio pure / $I_C$ |
|---|---|---|---|---|---|---|
| 2.05 | 0.198 | | 0.00015 | 0.00023 | 1310 | 867 |
| 2.1 | 0.351 | 0.350 | 0.00061 | 0.00093 | 578 | 380 |
| 2.2 | 0.619 | 0.616 | 0.0025 | 0.0038 | 252 | 163 |
| 2.4 | 1.092 | 1.079 | 0.0101 | 0.0161 | 108 | 68 |
| 2.6 | 1.526 | 1.493 | 0.0234 | 0.0387 | 65 | 39 |
| 2.8 | 1.942 | 1.909 | 0.0429 | 0.0739 | 45 | 26 |
| $2\sqrt2$ | 2 | 2 (self-testing) | 0.0463 | 0.0802 | 43 | 25 |

All entries are in bits per trial. Near $S = 2$ the two lists grow at different rates:
- the quantum price grows like $\tfrac{S-2}{2}\log_2\tfrac{4e}{S-2}$;
- the superdeterministic price grows like $0.06\,(S-2)^2$.

## 4. What the comparison says

- **Superdeterminism is the cheaper mechanism in this currency.** A superdeterministic world produces a given CHSH violation 25–43 times more cheaply than a quantum world at Tsirelson's bound, and hundreds of times more cheaply near the classical point. We are not aware of this comparison being stated before.
- **So the cost of superdeterminism is not the amount of correlation it needs.** The emulator note's class B lists where its real costs sit:
  - the precision with which the start must be ordered over the whole separation;
  - the fragility of starts built to correlate settings;
  - the rule's need to predict complicated setting functions;
  - for the retrocausal minimum, a start that correlates the two setting cells directly.

  None of these is measured by the deficit.
- **Both worlds pay from the same low-entropy start.** A pure quantum world has the largest possible deficit, $\log D$, and so does any start concentrated on few configurations. Neither bound binds a world like ours; the comparison is per trial, in common units.
- **What the comparison covers.** It compares two mechanisms for the same CHSH table. A quantum world also reproduces every other quantum prediction. Reproducing all singlet correlations costs a superdeterministic model about $1/15$ bit per trial (Hall, PRA 84, 022102 (2011)), still far below 2 bits.

## 5. Open questions

1. **The quantum minimum for mixed states.** Is there a rigorous lower bound on $I(A:B)$ in terms of $S$ for mixed states in any dimension, and how far below $2h(p_{\min}(S))$ can it go?
2. **The quantum conservation law in Lean.** It needs von Neumann entropy and its subadditivity (Klein's inequality), which Mathlib does not have.
3. **A single-universe version.** For one configuration rather than a measure over starts, the natural currency is algorithmic information.
4. **Multipartite prices.** The GME ceilings of `NOTE_multipartite_ceiling.md` give quantum prices for $n$-party violations; the superdeterministic $n$-party minima are not computed here.

## Sources

- **In this repository:** `NOTE_ceiling_theorem.md`, `NOTE_emulators.md`, `PROOF_feasibility.md` (F1.4); Lean `CorrelationBudget.lean`, `EntanglementPrice.lean`; scripts `verification/emulators/budget.py`, `quantum_price.py`.
- **Literature:**
  - M. J. W. Hall and C. Branciard, arXiv:2007.11903 (2020);
  - M. J. W. Hall, PRL 105, 250404 (2010) and PRA 84, 022102 (2011);
  - J. Barrett and N. Gisin, PRL 106, 100406 (2011);
  - G. Gour, M. P. Müller, V. Narasimhachar, R. W. Spekkens and N. Yunger Halpern, Phys. Rep. 583, 1 (2015), arXiv:1309.6586;
  - F. Verstraete and M. M. Wolf, PRL 89, 170401 (2002);
  - W. K. Wootters, PRL 80, 2245 (1998);
  - Zhu, Zhang and Ma, arXiv:2303.08407;
  - S. J. Summers and R. Werner (1987); S. Popescu and D. Rohrlich (1992).
