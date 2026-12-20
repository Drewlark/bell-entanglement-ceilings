# Principal Findings Summary

This repository collects the proofs, Lean 4 formalizations and notes from an investigation into how much it costs a local classical substrate, or one with capped entanglement, to reproduce quantum correlations and macroscopic records. Each item below says what is checked in Lean, what is proved on paper, and what is only supported numerically. `NOTE_emulators.md` (a draft) places all of them in one framework: four classes of emulator, one list of resources, and which result constrains which resource.

## How the results fit together

Every result here prices the same thing: what a world must spend to show quantum correlations. The unit is the **entropy deficit** of the start, $\log|\Omega| - H$. Reversible dynamics conserve it and noise only spends it (`CorrelationBudget.lean`). Each kind of world has its own price list:
- **Quantum worlds pay in entanglement.** The CHSH and GME ceilings say how much. A pure pair at CHSH value $S$ carries at least $2h(p_{\min}(S))$ bits of mutual information (Lean, any dimension). An $n$-party state at the MABK or Svetlichny maximum carries $n$ bits.
- **Local and superdeterministic worlds pay on two cuts.**
  - *Between the labs*, they must carry the outcome correlation the data show: 0.399 bits at Tsirelson's bound, against the quantum pair's 2. That is 4–5× less across the CHSH range, and 3–10× less for GHZ statistics at the multipartite maximum.
  - *Between settings and hidden variable*, a superdeterministic model also needs measurement dependence, priced by a rate–distortion function (Hall and Branciard's $I_R$ for CHSH): 0.046 bits at Tsirelson's bound.
  - Their real costs lie elsewhere: a start ordered to a precision that tightens with distance, and fragile.
- **Local worlds with independent settings** cannot pay at any price (Bell's theorem).
- **Deterministic dynamics** cannot run the quantum price list exactly. The T6 no-go rules out finite-order dynamics, so a classical bijection reproduces the automaton only approximately, with the cost moved into readout work or a finite horizon.

`NOTE_emulators.md` gives the definitions, and `NOTE_bell_trial_prices.md` gives the price tables.

## 1. Tight bipartite CHSH–entanglement ceiling (`NOTE_ceiling_theorem.md`)

Let $\rho_{AB}$ be a state in any finite dimension whose overlap with a product state is at least $1 - p$, with $p \le \frac{1}{2}$. Then $S \le 2\sqrt{1 + 4p(1-p)}$. This gives the tight device-independent bound $E_G(\rho_{AB}) \ge \frac{1 - \sqrt{2 - S^2/4}}{2}$. Compared with the CHSH entries of Sun et al. (*npj Quantum Inf.* 12, 128 (2026)), it is 8× stronger at Tsirelson's bound than their Jordan-tightened value, and 20–44× stronger than their generic bound.

*Status:* checked in Lean for pure states, POVM strategies, mixed states with a pure product reference, and any convex-roof decomposition. Fidelity to a mixed product state, which needs Uhlmann's theorem, is on paper.

## 2. $n$-party genuine multipartite entanglement ceilings (`NOTE_multipartite_ceiling.md`)

- **Theorem 1 (GME ceiling).** Combine the recursive MABK splitting (Collins et al. 2002) with the bipartite ceiling, and let $p = E_G^{\text{GME}}(\rho)$. Then $M_n \le 2^{n/2}\sqrt{1 + 4p(1-p)}$ for $n \ge 2$ and $S_n \le 2^{(n+1)/2}\sqrt{1 + 4p(1-p)}$ for $n \ge 3$, with equality attainable at every $p \in [0, \frac{1}{2}]$.
  - Since $E_G^{\text{full}} \ge E_G^{\text{GME}}$, this also bounds $E_G^{\text{full}}$ above the biseparable threshold.
  - Against Sun et al. (2026) it is 8× ($n = 3$) and 3.6× ($n = 5$) stronger on odd-$n$ MABK trace distance, and 2.8–4.8× stronger on three-party Mermin concurrence.
  - *Status:* checked in Lean for pure and mixed states with a pure product reference, for bipartitions that split the party order. The remaining bipartitions follow by symmetry, on paper.
- **Theorem 2 (pocket reduction and lift).**
  - Splitting $n$ parties into $r$ pockets reduces $M_n$ to $2^{(n-r)/2} M_r$ on pocket contractions. This extends the known $p = 0$ bounds to $p > 0$: Werner–Wolf (2001), whose sharp form is Nagata–Koashi–Imoto (2002).
  - Local Jordan projectors and a projection onto the separable cone lift any concave $n$-qubit bound to arbitrary finite dimension.
  - *Status:* the identity is in Lean; the lift is on paper.
- **Theorem 3 (fixed angles, $n \ge 3$, full separability).** At the standard MABK angles $\phi_j = \pi/4$:
  - $M_n \le 2 + (2^n - 2)p$ on $[0, \frac{1}{2^{n-1}+1}]$;
  - $M_n \le 2^{(n+3)/2}\sqrt{p(1-p)}$ on $[\frac{1}{2^{n-1}+1}, \frac{1}{2}]$.

  *Status:* the scalar inequality is in Lean; the reduction to the GHZ basis is on paper and audited.
- **Conjecture 4.** The same ceiling should hold at arbitrary measurement angles. No counterexample was found in numerical tests for $M_3$, $S_3$, $M_4$, $M_5$ and three qutrits.

## 3. T6 QCA arithmetic no-go (`NOTE_t6_arithmetic_nogo.md`)

This concerns the 1D free T6 brickwork QCA, a free-fermion system (cf. Hillberry et al. 2024, arXiv:2404.02994).
- **Part 1.** For every rational $\cos(\theta/2) \in (-1,1)\setminus\{0\}$ and every $N \ge 2$, $\operatorname{Tr} W$ and $\operatorname{Tr} W^2$ are not both integers. So $W$ has no finite order. It is not the restriction of any finite-order matrix, such as a permutation or signed permutation with ancillas, even up to a global phase.
- **Part 2.** For algebraic-integer cosines, exact determinism forces $N \le \frac{|\tilde{c}|+1}{|\tilde{c}|-1}$. For $c = \sqrt{2}-1$ this leaves $N = 2$ as the only exception.
- **Part 3.** At every fixed non-classical angle, exact determinism fails for all $N > N_0(\theta)$.

*Status:* Part 1 and its finite-order, dilation and phase forms are checked in Lean. The inequality step of Part 2 is in Lean, and its Galois step is on paper. Part 3 is a proof sketch.

## 4. Bell correlations from one uniform rule on a linear fractal start (`NOTE_telescoping_bell.md`)

Assume strict light-cone separation of the settings, exact no-signalling, and a single translation-invariant local rule with $m$ channels on a Newman–Moore start. Then:
- $\sup S_{\text{Bool}}(3) = 2$, $\sup S_{\text{Bool}}(4) = 3$, and $\lim_{m\to\infty}\sup S_{\text{Bool}}(m) = 4$. The limit comes from a telescoping construction with a Rokhlin marker.
- For angle cells, exact pure cosines reach $\sup_m \lambda = 1$ on $\mathbb{T}$ and $\mathbb{Z}_6$.
- Niven's theorem forbids exact deterministic pure cosines on $\mathbb{Z}_M$ for $M \notin \{1,2,3,4,6\}$.
- Nothing in these conditions selects $2\sqrt{2}$.

*Status:* the constructions are verified numerically, including end to end on 2D starts. The proofs of $\sup S_{\text{Bool}}(3) = 2$ and $\sup S_{\text{Bool}}(4) = 3$ have not been independently checked, though exhaustive scans agree with them.

## 5. Pricing correlated initial states (`PROOF_feasibility.md`)

- **Hot start (F1).**
  - On a thermal Newman–Moore start, Bell correlations decay as $\exp(-c\, d^{\log_2 3})$ with the setting distance $d$. Simulations confirm the exponent, finding 1.57–1.60.
  - Site flips applied after the start is built cost a constant independent of $d$. A majority over a few noisy copies removes it.
  - Stretching a small noise-free patch beats later noise, but the patch must hold at least $I_{\min}(S)$ bits per trial: $0.0463$ bits at Tsirelson's bound, van Dam–Gill–Grünwald's statistical strength.
- **The quantum pattern from structure (`NOTE_reflection_positivity.md`).** For a positive law that is mirror-symmetric about the source, with flat setting frequencies, the cone of the coupling across the source sets the Bell ceiling. A completely positive coupling gives 2, a reflection-positive (positive semidefinite) one gives $2\sqrt2$, and a merely non-negative one gives 4 (Lean for $2\sqrt2$, `reflection_positive_chsh_le`; computed for reaching each ceiling). The cosine follows if rotations act on the reflection-positivity space through their smallest faithful representation (on paper); covariance of the correlators alone allows $\cos 7\Delta$ as well. Every correlation (XOR) inequality gets exactly its quantum value, but with union settings full tables go beyond quantum mechanics and equal NPA level 1 ($I_{3322}$: 0.366 against 0.251; CGLMP with three outcomes: 3.155 against 2.915; computed); with shared settings they stay within it. This union class is Sikora and Varvitsiotis's $\mathrm{Corr}(\mathrm{DNN})$ (arXiv:1506.07297). The full quantum set needs a completely positive semidefinite coupling. In an exact law the coupling is $C B C^{\mathsf T}$ with 0/1 matrices. If the law is reflection positive in its own weights, $B$ is a positive semidefinite 0/1 matrix, hence completely positive, so the non-completely-positive shape must sit in the initial measure at the source. Without that condition, exact dynamics can produce the shape at the coarse-grained level ($S = 82/29$ with 53 824 boundary states; approaching $2\sqrt2$ with a gap of about $10^{-7}$ at 215 232 states, where finiteness alone keeps $S$ rational; computed), but then nothing in the law enforces the cap: the same construction reaches 4. These laws keep their setting frequencies flat, so the common-angle test cannot see them.
- **What existing experiments exclude (`NOTE_bell_experiments.md`).** A verified table of cosmic, loophole-free and multipartite Bell tests gives limits per class of superdeterministic law. Laws that predict each fresh source of a setting with independent errors must reach bias $\beta \ge 0.651$ per source, about 83% accuracy (Storz et al. 2023, eight sources, $3\sigma$). Setting frequencies do not constrain varying-normaliser laws: with two settings per side the class keeps every logged pair flat and moves its variation into pairs no test logs. A test that logs every pair on four shared angles would show it. Quantum mechanics predicts the two labs' settings are independent. The class predicts they fail that test through excess coincidences: the equal-angle fraction exceeds the product of the measured marginals by at least 0.28% at $S = 2.4$, and 1.38% at Tsirelson's bound, given marginals within 0.1% of uniform; the pair frequencies differ by at least 2.2% and 9.2%, max to min (certified in exact arithmetic). The class is what a mirror-symmetric local law gives when the mirror passes through a plane of sites (site reflection positivity), and the excess survives differences of up to about 20% between the two labs' weights at $S = 2.4$ (numerical). Resolving that needs a loophole-free experiment with $S \gtrsim 2.4$ and about $10^6$ trials, a combination no current experiment has (`PROPOSAL_common_angle_bell_test.md`). Transport-type laws may lose at most $8.6\times10^{-12}$ of the correlation per light-year (Rauch et al. 2018). Every multi-source test combines its sources by XOR, so laws with only linear access to the sources are untested.
- **Complicated settings (F2).** If both settings are computed by a complex function $h$, the response law must predict $h$ with accuracy at least $\frac{1}{2} + \frac{S-2}{4}$, which is $70.7\%$ at $2\sqrt{2}$. When the law sees each source through independent noise with bias $\beta$, an XOR of $K$ sources allows at most $S = 2 + 2\beta^K$; an existing test that XORs eight sources per side (Storz et al. 2023, $S = 2.0747$) already requires $\beta \ge 0.66$. The reduction and this bound are checked in Lean (`ComplicatedSettings.lean`); the rest of F2 is proved on paper, and its numerical predictions have not been tested.
- **Paid from the entropy deficit (Lean).** In a reversible world, the measurement dependence used by all Bell trials together is at most the start's entropy deficit $\log|\Omega| - H$, provided no outcome reads another trial's settings. So a start $\Delta H$ bits below maximum entropy supports at most $\Delta H / I_{\min}(S)$ trials: 21.6 per bit at Tsirelson's bound, or 12.5 when the settings are independent given the hidden variable (the causal minimum of Hall and Branciard, 0.080 bits). A start at maximum entropy supports none. *Status:* the bound is checked in Lean (`CorrelationBudget.lean`); for CHSH the per-trial minimum is checked in Lean as well (`SuperdeterministicPrice.lean`), so the trial count is unconditional.
- **One currency for quantum and superdeterministic worlds (`NOTE_bell_trial_prices.md`).** In a quantum world the trials spend mutual information inside the measured pairs, which is also bounded by the deficit. A pure pair at CHSH value $S$ costs at least $2h(p_{\min}(S))$ bits (2 at Tsirelson's bound), On the same cut between the labs, a local model must carry the outcome correlation the data show, 0.399 bits at Tsirelson's bound. The quantum price is therefore 4–5× higher, and quantum mechanics keeps a reserve. Measurement dependence (0.046–0.080 bits) is a separate requirement on the cut between settings and hidden variable. *Status:* the pure-state price is checked in Lean (`EntanglementPrice.lean`) in any dimension, and so is the local model's price on the lab cut (`SameCutPrice.lean`). The quantum conservation law is standard and on paper. Slightly mixed two-qubit states are up to 2% cheaper than pure ones (numerical).
- **Mixed states, closed forms and a single universe (`NOTE_mixed_quantum_price.md`, Neon).**
  - For mixed states in every dimension, $I(A:B) \ge \max\big(\tfrac{3}{10\ln 2}(S-2),\, L_0(S)\big)$, which is 2 bits at $2\sqrt2$. It relies on strong subadditivity and Golden–Thompson (on paper).
  - The superdeterministic minimum of every MABK and Svetlichny inequality is $D_{\text{KL}}(p_{\text{win}} \| p_{\text{loc}})$.
  - A counting bound holds for a single universe: at most a fraction $2^{-M\,D_{\text{KL}}(p_{\text{win}} \| p_{\text{loc}})}$ (in bits) of configurations show $M$ trials won at rate $p_{\text{win}}$, even when strategies read earlier settings.
  - *Status:* the mixed marginal price (`MixedMarginalPrice.lean`), the lower bound $D_{\text{KL}}(p_{\text{win}} \| p_{\text{loc}})$ for any game and its attainment for balanced covers, including CHSH (`GamePrice.lean`) and the counting bound (`AdaptiveCount.lean`) are checked in Lean. The rest is on paper.
- **Large entangled circuits (F3).** Any $k$-body truncated distribution $Q_{\le k}$ has expected linear XEB fidelity $\mathbb{E}_{\text{Haar}}[F_{\text{XEB}}] = \frac{\sum_{j=1}^k \binom{n}{j}}{2^n + 1}$, for example $2\times 10^{-4}$ at $n = 20$, $k = 2$. This is proved and checked numerically.

## 6. From the companion experiments (not in this repository)

These results come from simulations outside this repository. They describe where a capped or lazy substrate could be caught approximating quantum dynamics:
- Bell and GME ceilings (items 1–2);
- Loschmidt and spin echoes, which a chaotic environmental flip rate $\epsilon$ hides once $\epsilon \gtrsim 1/(v^2 T^3)$ in 2D Q2R;
- chemical ground-state accuracy, which is a weak, nearsighted constraint (Eckart's 1930 criterion; Lee et al. 2023);
- random-circuit $F_{\text{XEB}}$ at 50 qubits and more.

## 7. Tripartite free-fermion structure (`PROOF_triangle_theorem.md`)

Take a full-cut-rank free T6 state on $6m$ sites split into three equal blocks. It is equivalent, under invertible maps on each block, to the structure tensor of $Cl_r \widehat{\otimes} \Lambda(\mathbb{C}^k)$, where $r \le r_{\max}(m, w)$ depends on the filling $w$. It is an exact $\langle 2^m, 2^m, 2^m\rangle$ matrix-multiplication tensor only at half filling. Away from half filling it is a border degeneration of that tensor.

*Status:* on paper. It is checked numerically on 12-site chains, including an exact integer certificate; a full independent audit has not been done.
