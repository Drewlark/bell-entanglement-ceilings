# Mixed-State Quantum Price, Closed-Form Multipartite Prices, and Single-Universe Deficit Bounds

Proofs and numerical checks: Neon.
18 December 2026.

Companion to `notes/NOTE_bell_trial_prices.md`, addressing the open questions posed in Section 6 there:
1. the structure of the two-qubit minimizer of $I(A:B)$ at fixed CHSH value $S$;
2. higher-dimensional mixed states ($3\times 2$ undercutting $2\times 2$ near $S = 2$);
3. a rigorous, closed-form lower bound on $I(A:B)$ for mixed states in **every** finite dimension, strictly positive and linear in $(S-2)$ down to $S = 2^+$ and tight ($= 2$ bits) at $S = 2\sqrt2$;
4. exact closed forms for the superdeterministic minima of all MABK ($n \ge 2$) and Svetlichny ($n \ge 3$) inequalities;
5. a finite counting / algorithmic-information single-universe version of the deficit bound.

## Status

- **Proved on paper (elementary, self-contained; ready for Lean):**
  - *Mixed-state marginal entropy price* (Theorem 3.1): in any finite dimension $(d_A, d_B)$, every mixed state with CHSH value $S$ satisfies $\lambda_{\max}(\rho_A), \lambda_{\max}(\rho_B) \le 1 - p_{\min}(S)$ and hence $S(\rho_A) + S(\rho_B) \ge 2\,h(p_{\min}(S))$. **Checked in Lean** for $\rho_A$ (`MixedMarginalPrice.lean`: `mixed_marginal_entropy_price`, through the purity ceiling $S \le \operatorname{chshCeil}(1 - \lambda_{\max}(\rho_A))$, `mixed_eigen_ceiling`); $\rho_B$ follows by symmetry.
  - *Two-qubit joint entropy cap* (Theorem 3.2): every two-qubit state with $\operatorname{Tr}(\rho\mathcal{B}) = S > 2$ satisfies $S(\rho_{AB}) \le 2\,h\!\big(\tfrac12 - \tfrac{S}{4\sqrt2}\big)$, yielding $I(A:B)_\rho \ge L_0(S) := 2\,h(p_{\min}(S)) - 2\,h\!\big(\tfrac12 - \tfrac{S}{4\sqrt2}\big)$ (exact $2$ bits at $S = 2\sqrt2$).
  - *Exact closed-form superdeterministic minima for all $M_n$ and $S_n$* (Theorem 4.1): $I_{\min}(B) = D_{\text{KL}}(p_{\text{win}}(B) \,\|\, p_{\text{loc}})$, proved via 3-line binary data processing + group transitivity on the support $X$. The lower bound is **checked in Lean** for any game (`GamePrice.lean`: `game_price_kl`, `game_price_perfect`, with the GHZ instance `ghz_trials_le_deficit`). Attainability is checked in Lean for any balanced cover of strategies, the form transitivity provides (`game_price_attained`), with CHSH as an instance (`chsh_price_attained`).
  - *Finite Sanov / single-universe deficit bound* (Theorem 5.1): $|E_S|/|\Omega| \le 2^{-M\,D_{\text{KL}}(p_{\text{win}} \| p_{\text{loc}})}$ by an exponential martingale (allowing causal dependence on past trials), yielding $M\,I_R(S) \le \log_2|\Omega| - K(\omega_0 \mid F, M, S) + O(1)$. Part (1) is **checked in Lean** (`AdaptiveCount.lean`: `world_count_le`, with CHSH and GHZ instances whose outcomes read earlier settings); part (2) uses Kolmogorov complexity, which Mathlib lacks, and is on paper.
- **Proved on paper (uses standard matrix-analysis / QIT facts not yet in Mathlib):**
  - *All-dimension mixed-state lower bound* (Theorem 3.5): $I(A:B)_\rho \ge L_{\text{alg}}(S) := \max\!\big(0,\; \frac{3}{10\ln 2}(S-2),\; L_0(S)\big)$ in **every** finite dimension $(d_A, d_B)$. Uses Jordan-block pinching + data processing for $I(A:B)$ (strong subadditivity) for the lift of $L_0$, and Klein's inequality + Golden–Thompson for the linear piece (which needs neither strong subadditivity nor any numerical step).
- **Analytical + numerical (`verification/emulators/mixed_quantum_price.py`):**
  - *Two-qubit minimizer & phase transition* (Section 1): the self-consistent XY-Ising Gibbs X-state matches a general 16-parameter two-qubit optimization (`quantum_price.py`) to the four decimals reported there on $[2.1, 2.82]$, and to $10^{-6}$ at $S = 2.70$ and $2.75$. There is a second-order transition at $S_c = 2\sqrt2\,t_c \approx 2.694681$ ($\operatorname{atanh} t_c = t_c + t_c^2$); above it the minimum is the Bell-diagonal value $I_{2\times 2}(S) = 2 - 2\,h(\tfrac12 - \tfrac{S}{4\sqrt2})$, within the family to $10^{-14}$. The optimality of the family is established numerically, not proved.
  - *Higher-dimensional undercut* (Section 2): an explicit $3\times 2$ state undercuts $2\times 2$ for $S \in (2, \approx 2.35)$ and halves the leading scaling as $S \to 2^+$ ($\tfrac14(S-2)\log_2\frac{1}{S-2}$ vs $\tfrac12(S-2)\log_2\frac{1}{S-2}$).
  - *Sharp Golden–Thompson threshold* (Remark 3.4): $\max_{u, v}\langle u\otimes v|e^{\beta\mathcal{B}}|u\otimes v\rangle = e^{2\beta}$ holds up to $\beta = \tfrac12$ numerically on a two-parameter family of CHSH operators (to $2\times 10^{-15}$), sharpening the linear slope from $\frac{3}{10\ln 2} \approx 0.4328$ to $\frac{1}{2\ln 2} \approx 0.7213$ bits per unit $(S-2)$.

All entropies $h(\cdot), S(\cdot), I(A:B)$ and KL divergences $D_{\text{KL}}$ are in **bits** ($\log_2$) unless stated otherwise; $\ln$ denotes natural logarithm.

---

## 1. Exact structure of the two-qubit minimizer

### 1.1 Why pure states never minimize $I(A:B)$ on $(2, 2\sqrt2)$

Let $|\psi_p\rangle = \sqrt{1-p}\,|00\rangle + \sqrt{p}\,|11\rangle$ with $0 < p < \tfrac12$ (so $2 < S_{\max}(|\psi_p\rangle) < 2\sqrt2$). Both reduced states $\rho_A, \rho_B = \operatorname{diag}(1-p, p)$ are **full rank**. Perturbing into the interior of state space via $\rho_\epsilon = (1-\epsilon)|\psi_p\rangle\langle\psi_p| + \epsilon|\phi\rangle\langle\phi|$ with $\langle\phi|\psi_p\rangle = 0$:
- $S(\rho_{\epsilon,A})$, $S(\rho_{\epsilon,B})$, and $S_{\max}(\rho_\epsilon)$ are smooth ($O(\epsilon)$) in $\epsilon$;
- $S(\rho_\epsilon) = h(\epsilon) = -\epsilon\log_2\epsilon + O(\epsilon)$ has derivative $+\infty$ at $\epsilon = 0^+$.

Compensating the $O(\epsilon)$ drop in $S_{\max}$ by shifting $p \mapsto p + O(\epsilon)$ costs $O(\epsilon)$ in $S(\rho_A) + S(\rho_B)$, so
$$I(A:B)_{\rho_\epsilon} = 2\,h(p) + \epsilon\log_2\epsilon + O(\epsilon) < 2\,h(p)$$
for all sufficiently small $\epsilon > 0$. By the same vertical-slope argument on every zero eigenvalue, **every interior minimizer on $(2, 2\sqrt2)$ must be full rank** (all four eigenvalues strictly positive). At $S = 2\sqrt2$, $p = \tfrac12$ sits on the boundary where no increase of $S_{\max}$ is available, and self-testing forces $I(A:B) = 2$ bits.

### 1.2 Self-consistent Gibbs equation and Curie–Weiss transition

For fixed optimal observables $\mathcal{B}$, minimizing $I(A:B)_\rho = S(\rho_A) + S(\rho_B) - S(\rho_{AB})$ subject to $\operatorname{Tr}(\rho\mathcal{B}) = S$ and $\operatorname{Tr}(\rho) = 1$ has Fréchet derivative
$$\delta I(A:B)_\rho = \frac{1}{\ln 2}\operatorname{Tr}\!\Big(\delta\rho\,\big(\ln\rho_{AB} - \ln(\rho_A\otimes\rho_B)\big)\Big).$$
Setting $\delta\big(I(A:B)_\rho - \frac{\beta}{\ln 2}\operatorname{Tr}(\rho\mathcal{B})\big) = 0$ yields the exact stationarity condition (in any dimension):
$$\rho_{AB} = \frac{1}{Z}\,\exp\!\big(\ln(\rho_A\otimes\rho_B) + \beta\mathcal{B}\big).$$
For two qubits, aligning local bases to $\mathcal{B} = 2\cos\theta\,Z\otimes Z + 2\sin\theta\,X\otimes X$ and $\rho_A = \rho_B = \frac12(I + m Z)$ gives $\ln(\rho_A\otimes\rho_B) = c I + h(Z\otimes I + I\otimes Z)$ with $h = \operatorname{atanh}(m)$. The stationary family is the **3-parameter real XY-Ising Gibbs X-state**
$$\rho(h, J_z, J_x) = \frac{1}{Z}\,\exp\!\Big(h(Z\otimes I + I\otimes Z) + J_z\,Z\otimes Z + J_x\,X\otimes X\Big), \qquad h = \operatorname{atanh}(\langle Z\otimes I\rangle).$$
Because $H_{\text{eff}}$ is block-diagonal on $\{|00\rangle, |11\rangle\}$ and $\{|01\rangle, |10\rangle\}$, every state in this family is a real X-state. It matches a general 16-parameter two-qubit optimization (`quantum_price.py`) to the four decimals reported there on $[2.1, 2.82]$, and to $10^{-6}$ at $S = 2.70$ and $2.75$.

**Exact critical point.** Expanding the self-consistency equation $m = \frac12\frac{\partial \ln Z}{\partial h}$ around $h = 0$ at $J_z = J_x = J$ (where $Z(h) = 2 e^J\cosh\sqrt{J^2 + 4h^2} + 2 e^{-J}\cosh J$, and by $\mathbb{Z}_2$ symmetry $J_z - J_x = O(m^2)$ decouples at linear order):
$$\left.\frac{\partial m}{\partial h}\right|_{h=0} = \frac{e^J\sinh J}{J\cosh^2 J} = \frac{\tanh J + \tanh^2 J}{J}.$$
Setting $\partial m/\partial h|_{h=0} = 1$ with $t_c := \tanh J_c$ gives the exact bifurcation equation
$$\operatorname{atanh}(t_c) = t_c + t_c^2 \quad\Longrightarrow\quad t_c = 0.9527136669\dots,\quad J_c = 1.8603769981\dots,\quad S_c = 2\sqrt2\,t_c = 2.6946811777\dots$$

This divides $(2, 2\sqrt2]$ into two phases:

1. **Symmetric / Bell-diagonal phase ($S \in [S_c, 2\sqrt2]$):** $m = h = 0$, $J_z = J_x = J$. Writing $q := \tfrac12(1 - \tanh J) = \tfrac12\big(1 - \tfrac{S}{2\sqrt2}\big)$, the minimizer is the Bell-diagonal Gibbs state
   $$\rho_{\text{BD}}(q) = (1-q)^2\,|\Phi^+\rangle\langle\Phi^+| + q(1-q)\big(|\Phi^-\rangle\langle\Phi^-| + |\Psi^+\rangle\langle\Psi^+|\big) + q^2\,|\Psi^-\rangle\langle\Psi^-|,$$
   whose eigenvalues form the product distribution $(1-q, q)^{\otimes 2}$, so $S(\rho_{\text{BD}}) = 2\,h(q)$, $S(\rho_A) = S(\rho_B) = 1$, and
   $$I_{2\times 2}(S) = I_{\text{BD}}(S) = 2 - 2\,h\!\left(\frac{1}{2} - \frac{S}{4\sqrt2}\right).$$
   Near $S = 2\sqrt2$, $I_{\text{BD}}(S) = 2 - 2q\log_2(e/q) + O(q^2)$ drops with infinite slope below the pure-state curve $2 - O(2\sqrt2 - S)$.
2. **Polarized X-state phase ($S \in (2, S_c)$):** spontaneous magnetization $m > 0$ turns on continuously ($J_z > J_x$), splitting the middle two eigenvalues (e.g. at $S = 2.6$: spectrum $(0.97095, 0.01616, 0.01256, 0.00033)$, $m = 0.43774$, $h = \operatorname{atanh}(m) = 0.46944$) and interpolating smoothly to $|00\rangle\langle 00|$ as $S \to 2^+$.

---

## 2. Higher dimensions undercut two qubits near $S = 2$

Take $\mathcal{H}_A = \mathbb{C}^2 \oplus \mathbb{C}^1$ (qutrit) and $\mathcal{H}_B = \mathbb{C}^2$ (qubit), with observables
$$A_0 = (\cos\theta\,Z + \sin\theta\,X) \oplus (+1), \qquad A_1 = (\cos\theta\,Z - \sin\theta\,X) \oplus (+1), \qquad B_0 = Z, \qquad B_1 = X,$$
and the block-diagonal state
$$\rho = \epsilon\,\rho_{00} \;\oplus\; (1-\epsilon)\,|2\rangle\langle 2|_A \otimes |0\rangle\langle 0|_B,$$
where $\rho_{00}$ is supported on $\{0,1\}\times\{0,1\}$ with CHSH value $S_{00}$ and Bob marginal $\rho_{00,B} = \operatorname{diag}(1-r_B, r_B)$.

- **CHSH value:** on $|2\rangle_A\otimes|0\rangle_B$, $\mathcal{B}$ acts as $2 B_0 = 2 Z$, giving $+2$. Hence $S(\rho) - 2 = \epsilon\,(S_{00} - 2)$.
- **Mutual information:**
  - $S(\rho_A) = h(\epsilon) + \epsilon\,S(\rho_{00,A})$,
  - $S(\rho_{AB}) = h(\epsilon) + \epsilon\,S(\rho_{00})$,
  - $S(\rho_B) = h(\epsilon\,r_B)$.
  The block-flag entropy $h(\epsilon)$ cancels identically, giving
  $$I(A:B)_\rho = \epsilon\,\big(S(\rho_{00,A}) - S(\rho_{00})\big) + h(\epsilon\,r_B).$$

Taking $\rho_{00} = |\psi_p\rangle\langle\psi_p|$ gives $S_{00} - 2 = 2\sqrt{1+4p(1-p)} - 2 \approx 4p$ and $r_B = p$, so $\epsilon p \approx (S-2)/4$. Choosing $p \to 0^+$ slowly (e.g. $p \sim 1/\ln\frac{1}{S-2}$) as $S \to 2^+$ yields
$$I_{3\times 2}(S) \le \frac{S-2}{4p}\,h(p) + h\!\left(\frac{S-2}{4}\right) \;\sim\; \frac{1}{4}\,(S-2)\log_2\frac{1}{S-2},$$
which is **exactly half** of the two-qubit scaling $\frac{1}{2}(S-2)\log_2\frac{1}{S-2}$. Numerically, $3\times 2$ strictly beats $2\times 2$ for $S \in (2, \approx 2.35)$ (by $20.3\%$ at $S = 2.002$, $14.9\%$ at $S = 2.01$, $7.9\%$ at $S = 2.05$, $4.6\%$ at $S = 2.10$) and merges back into $2\times 2$ for $S \ge 2.40$. A search over $3\times 3$ Jordan-block states, not included in the script, collapsed back onto $3\times 2$.

Higher dimensions **cannot**, however, reduce $I(A:B)$ below linear in $(S-2)$: Section 3 proves a universal linear lower bound in every finite dimension.

---

## 3. Rigorous mixed-state lower bound on $I(A:B)$ in every finite dimension

Write $p_{\min}(S) := \frac{1 - \sqrt{2 - S^2/4}}{2}$ for $S \in [2, 2\sqrt2]$.

### Theorem 3.1 (Mixed-state marginal entropy price, any dimension)
Let $\rho_{AB}$ be any mixed state on $\mathbb{C}^{d_A}\otimes\mathbb{C}^{d_B}$ and $A_0, A_1, B_0, B_1$ Hermitian contractions with $|\operatorname{Tr}(\rho_{AB}\mathcal{B})| = S \in [2, 2\sqrt2]$. Then
$$\lambda_{\max}(\rho_A) \le 1 - p_{\min}(S), \qquad \lambda_{\max}(\rho_B) \le 1 - p_{\min}(S),$$
and consequently
$$S(\rho_A) + S(\rho_B) \ge 2\,h(p_{\min}(S)).$$

Equivalently, $S \le \operatorname{chshCeil}(1 - \lambda_{\max}(\rho_A))$ (Lean: `mixed_eigen_ceiling`). Because $\operatorname{chshCeil}$ equals $2\sqrt2$ on $[\tfrac12, 1]$, this is a purity bound. It constrains $S$ only when $\rho_A$ has an eigenvalue above $\tfrac12$, and says nothing when $\rho_A$ is maximally mixed. The proof's choice of $u$ as a top eigenvector is what makes it useful; with any other unit vector the same argument gives a weaker bound.

*Proof.* Write the spectral decomposition $\rho_{AB} = \sum_k w_k |\psi_k\rangle\langle\psi_k|$ ($w_k > 0$, $\sum w_k = 1$), and let $|u\rangle \in \mathbb{C}^{d_A}$ be a unit top eigenvector of $\rho_A$ with eigenvalue $1 - q := \lambda_{\max}(\rho_A)$. For each $k$, define the unnormalized Bob vector $|\phi_k\rangle := (\langle u|\otimes I_B)|\psi_k\rangle$ and set $1 - q_k := \||\phi_k\rangle\|^2 = \langle u|\rho_{k,A}|u\rangle$. Choosing a unit vector $|v_k\rangle = |\phi_k\rangle / \||\phi_k\rangle\|$ (arbitrary unit vector if $|\phi_k\rangle = 0$) gives $|\langle u\otimes v_k|\psi_k\rangle|^2 = 1 - q_k$, and
$$\sum_k w_k (1 - q_k) = \langle u|\rho_A|u\rangle = 1 - q \implies \sum_k w_k q_k = q.$$
By the pure-state CHSH ceiling (`arbitrary_dim_contraction_chsh_bound`) applied to each $|\psi_k\rangle$ and concavity of $\operatorname{chshCeil}$ (`mixed_lift` in `MixedStateCHSH.lean`),
$$S \le \sum_k w_k\,|\langle\psi_k|\mathcal{B}|\psi_k\rangle| \le \sum_k w_k\,\operatorname{chshCeil}(q_k) \le \operatorname{chshCeil}(q),$$
so $q \ge p_{\min}(S)$, i.e. $\lambda_{\max}(\rho_A) \le 1 - p_{\min}(S)$. Applying `binEntropy_le_entropy` (`EntanglementPrice.lean`) gives $S(\rho_A) \ge h(p_{\min}(S))$, and symmetrically for $\rho_B$. $\square$

### Theorem 3.2 (Two-qubit joint entropy cap and high-$S$ mutual-information bound)
For every two-qubit state $\rho$ and Hermitian involutions $A_0, A_1, B_0, B_1$ with $\operatorname{Tr}(\rho\mathcal{B}) = S \in (2, 2\sqrt2]$,
$$S(\rho_{AB}) \le 2\,h\!\left(\frac{1}{2} - \frac{S}{4\sqrt2}\right).$$
Combined with Theorem 3.1, every two-qubit state with $S \in [2, 2\sqrt2]$ satisfies
$$I(A:B)_\rho \ge L_0(S) := 2\,h(p_{\min}(S)) - 2\,h\!\left(\frac{1}{2} - \frac{S}{4\sqrt2}\right).$$

The restriction $S > 2$ matters. With every observable equal to the identity, every state has $S = 2$, and the maximally mixed state has entropy 2 bits, above the cap. A value $S > 2$ forces both pairs to be non-commuting, hence traceless reflections, which the proof uses.

*Proof.* On $\mathbb{C}^2\otimes\mathbb{C}^2$, $\mathcal{B}^2 = 4 I - [A_0, A_1]\otimes[B_0, B_1]$ has two doubly degenerate eigenvalues $4(1+c)$ and $4(1-c)$ for some $c \in [0, 1]$ (with $c = 0$ if either pair commutes), and $\operatorname{Tr}\mathcal{B} = 0$, so the four eigenvalues of $\mathcal{B}$ are $\pm 2\sqrt{1+c}$ and $\pm 2\sqrt{1-c}$. For every $\beta \ge 0$,
$$Z_c(\beta) := \operatorname{Tr}(e^{\beta\mathcal{B}}) = 2\cosh(2\beta\sqrt{1+c}) + 2\cosh(2\beta\sqrt{1-c}) = 4\sum_{k=0}^\infty \frac{(4\beta^2)^k}{(2k)!}\,\frac{(1+c)^k + (1-c)^k}{2}.$$
By convexity of $u \mapsto u^k$ on $[0, 2]$, $(1+c)^k + (1-c)^k \le 2^k + 0^k$ for all $k \ge 1$ and $c \in [0, 1]$, so
$$Z_c(\beta) \le Z_1(\beta) = 2\cosh(2\sqrt2\,\beta) + 2 = 4\cosh^2(\sqrt2\,\beta).$$
By Gibbs' inequality $D(\rho \,\|\, e^{\beta\mathcal{B}}/Z_c(\beta)) \ge 0$, for every $\beta \ge 0$ (in nats):
$$S_{\text{nats}}(\rho_{AB}) \le \ln Z_c(\beta) - \beta S \le 2\ln\big(2\cosh(\sqrt2\,\beta)\big) - \beta S.$$
Minimizing the right-hand side at $\tanh(\sqrt2\,\beta) = S/(2\sqrt2)$ gives $S_{\text{nats}}(\rho_{AB}) \le 2\,h_{\text{nats}}\!\big(\tfrac12 - \tfrac{S}{4\sqrt2}\big)$. Dividing by $\ln 2$ and subtracting from Theorem 3.1 proves both claims. $\square$

### Lemma 3.3 (Quadratic Golden–Thompson linear bound, every dimension)
For every finite dimension $(d_A, d_B)$, every state $\rho_{AB}$, and Hermitian contractions achieving $\operatorname{Tr}(\rho_{AB}\mathcal{B}) = S \ge 2$,
$$I(A:B)_\rho \ge E_R(\rho_{AB}) \ge \frac{3}{10\ln 2}\,(S - 2) \approx 0.4328\,(S - 2)\text{ bits}.$$

*Proof.* Replace contractions by extreme-point Hermitian involutions without lowering $\operatorname{Tr}(\rho\mathcal{B})$. By Klein's inequality $D(\rho_{AB} \,\|\, \omega) \ge 0$ applied to $\omega = Z^{-1}\exp(\ln\sigma + \beta\mathcal{B})$ for any separable state $\sigma$ (in particular $\sigma = \rho_A\otimes\rho_B$) and the Golden–Thompson inequality $\operatorname{Tr}(e^{X+Y}) \le \operatorname{Tr}(e^X e^Y)$,
$$D_{\text{nats}}(\rho_{AB} \,\|\, \sigma) \ge \beta S - \ln\operatorname{Tr}(\sigma\,e^{\beta\mathcal{B}}) \ge \beta S - \ln\max_{u,v}\langle u\otimes v|e^{\beta\mathcal{B}}|u\otimes v\rangle.$$
By Jordan's lemma, $\mathcal{B} = \bigoplus_{\alpha,\beta}\mathcal{B}_{\alpha\beta}$ into $(\le 2)\times(\le 2)$ blocks, so $e^{\beta\mathcal{B}} = \bigoplus_{\alpha,\beta} e^{\beta\mathcal{B}_{\alpha\beta}}$ and the product maximum reduces to a single block. On any $2\times 2$ block:
- If either pair commutes, $\mathcal{B}^2 = 4I$ and $|\langle u\otimes v|\mathcal{B}|u\otimes v\rangle| \le 2$.
- Otherwise, orienting the $Y$-axes perpendicular to $\operatorname{span}(A_0, A_1)$ and $\operatorname{span}(B_0, B_1)$ gives $[A_0, A_1] = 2i\sin\phi_A\,Y_A$, $[B_0, B_1] = 2i\sin\phi_B\,Y_B$, so with Bloch coordinates $(a_x, a_y, a_z)$, $(b_x, b_y, b_z)$ and $y := a_y b_y$:
  $$\langle u\otimes v|\mathcal{B}^2|u\otimes v\rangle = 4(1 + \sin\phi_A\sin\phi_B\,y) \le 4(1 + |y|),$$
  $$|\langle u\otimes v|\mathcal{B}|u\otimes v\rangle| \le 2\sqrt{1 - a_y^2}\sqrt{1 - b_y^2} \le 2(1 - |y|)$$
  (using $(1-a_y^2)(1-b_y^2) - (1-|a_y b_y|)^2 = -(|a_y| - |b_y|)^2 \le 0$).

Now set $\beta = \frac{3}{10}$, $c_2 = \frac{\beta e^{2\beta}}{6}$, $c_1 = 2 c_2$, $c_0 = e^{2\beta} - 8 c_2$, and $Q(x) := c_0 + c_1 x + c_2 x^2$. The difference $g(x) := Q(x) - e^{\beta x}$ satisfies $g(2) = g'(2) = 0$, and $g''(x) = 2 c_2 - \beta^2 e^{\beta x}$ changes sign once on $[-2\sqrt2, 2\sqrt2]$, at $x_0 = 2 + \beta^{-1}\ln\frac{1}{3\beta} \approx 2.3512 \in (2, 2\sqrt2)$. Hence $g$ is convex on $[-2\sqrt2, x_0]$ (so $g \ge 0$ there since $g(2) = g'(2) = 0$) and concave on $[x_0, 2\sqrt2]$ (so minimized at the endpoints, where $g(x_0) > 0$ and $g(2\sqrt2) = 1.286\times 10^{-3} > 0$). Thus $e^{\beta x} \le Q(x)$ on $[-2\sqrt2, 2\sqrt2]$, and by the spectral theorem on every block:
$$\langle u\otimes v|e^{\beta\mathcal{B}}|u\otimes v\rangle \le c_0 + c_1\langle\mathcal{B}\rangle + c_2\langle\mathcal{B}^2\rangle \le c_0 + 2 c_2\cdot 2(1-|y|) + c_2\cdot 4(1+|y|) = c_0 + 8 c_2 = e^{2\beta}.$$
Hence $D_{\text{nats}}(\rho_{AB}\,\|\,\sigma) \ge \beta S - 2\beta = \frac{3}{10}(S - 2)$ nats. Dividing by $\ln 2$ gives the result. $\square$

*(Remark 3.4: sharp threshold.)* Numerically, $\max_{u, v}\langle u\otimes v|e^{\beta\mathcal{B}}|u\otimes v\rangle = e^{2\beta}$ continues to hold all the way up to $\beta = \frac12$. This was verified to $2\times 10^{-15}$ on a $15\times 15$ grid of a two-parameter family of CHSH operators; general CHSH operators were not checked. It would sharpen the slope from $\frac{3}{10\ln 2} \approx 0.4328$ to $\frac{1}{2\ln 2} \approx 0.7213$ bits per unit $(S-2)$.

### Theorem 3.5 (All-dimension mixed-state lower bound, tight at $2\sqrt2$)
For every finite dimension $(d_A, d_B)$, every mixed state $\rho_{AB}$, and any POVMs achieving CHSH value $S \in [2, 2\sqrt2]$,
$$I(A:B)_\rho \ge L_{\text{alg}}(S) := \max\!\left(\frac{3}{10\ln 2}\,(S - 2),\;\; 2\,h(p_{\min}(S)) - 2\,h\!\left(\frac{1}{2} - \frac{S}{4\sqrt2}\right)\right).$$
With the $\beta = \frac12$ threshold (Remark 3.4), the first branch sharpens to $\frac{S - 2}{2\ln 2}$ ($L_{\text{all}}(S)$). Both are strictly positive for all $S > 2$ and equal **exactly $2$ bits** at $S = 2\sqrt2$.

*Proof.* Replace POVMs by extreme-point Hermitian involutions $A_0, A_1, B_0, B_1$ and apply Jordan's lemma to decompose $\mathcal{H}_A = \bigoplus_\alpha \mathcal{H}_A^{(\alpha)}$ and $\mathcal{H}_B = \bigoplus_\beta \mathcal{H}_B^{(\beta)}$ ($\dim \le 2$). Let $\Pi_A(\cdot) = \sum_\alpha P_\alpha(\cdot)P_\alpha$ and $\Pi_B(\cdot) = \sum_\beta Q_\beta(\cdot)Q_\beta$ be the local block-pinching channels, and set $\tilde\rho := (\Pi_A\otimes\Pi_B)(\rho) = \bigoplus_{\alpha,\beta} q_{\alpha\beta}\,\rho_{\alpha\beta}$.
1. Since $A_x, B_y$ are block-diagonal, $\operatorname{Tr}(\tilde\rho\mathcal{B}) = \operatorname{Tr}(\rho\mathcal{B}) = \sum_{\alpha,\beta} q_{\alpha\beta} S_{\alpha\beta} = S$.
2. By data processing for quantum mutual information (strong subadditivity), $I(A:B)_\rho \ge I(A:B)_{\tilde\rho}$.
3. Using direct-sum entropy $S(\tilde\rho) = H(q_{\alpha\beta}) + \sum_{\alpha,\beta} q_{\alpha\beta} S(\rho_{\alpha\beta})$ and concavity of $S(\cdot)$ on each marginal block $\tilde\rho_A = \bigoplus_\alpha q_\alpha^A \big(\sum_\beta \frac{q_{\alpha\beta}}{q_\alpha^A}\rho_{\alpha\beta,A}\big)$ (and symmetrically $\tilde\rho_B$),
   $$I(A:B)_{\tilde\rho} \ge \underbrace{H(q_\alpha^A) + H(q_\beta^B) - H(q_{\alpha\beta})}_{I_{\text{cl}}(\alpha:\beta) \ge 0} + \sum_{\alpha,\beta} q_{\alpha\beta}\,I(A:B)_{\rho_{\alpha\beta}} \ge \sum_{\alpha,\beta} q_{\alpha\beta}\,I(A:B)_{\rho_{\alpha\beta}}.$$
4. On every $(\le 2)\times(\le 2)$ block, Theorem 3.2 and Lemma 3.3 give $I(A:B)_{\rho_{\alpha\beta}} \ge L_{\text{alg}}(S_{\alpha\beta})$ (setting $L_{\text{alg}}(s) = 0$ for $s \le 2$).
5. **Convexity of $L_{\text{alg}}$:** $L_0''(s) > 0$ for all $s \in [2.3374, 2\sqrt2)$ (with $L_0'$ strictly increasing from $3.51$ to $+\infty$), while $\frac{3}{10\ln 2}(s-2)$ crosses $L_0(s)$ at $s = 2.3530 > 2.3374$ (and $\frac{s-2}{2\ln 2}$ crosses at $s = 2.3895 > 2.3374$). Thus $L_{\text{alg}}$ is continuous, non-decreasing, and globally convex on $(-\infty, 2\sqrt2]$.
6. By Jensen's inequality,
   $$I(A:B)_\rho \ge \sum_{\alpha,\beta} q_{\alpha\beta}\,L_{\text{alg}}(S_{\alpha\beta}) \ge L_{\text{alg}}\!\left(\sum_{\alpha,\beta} q_{\alpha\beta} S_{\alpha\beta}\right) = L_{\text{alg}}(S). \qquad\square$$

### Comparison table (bits per trial)

| $S$ | superdet. $I_R$ (measurement dependence) | proved $L_{\text{alg}}(S)$ (any $d$) | $L_{\text{all}}(S)$ ($\beta = \tfrac12$) | $3\times 2$ min | $2\times 2$ min | pure $2h(p_{\min})$ | $L_{\text{alg}} / I_R$ (different cuts) |
|---|---|---|---|---|---|---|---|
| 2.05 | 0.00015 | 0.0216 | 0.0361 | 0.1823 | 0.1977 | 0.1979 | 143× |
| 2.10 | 0.00061 | 0.0433 | 0.0721 | 0.3350 | 0.3504 | 0.3511 | 71× |
| 2.20 | 0.00246 | 0.0866 | 0.1443 | 0.6079 | 0.6163 | 0.6194 | 35× |
| 2.40 | 0.01010 | 0.3179 | 0.3179 | 1.0788 | 1.0788 | 1.0918 | 31.5× |
| 2.60 | 0.02339 | 1.0381 | 1.0381 | 1.4933 | 1.4933 | 1.5262 | 44.4× |
| 2.80 | 0.04294 | 1.8507 | 1.8507 | 1.9088 | 1.9088 | 1.9419 | 43.1× |
| $2\sqrt2$ | 0.04627 | **2.0000** | **2.0000** | 2.0000 | 2.0000 | 2.0000 | **43.2×** |

The last column compares the quantum price with measurement dependence, which sits on a different cut (settings against hidden variable). It is at least $19.5\times$ everywhere on $(2, 2\sqrt2]$; the minimum is at $S \approx 2.353$, where the linear piece hands over to $L_0$. With the numerical $\beta = \frac12$ slope it is at least $29.4\times$.

On the same cut between the labs, the right comparison is with the local model's price, the outcome correlation $I(a:b \mid X, Y)$ (`NOTE_bell_trial_prices.md`, Section 3). Quantum data processing gives $I(A:B) \ge I(a:b \mid X, Y)$ for every state in every dimension. Near $S = 2$ that bound is stronger than $L_{\text{alg}}$ (0.049 against 0.022 bits at $S = 2.05$), though its value comes from a numerical minimisation. The ratio of the quantum minimum to it is 4–5×.

---

## 4. Exact closed forms for all MABK and Svetlichny superdeterministic minima

Consider any $n$-party two-setting binary-outcome Bell functional $B = \sum_{x \in X} c_x\,\langle A_{x_1}^{(1)}\cdots A_{x_n}^{(n)}\rangle$ whose nonzero coefficients all have the **same magnitude** $|c_x| = c > 0$ on support $X \subseteq \{0,1\}^n$. Write $B_{\text{alg}} := |X| c$ for the algebraic maximum, $B_{\text{loc}} := \max_\lambda B(\lambda)$ for the local deterministic maximum, and
$$p_{\text{loc}} := \frac{1 + B_{\text{loc}}/B_{\text{alg}}}{2}, \qquad p_{\text{win}}(B) := \frac{1 + B/B_{\text{alg}}}{2}.$$

### Theorem 4.1 (Exact rate–distortion minimum for uniform-magnitude symmetric Bell games)
With settings $X$ uniform on the support and expected score $B \in [B_{\text{loc}}, B_{\text{alg}}]$:
1. **Universal lower bound:** every joint distribution $P_{X,\Lambda}$ with uniform $P_X$ achieving score $B$ satisfies
   $$I(X;\Lambda) \ge D_{\text{KL}}\!\big(p_{\text{win}}(B) \,\|\, p_{\text{loc}}\big) = p_{\text{win}}\log_2\frac{p_{\text{win}}}{p_{\text{loc}}} + (1-p_{\text{win}})\log_2\frac{1-p_{\text{win}}}{1-p_{\text{loc}}}.$$
2. **Exact attainability for all MABK ($M_n$, $n \ge 2$) and Svetlichny ($S_n$, $n \ge 3$):** equality is attained for every $B \in [B_{\text{loc}}, B_{\text{alg}}]$.

*Proof.*
1. Coarse-grain $\Lambda$ to local deterministic strategies (does not raise $I(X;\Lambda)$), and define the binary win indicator $W(x,\lambda) := \mathbf{1}\{\operatorname{sgn}(c_x)\,o_x(\lambda) = +1\}$. Since $B = B_{\text{alg}}(2\Pr_{P_{X,\Lambda}}(W=1) - 1)$, we have $\Pr_{P_{X,\Lambda}}(W=1) = p_{\text{win}}(B)$. Under the product distribution $P_X \otimes P_\Lambda$, every strategy $\lambda$ wins on at most a $p_{\text{loc}}$ fraction of $X$, so $q_0 := \Pr_{P_X\otimes P_\Lambda}(W=1) \le p_{\text{loc}} \le p_{\text{win}}(B)$. By data processing for KL divergence applied to $(X,\Lambda) \mapsto W$ and monotonicity of $q \mapsto D_{\text{KL}}(p_{\text{win}} \| q)$ for $q \le p_{\text{win}}$:
   $$I(X;\Lambda) = D(P_{X,\Lambda} \,\|\, P_X \otimes P_\Lambda) \ge D_{\text{KL}}(p_{\text{win}}(B) \,\|\, q_0) \ge D_{\text{KL}}(p_{\text{win}}(B) \,\|\, p_{\text{loc}}).$$
2. For attainability, it suffices that the symmetry group of local setting-relabellings and outcome sign-flips preserving the functional acts **transitively** on $X$: then every $x \in X$ has the same number of optimal strategies (those with win fraction $p_{\text{loc}}$) winning on $x$. Sampling $\Lambda$ uniformly among optimal strategies and, given $\Lambda = \lambda$, sampling $X$ uniformly from $\lambda$'s winning inputs with probability $p_{\text{win}}$ and losing inputs with probability $1 - p_{\text{win}}$ yields uniform $P_X$, score $B$, and $I(X;\Lambda) = D_{\text{KL}}(p_{\text{win}}(B) \,\|\, p_{\text{loc}})$.

   Transitivity for all $M_n$ and $S_n$ follows directly from $K_n + i K'_n = w\,P$ with $w = \big(\frac{1-i}{2}\big)^{n-1}$ and $P = \prod_{j=1}^n (A_0^{(j)} + i A_1^{(j)})$:
   - Applying $(A_0, A_1) \mapsto (A_1, -A_0)$ on any **pair** of parties multiplies $P$ by $(-i)^2 = -1$ (undone by flipping party 1's outcomes) and flips two setting bits — acting transitively on each fixed-parity support $X$ (odd $M_n$ and even $S_n$, where $|X| = 2^{n-1}$).
   - For full support $X = \{0,1\}^n$ (even $M_n$ and odd $S_n$), swapping $A_0^{(j)} \leftrightarrow A_1^{(j)}$ on one party $j$ and flipping $A_1^{(k)} \mapsto -A_1^{(k)}$ for all $k \neq j$ sends $P \mapsto i\bar P$; for even $M_n$, $\operatorname{Re}(w\cdot i\bar P) = (-1)^{(n-2)/2}\operatorname{Re}(w P)$, and for odd $S_n = 2\sqrt2\operatorname{Re}(e^{-i\pi/4} w P)$, $\operatorname{Re}(e^{-i\pi/4} w\cdot i\bar P) = (-1)^{(n-1)/2}\operatorname{Re}(e^{-i\pi/4} w P)$. Absorbing the sign flips any single setting bit $x_j$, giving transitivity on $\{0,1\}^n$. $\square$

### Exact closed forms and asymptotics at the quantum maximum

- **MABK $M_n$ ($n \ge 2$):** $B_{\text{loc}} = 2$, $B_{\text{alg}} = 2^{\lfloor n/2\rfloor + 1}$, $p_{\text{loc}} = \frac12 + 2^{-(\lfloor n/2\rfloor + 1)}$, $B_{\text{qm}} = 2^{(n+1)/2}$:
  - **Odd $n = 2k + 1$** ($p_{\text{win}} = 1$, GHZ paradox):
    $$I_{\min}(M_{2k+1}; B_{\text{qm}}) = \log_2\!\left(\frac{2^{k+1}}{2^k + 1}\right) = 1 - \log_2(1 + 2^{-k}) \;\xrightarrow{n\to\infty}\; 1\text{ bit}.$$
  - **Even $n = 2k$** ($p_{\text{win}} = \frac{2+\sqrt2}{4}$ independent of $k$):
    $$I_{\min}(M_{2k}; B_{\text{qm}}) = D_{\text{KL}}\!\left(\frac{2+\sqrt2}{4} \;\Big\|\; \frac{1}{2} + \frac{1}{2^{k+1}}\right) \;\xrightarrow{n\to\infty}\; 1 - h\!\left(\frac{2+\sqrt2}{4}\right) = 0.399124\dots\text{ bits}.$$
- **Svetlichny $S_n$ ($n \ge 3$):** $B_{\text{loc}} = 4$, $B_{\text{alg}} = 2^{\lfloor(n+1)/2\rfloor + 1}$, $B_{\text{qm}} = 2^{(n+2)/2}$. Thus $(p_{\text{loc}}, p_{\text{win}}(B_{\text{qm}}))$ for $S_n$ is **identical to $M_{n-1}$**.

This reproduces every Blahut–Arimoto number in `NOTE_bell_trial_prices.md` to $10^{-12}$, explains $S_3 = \text{CHSH}$ ($0.046274$) and $S_4 = M_3$ ($0.415037$), predicts $S_5 = M_4$ ($0.185122$) and $S_6 = M_5$ ($0.678072$), and explains the non-monotone quantum-to-superdeterministic ratios: because the quantum price grows linearly as $n$ bits while $I_{\min}$ saturates at $1$ bit (odd $M_n$) or $0.3991$ bits (even $M_n$), the ratio asymptotically **grows linearly** with $n$ along two alternating branches ($\sim n$ for odd $M_n$, $\sim 2.506\,n$ for even $M_n$).

---

## 5. Single-universe (algorithmic) deficit bound

In `CorrelationBudget.lean`, the deficit $\log_2|\Omega| - H(p)$ is a property of a distribution $p$ over initial configurations. For a **single fixed initial configuration** $\omega_0 \in \Omega$, the exact same per-trial price $D_{\text{KL}}(p_{\text{win}} \,\|\, p_{\text{loc}})$ governs the counting / algorithmic randomness deficiency.

### Theorem 5.1 (Finite Sanov count and single-universe algorithmic bound)
Let $\Omega$ be a finite state space bijectively decomposed as $\Omega \cong X^M \times \mathcal{W}$ (settings $x = (x_1,\dots,x_M) \in X^M$ and hidden-variable register $w \in \mathcal{W}$), and suppose trial $m$'s local deterministic strategy $\lambda_m = \lambda_m(w, x_1,\dots,x_{m-1})$ depends only on $w$ and strictly earlier settings (allowing arbitrary causal dependence on past trials, while forbidding trial $m$'s strategy from reading $x_m$). Define the empirical-violation event
$$E_S := \left\{\omega \in \Omega \;:\; \frac{1}{M}\sum_{m=1}^M W_m(\omega) \ge p_{\text{win}}(S)\right\}, \qquad W_m(\omega) := \mathbf{1}\{\lambda_m(\omega)\text{ wins on } x_m(\omega)\}.$$
Then for every $p_{\text{win}}(S) \in [p_{\text{loc}}, 1]$:
1. **Finite counting bound (Lean-ready, no uncomputable objects):**
   $$\frac{|E_S|}{|\Omega|} \le 2^{-M\,D_{\text{KL}}(p_{\text{win}}(S) \,\|\, p_{\text{loc}})} \qquad\Longleftrightarrow\qquad M\,D_{\text{KL}}(p_{\text{win}}(S) \,\|\, p_{\text{loc}}) \le \log_2\frac{|\Omega|}{|E_S|}.$$
2. **Single-universe algorithmic deficit bound:** for any computable dynamics $F : \Omega \to \Omega$ determining $(x, \lambda)$ from $\omega_0$, every single initial configuration $\omega_0 \in E_S$ satisfies
   $$M\,D_{\text{KL}}(p_{\text{win}}(S) \,\|\, p_{\text{loc}}) \le \underbrace{\log_2|\Omega| - K(\omega_0 \mid F, M, S)}_{\text{randomness deficiency }\delta(\omega_0)} + O(1),$$
   where $K$ is prefix-free Kolmogorov complexity. Moreover, for a computable bijection $F$, $\delta(F^t(\omega_0) \mid t) = \delta(\omega_0) \pm O(1)$. Without conditioning on $t$ the error is $O(K(t))$, which is at most $O(\log t)$.

*Proof.*
1. Under the uniform measure $\mu_{\text{unif}}$ on $\Omega \cong X^M \times \mathcal{W}$, conditioned on $(w, x_1,\dots,x_{m-1})$ the strategy $\lambda_m$ is fixed and $x_m$ is uniform on $X$, so $\Pr(W_m = 1 \mid w, x_{<m}) \le p_{\text{loc}}$. Hence for every $t \ge 0$,
   $$\mathbb{E}\big[e^{t W_m} \mid w, x_{<m}\big] \le p_{\text{loc}}\,e^t + (1 - p_{\text{loc}}).$$
   By the tower property, telescoping from $m = M$ down to $1$ gives $\mathbb{E}_{\mu_{\text{unif}}}[e^{t \sum_{m=1}^M W_m}] \le (p_{\text{loc}} e^t + 1 - p_{\text{loc}})^M$. Markov's inequality on $E_S$ yields
   $$\frac{|E_S|}{|\Omega|} = \mu_{\text{unif}}(E_S) \le e^{-t M p_{\text{win}}}(p_{\text{loc}} e^t + 1 - p_{\text{loc}})^M.$$
   Setting $e^t = \frac{p_{\text{win}}(1 - p_{\text{loc}})}{(1 - p_{\text{win}}) p_{\text{loc}}}$ (or letting $t \to \infty$ when $p_{\text{win}} = 1$) gives $\frac{|E_S|}{|\Omega|} \le 2^{-M\,D_{\text{KL}}(p_{\text{win}} \| p_{\text{loc}})}$.
2. Because $E_S$ is decidable given $(F, M, S)$, any $\omega_0 \in E_S$ can be described by its index inside $E_S$ in $\lceil\log_2|E_S|\rceil + O(1)$ bits, so $K(\omega_0 \mid F, M, S) \le \log_2|E_S| + O(1) \le \log_2|\Omega| - M\,D_{\text{KL}}(p_{\text{win}} \| p_{\text{loc}}) + O(1)$. $\square$

*Lean.* Part (1) is checked in `lean/BellCeilings/AdaptiveCount.lean`, in nats, for $\Omega = \mathcal{W} \times X^M$ (a bijection $\Omega \cong X^M \times \mathcal{W}$ carries the count over). There, trial $m$'s win indicator may read $w$ and the settings $x_1, \dots, x_m$ (`Causal`), and wins on at most a fraction $p_{\text{loc}}$ of the values of $x_m$ given the rest (`LocalFrac`). The proof is the exponential-moment bound $\sum_x \prod_m (\ell + (h - \ell) W_m) \le (|X|(\ell + (h-\ell)p_{\text{loc}}))^M$, by induction over trials (`sum_prod_adaptive_le`), followed by Markov's inequality: $(\ell, h) = (1, e^t)$ with the optimal $t$ for $p_{\text{win}} < 1$, and $(\ell, h) = (0, 1)$ for $p_{\text{win}} = 1$. `chsh_memory_count_le` and `ghz_memory_count_le` are the CHSH and three-party GHZ cases ($p_{\text{loc}} = 3/4$) with outcomes that read earlier settings. Part (1) is the Chernoff form of the standard bound for Bell tests with memory (Gill 2003; Elkouss and Wehner 2016 give sharper bounds of this kind). Memory buys nothing in the exponent: a memoryless strategy that wins on exactly a fraction $p_{\text{loc}}$ of the settings already reaches it, since the binomial tail is $2^{-M\,D_{\text{KL}}(p_{\text{win}} \| p_{\text{loc}}) + o(M)}$.

*(Scope note.)* The product-coordinate condition $\Omega \cong X^M \times \mathcal{W}$ is the exact single-universe analogue of the no-cross-reading hypothesis in `CorrelationBudget.lean`. If the setting map $\omega \mapsto (x_1,\dots,x_M)$ has non-uniform fibers under $\mu_{\text{unif}}$, the empirical setting-nonuniformity $M\,D_{\text{KL}}(\hat P_X \| U_X) \ge 0$ adds to the left-hand side and is likewise paid out of $\delta(\omega_0)$.

---

## 6. Lean status

- **Checked in Lean:** Theorem 3.1 for $\rho_A$ (`MixedMarginalPrice.lean`); Theorem 4.1, the lower bound for any game and its attainment for balanced covers, with CHSH as an instance (`GamePrice.lean`); Theorem 5.1(1) (`AdaptiveCount.lean`).
- **Ready for Lean:** Theorem 3.2 (eigenvalues $\pm 2\sqrt{1\pm c}$ of the two-qubit $\mathcal{B}$, termwise $Z_c(\beta) \le 4\cosh^2(\sqrt2\,\beta)$, Gibbs inequality), giving $I(A:B) \ge L_0(S)$ for all two-qubit mixed states with $S > 2$; balanced covers for the MABK and Svetlichny games (group transitivity on the support), which `game_price_attained` then turns into exact minima.
- **On paper, needing facts Mathlib lacks:** strong subadditivity (for the Jordan-block pinching lift of $I(A:B)$) and Golden–Thompson (for Lemma 3.3), both used in Theorem 3.5; Kolmogorov complexity, for Theorem 5.1(2).

## Sources

- **In this repository:** `notes/NOTE_bell_trial_prices.md`, `notes/NOTE_ceiling_theorem.md`, `notes/NOTE_multipartite_ceiling.md`, `lean/BellCeilings/MixedStateCHSH.lean`, `lean/BellCeilings/EntanglementPrice.lean`, `lean/BellCeilings/SuperdeterministicPrice.lean`, `lean/BellCeilings/GamePrice.lean`, `lean/BellCeilings/MixedMarginalPrice.lean`, `lean/BellCeilings/AdaptiveCount.lean`, `verification/emulators/mixed_quantum_price.py`.
- **Standard matrix / QIT inequalities used in Section 3:** Klein's inequality, Golden–Thompson inequality, strong subadditivity of von Neumann entropy (Lieb–Ruskai 1973), Jordan's lemma.
- **Bell tests with memory (Section 5):** R. D. Gill, "Time, finite statistics, and Bell's fifth position", arXiv:quant-ph/0301059 (2003); D. Elkouss and S. Wehner, npj Quantum Inf. 2, 16026 (2016), arXiv:1510.07233.
