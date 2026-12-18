# Tight Device-Independent Bounds on Multipartite Geometric Entanglement from MABK and Svetlichny Inequalities

Proofs: Neon. Companion to `NOTE_ceiling_theorem.md` (the bipartite CHSH case, $n = 2$). The audit summary is at the end.
17 December 2026; status updated 18 December 2026.

## Status

| Result | Status |
|---|---|
| Theorem 1, MABK ($n \ge 2$) and Svetlichny ($n \ge 3$) | Checked in Lean for pure states and for mixed states with a pure product reference state, for bipartitions that split the party order (`kronecker_mabk_gme_ceiling`, `kronecker_svetlichny_gme_ceiling`, `mixed_kronecker_mabk_gme_ceiling`, `mixed_kronecker_svetlichny_gme_ceiling`). On paper: other bipartitions (by permutation symmetry) and fidelity to a mixed biseparable state (Uhlmann). |
| Theorem 2A (pocket reduction) | Identity checked in Lean (`mabk_r_pocket_scale`, `mabk_r_pocket_cap`). The $p = 0$ corollary is known (Werner–Wolf; sharp form Nagata–Koashi–Imoto). |
| Theorem 2B (arbitrary-dimension lift) | On paper; audited. The bipartite case is in Lean. |
| Theorem 3 ($\phi_j = \pi/4$, all $n \ge 3$) | The scalar inequality after the GHZ-basis reduction is checked in Lean (`fixed_angle_mermin_ceiling`, `fixed_angle_mermin_tight`). The reduction itself is on paper; audited. |
| Conjecture 4 (all angles) | Open. No counterexample in numerical tests for $M_3$, $S_3$, $M_4$, $M_5$ and three qutrits. |

---

## Setup & Notation

Consider $n \ge 2$ parties with finite-dimensional Hilbert spaces $\mathcal{H}_1 \otimes \dots \otimes \mathcal{H}_n$, each measuring two $\pm 1$-valued Hermitian observables $A_0^{(j)}, A_1^{(j)}$ ($(A_x^{(j)})^2 = I$). Define the $n$-party Mermin–Ardehali–Belinskii–Klyshko (MABK) operators $K_n, K'_n$ compactly via the complex product
$$K_n + i K'_n \;:=\; \left(\frac{1 - i}{2}\right)^{n-1} \bigotimes_{j=1}^n \big(A_0^{(j)} + i A_1^{(j)}\big),$$
with $K_n, K'_n$ Hermitian. We normalize:
- **MABK operator:** $M_n := 2 K_n$ (local bound $L_n = 2$, biseparable bound $2^{n/2}$, quantum maximum $Q_n = 2^{(n+1)/2}$; for $n = 2$, $M_2 = \text{CHSH}$; for $n = 3$, $M_3 = A_0B_0C_1 + A_0B_1C_0 + A_1B_0C_0 - A_1B_1C_1$).
- **Svetlichny operator:** $S_n := 2(K_n + K'_n)$ (biseparable bound $2^{(n+1)/2}$, quantum maximum $2^{(n+2)/2}$; for $n = 3$, $S_3 = M_3 + M'_3$ with biseparable bound $4$ and quantum maximum $4\sqrt{2}$).

For any separability class $\mathcal{S}$ of pure states—specifically biseparable states ($\mathcal{S}_{\text{bisep}}$), $r$-separable states ($\mathcal{S}_{r\text{-sep}}$, products across $r$ disjoint party pockets), or fully separable states ($\mathcal{S}_{\text{full}} = \mathcal{S}_{n\text{-sep}}$)—the pure-state geometric measure of entanglement is
$$E_G^{\mathcal{S}}(\psi) \;:=\; 1 - \max_{|\phi\rangle \in \mathcal{S}} |\langle \phi | \psi \rangle|^2,$$
extended to mixed states $\rho$ by the convex roof $E_G^{\mathcal{S}}(\rho) := \inf_{\{r_k, \psi_k\}} \sum_k r_k E_G^{\mathcal{S}}(\psi_k)$. We write $E_G^{\text{GME}} := E_G^{\mathcal{S}_{\text{bisep}}}$ (genuine multipartite geometric entanglement) and $E_G^{\text{full}} := E_G^{\mathcal{S}_{\text{full}}}$.

---

## Theorem 1 ($n$-party GME ceiling; all dimensions; tight)

The recursive splitting of the MABK operator across bipartitions is standard (Collins, Gisin, Popescu, Roberts and Scarani, PRL 88, 170405 (2002)). What is new here is combining that splitting with the tight bipartite CHSH ceiling of `NOTE_ceiling_theorem.md`, which gives tight device-independent lower bounds on genuine multipartite geometric entanglement for all $n \ge 2$ (MABK) and all $n \ge 3$ (Svetlichny). The novelty is therefore inherited from the bipartite note.

Let $\rho$ be any state (pure or mixed) on $\mathbb{C}^{d_1} \otimes \dots \otimes \mathbb{C}^{d_n}$, and let $p = E_G^{\text{GME}}(\rho) \in [0, \frac{1}{2}]$ (or let $1 - p$ be the fidelity of $\rho$ to any fixed biseparable state $\sigma_S \otimes \sigma_{\bar{S}}$). Then for all $\pm 1$-valued observables:
$$M_n(\rho) \;\le\; 2^{n/2}\sqrt{1 + 4p(1-p)} \quad (n \ge 2), \qquad S_n(\rho) \;\le\; 2^{(n+1)/2}\sqrt{1 + 4p(1-p)} \quad (n \ge 3).$$
The Svetlichny bound requires $n \ge 3$. At $n = 2$, $S_2 = 2(A_0 B_1 + A_1 B_0)$ reaches $4 > 2^{3/2}$ on a product state, because $\|K_S \pm K'_S\|_\infty \le 2^{m/2}$ holds for $m \ge 2$ but fails at $m = 1$, where $\|A_0 + A_1\|_\infty$ can be $2 > \sqrt{2}$.

Equivalently, we obtain exact, tight, device-independent lower bounds on genuine multipartite geometric entanglement:
$$E_G^{\text{GME}}(\rho) \;\ge\; \frac{1 - \sqrt{2 - M_n(\rho)^2 / 2^n}}{2} \quad (n \ge 2,\; 2^{n/2} < M_n \le 2^{(n+1)/2}),$$
$$E_G^{\text{GME}}(\rho) \;\ge\; \frac{1 - \sqrt{2 - S_n(\rho)^2 / 2^{n+1}}}{2} \quad (n \ge 3,\; 2^{(n+1)/2} < S_n \le 2^{(n+2)/2}).$$
Both bounds are tight at every $p \in [0, \frac{1}{2}]$ (all $n \ge 2$ for $M_n$, all $n \ge 3$ for $S_n$). At the quantum maxima, $E_G^{\text{GME}} \ge \frac{1}{2}$, with equality for GHZ.

**Corollary (full separability).** Every fully separable state is biseparable ($\mathcal{S}_{\text{full}} \subseteq \mathcal{S}_{\text{bisep}}$), so $E_G^{\text{full}}(\rho) \ge E_G^{\text{GME}}(\rho)$. Theorem 1 therefore also gives a device-independent lower bound on $E_G^{\text{full}}(\rho)$ above the biseparable threshold, including $E_G^{\text{full}}(\rho) \ge \frac{1}{2}$ at the quantum maximum. It is weaker than the fully separable ceiling $f_{n,1}$ of Theorem 3. Conjecture 4 matters below the biseparable threshold $2^{n/2}$, where Theorem 1 says nothing.

**Comparison with Sun et al.** (*npj Quantum Inf.* 12, 128 (2026), arXiv:2312.02588). The closest comparable statements are in their supplementary notes:
- *Odd-$n$ MABK, trace distance (Supplementary note 3).* At the GHZ maximum they give $E_{\text{Tr}} \ge \frac12 - 2^{-(n+1)/2}$, hence $E_G \ge (\frac12 - 2^{-(n+1)/2})^2$ by their Table 1 rule $E_G \ge D_{\text{Tr}}^2$. That is $0.0625$ for $n = 3$ and $0.141$ for $n = 5$, against $\frac12$ here: 8× and 3.6× stronger. The ratio falls toward 2 as $n$ grows (2.6× at $n = 7$).
- *Three-qubit Mermin, GME concurrence (Supplementary note 7).* For qubit projective measurements they give $E_C^{(3)} \ge \sqrt2\,(\beta - f_{21}(\beta))/8$ with $f_{21}(\beta) = \beta/2 + \sqrt{4 - \beta^2/4}$. For pure three-qubit states $E_C^{(3)} = 2\sqrt{E_G^{\text{GME}}(1 - E_G^{\text{GME}})}$, so Theorem 1 reads $M_3 \le 2\sqrt2\sqrt{1 + C^2}$; with the chord $\sqrt{1 + C^2} \le 1 + (\sqrt2 - 1)C$ this gives $C \ge (M_3/(2\sqrt2) - 1)/(\sqrt2 - 1)$ for mixed states, in any dimension.

| $M_3$ | Sun et al. (qubits) | Theorem 1 (any dimension) | ratio |
|---|---|---|---|
| 3.0 | 0.031 | 0.146 | 4.7 |
| 3.5 | 0.138 | 0.573 | 4.2 |
| 4.0 | 0.354 | 1 (exact) | 2.8 |

The ratio tends to 4.8 just above the threshold $M_3 = 2\sqrt2$.

### Proof
1. **Exact complex splitting across every bipartition.** For any non-empty proper bipartition $S|\bar{S}$ of $\{1, \dots, n\}$ with $|S| = m$ and $|\bar{S}| = n - m$, the defining complex product is symmetric under party permutations and factors identically as
   $$K_n + i K'_n \;=\; \frac{1 - i}{2}\,(K_S + i K'_S) \otimes (K_{\bar{S}} + i K'_{\bar{S}}).$$
   Taking the real part gives $M_n = 2 K_n = K_S (K_{\bar{S}} + K'_{\bar{S}}) + K'_S (K_{\bar{S}} - K'_{\bar{S}})$. Since $\|K_S\|_\infty, \|K'_S\|_\infty \le 2^{(m-1)/2}$ and $\|K_{\bar{S}}\|_\infty, \|K'_{\bar{S}}\|_\infty \le 2^{(n-m-1)/2}$, define Hermitian contractions ($\|\hat{U}_x\|_\infty, \|\hat{V}_y\|_\infty \le 1$):
   $$\hat{U}_0 := \frac{K_S}{2^{(m-1)/2}}, \quad \hat{U}_1 := \frac{K'_S}{2^{(m-1)/2}}, \qquad \hat{V}_0 := \frac{K_{\bar{S}}}{2^{(n-m-1)/2}}, \quad \hat{V}_1 := \frac{K'_{\bar{S}}}{2^{(n-m-1)/2}}.$$
   Then $M_n$ reduces identically to a rescaled bipartite CHSH operator across $S|\bar{S}$:
   $$M_n \;=\; 2^{(n-2)/2}\,\big(\hat{U}_0 \hat{V}_0 + \hat{U}_0 \hat{V}_1 + \hat{U}_1 \hat{V}_0 - \hat{U}_1 \hat{V}_1\big) \;=\; 2^{(n-2)/2}\,\text{CHSH}_{S|\bar{S}}(\hat{U}, \hat{V}).$$
   For Svetlichny ($n \ge 3$), at least one side of any bipartition $S|\bar{S}$ has size $\ge 2$; without loss of generality take $|S| = m \ge 2$ and $|\bar{S}| = n - m \ge 1$. Multiplying the splitting identity by $(1 - i)$ gives $(K_n + K'_n) + i(K'_n - K_n) = -i(K_S + i K'_S)(K_{\bar{S}} + i K'_{\bar{S}})$, whose real part is $K_n + K'_n = K_S K'_{\bar{S}} + K'_S K_{\bar{S}}$. Since $m \ge 2$, $\|K_S \pm K'_S\|_\infty \le 2^{m/2}$, so $\tilde{U}_\pm := (K_S \pm K'_S)/2^{m/2}$ are Hermitian contractions, and we get
   $$S_n \;=\; 2(K_n + K'_n) \;=\; 2^{(n-1)/2}\,\big(\tilde{U}_+ \hat{V}_0 + \tilde{U}_+ \hat{V}_1 + \tilde{U}_- \hat{V}_1 - \tilde{U}_- \hat{V}_0\big) \;=\; 2^{(n-1)/2}\,\text{CHSH}_{S|\bar{S}}(\tilde{U}, \hat{V}).$$
2. **Contraction decomposition.** Any Hermitian contraction $\hat{U} = \sum_i \lambda_i |i\rangle\langle i|$ ($\lambda_i \in [-1, 1]$) is a convex combination of $\pm 1$-valued Hermitian observables: $\hat{U} = \mathbb{E}_{t \sim \text{Unif}[-1,1]}[\text{sgn}(\hat{U} - t)]$ (equivalently a finite convex combination of at most $d + 1$ involutions). By multilinearity of $\text{CHSH}_{S|\bar{S}}(\hat{U}, \hat{V})$, its expectation value on any state is a convex combination of bipartite CHSH expectations with $\pm 1$-valued observables on $\mathcal{H}_S$ and $\mathcal{H}_{\bar{S}}$.
3. **Apply the bipartite CHSH Ceiling Theorem.** Let $|\psi\rangle$ be pure, with optimal biseparable overlap $1 - p = |\langle \phi_S \otimes \phi_{\bar{S}} | \psi \rangle|^2$. Applying the theorem of `NOTE_ceiling_theorem.md` across the cut $S|\bar{S}$ bounds every term in the convex combination by $2\sqrt{1 + 4p(1-p)}$, giving $M_n(\psi) \le 2^{n/2}\sqrt{1 + 4p(1-p)}$ and $S_n(\psi) \le 2^{(n+1)/2}\sqrt{1 + 4p(1-p)}$.
4. **Mixed states & fixed-state fidelity.** Extend $f(p) = \sqrt{1 + 4p(1-p)}$ by $\sqrt{2}$ on $[\frac{1}{2}, 1]$; it stays concave and non-decreasing. Convex-roof + Jensen gives the mixed-state $E_G^{\text{GME}}$ bound, and Uhlmann purification across $(SE_1)|(\bar{S}E_2)$ gives the fixed-biseparable-state fidelity ceiling.
5. **Tightness.** On $n$ qubits, fix optimal MABK angles ($\phi_j = \pi/4$) on parties $1, \dots, n-1$, so $\hat{U}_0, \hat{U}_1$ act as orthogonal Paulis on the 2D subspace $\text{span}\{|\text{GHZ}^+_{n-1}\rangle, |\text{GHZ}^-_{n-1}\rangle\}$, and tilt party $n$'s angle $\phi_n(p)$ optimally for the state $|\psi_p\rangle = \sqrt{1-p}\,|\text{GHZ}^+_{n-1}\rangle|0\rangle + \sqrt{p}\,|\text{GHZ}^-_{n-1}\rangle|1\rangle$. Across $(1\dots n-1)|n$, its Schmidt weights are $1-p$ and $p$; across every other bipartition, the reduced state on any single party among $1\dots n-1$ is $\frac{1}{2} I_2$, so its overlap is at most $\frac{1}{2} \le 1-p$. Hence $E_G^{\text{GME}}(\psi_p) = p$ exactly, and $|\psi_p\rangle$ saturates both bounds at every $p \in [0, \frac{1}{2}]$. $\square$

---

## Theorem 2 ($r$-pocket reduction and arbitrary-dimension lift)

### Part A ($r$-pocket reduction)
For any partition of $\{1, \dots, n\}$ into $r \ge 2$ disjoint pockets $S_1 | \dots | S_r$ of sizes $m_1, \dots, m_r$ ($\sum m_a = n$; for example, an emulator that caps entanglement at $k$-qubit pockets has $r = \lceil n/k \rceil$):
$$M_n \;=\; 2^{(n - r)/2}\, M_r\big(\hat{U}^{(1)}, \dots, \hat{U}^{(r)}\big), \qquad S_n \;=\; 2^{(n - r)/2}\, S_r\big(\hat{U}^{(1)}, \dots, \hat{U}^{(r)}\big),$$
where $\hat{U}_0^{(a)} = K_{S_a}/2^{(m_a-1)/2}, \hat{U}_1^{(a)} = K'_{S_a}/2^{(m_a-1)/2}$ are Hermitian contractions on pocket $S_a$.

*Proof:* Immediate from $K_n + i K'_n = \left(\frac{1-i}{2}\right)^{r-1} \bigotimes_{a=1}^r (K_{S_a} + i K'_{S_a}) = 2^{(n-r)/2}\left(\frac{1-i}{2}\right)^{r-1} \bigotimes_{a=1}^r (\hat{U}_0^{(a)} + i \hat{U}_1^{(a)})$. $\square$

**The case $p = 0$ (known).** At $p = 0$ the reduction gives $M_n \le 2^{(n-r+2)/2} = 2^{-(r-1)/2}\,Q_n$. This is the Werner–Wolf (2001) bound for $r$-separable states (see also Gühne, Tóth and Briegel, New J. Phys. 7, 229 (2005), for $k$-producibility); Theorem 2A only extends the reduction to $p > 0$. The bound is not sharp when two or more pockets contain several parties. The sharp bound is due to Nagata, Koashi and Imoto (PRL 89, 260401 (2002)). It depends on the number $r_1$ of single-party pockets and $r_{\ge 2} = r - r_1$ of multi-party pockets: for $r_{\ge 2} \ge 1$, $|M_n| \le 2^{(n - 2r_{\ge 2} - r_1 + 3)/2}$, so each additional multi-party pocket costs a factor of $2$ rather than $\sqrt{2}$. Numerical maxima agree with this formula on 11 partitions with $n = 4$–$6$ (audit). For an emulator with equal pockets of $k \ge 2$ qubits the cap is $2^{-(r-1)}Q_n$; for $n = 6$ and three 2-qubit pockets, $2.83$ against $Q_6 = 11.3$.

### Part B (arbitrary-dimension lift)
The technique is standard: Jordan block-diagonalization of two-setting Bell operators (e.g. Pironio et al., New J. Phys. 11, 045021 (2009); Sun et al. (2026)) combined with the distance-to-the-separable-cone argument of Zhu, Zhang and Ma (arXiv:2303.08407), which is also steps 3–5 of `NOTE_ceiling_theorem.md`. It applies to every separability class closed under local projections.
Let $\mathcal{B}$ be any $n$-party, 2-setting Bell operator, and let $\mathcal{S}$ be any separability class closed under local tensor-product projections (fully separable, biseparable, $r$-separable, or $k$-producible). Suppose $f(q)$ is concave and non-decreasing on $[0, 1]$ and satisfies $|\langle \hat{\psi} | \mathcal{B} | \hat{\psi} \rangle| \le f(E_G^{\mathcal{S}}(\hat{\psi}))$ for all $n$-qubit pure states $|\hat{\psi}\rangle \in (\mathbb{C}^2)^{\otimes n}$. Then for **every state $\rho$ in arbitrary finite dimension $\mathbb{C}^{d_1} \otimes \dots \otimes \mathbb{C}^{d_n}$**,
$$\big|\text{Tr}(\rho \mathcal{B})\big| \;\le\; f\!\big(E_G^{\mathcal{S}}(\rho)\big),$$
and if $\rho$ has fidelity $\ge 1-p$ to a fixed state in $\mathcal{S}$, then $|\text{Tr}(\rho\mathcal{B})| \le f(p)$.

*Proof:* For a pure state $|\psi\rangle$ with $|\langle \phi | \psi \rangle|^2 = 1-p$ ($|\phi\rangle \in \mathcal{S}$), write $|\psi\rangle = \sqrt{1-p}\,|\phi\rangle + |\psi_\perp\rangle$ with $\|\psi_\perp\|^2 = p$. By Jordan's lemma on each party, $\mathcal{B}$ block-diagonalizes into $n$-qubit blocks with local tensor-product projectors $\Pi_{\boldsymbol{\alpha}} = \bigotimes_{j=1}^n P_{\alpha_j}^{(j)}$. Let $|\psi_{\boldsymbol{\alpha}}\rangle = \Pi_{\boldsymbol{\alpha}}|\psi\rangle$, $w_{\boldsymbol{\alpha}} = \|\psi_{\boldsymbol{\alpha}}\|^2$, and $|\hat{\psi}_{\boldsymbol{\alpha}}\rangle = |\psi_{\boldsymbol{\alpha}}\rangle / \sqrt{w_{\boldsymbol{\alpha}}}$. Since $\mathcal{S}$ is invariant under local projections, $\sqrt{1-p}\,\Pi_{\boldsymbol{\alpha}}|\phi\rangle$ lies in the cone $\mathbb{C}\cdot\mathcal{S}$ inside block $\boldsymbol{\alpha}$. Minimizing $\|\sqrt{w_{\boldsymbol{\alpha}}}|\hat{\psi}_{\boldsymbol{\alpha}}\rangle - \lambda |\chi\rangle\|^2$ over unit $|\chi\rangle \in \mathcal{S}$ and $\lambda \in \mathbb{C}$ gives exactly $w_{\boldsymbol{\alpha}} E_G^{\mathcal{S}}(\hat{\psi}_{\boldsymbol{\alpha}})$, so
$$w_{\boldsymbol{\alpha}}\, E_G^{\mathcal{S}}(\hat{\psi}_{\boldsymbol{\alpha}}) \;\le\; \big\| \Pi_{\boldsymbol{\alpha}}|\psi\rangle - \sqrt{1-p}\,\Pi_{\boldsymbol{\alpha}}|\phi\rangle \big\|^2 \;=\; \|\Pi_{\boldsymbol{\alpha}}|\psi_\perp\rangle\|^2.$$
Summing over $\boldsymbol{\alpha}$ gives $\sum_{\boldsymbol{\alpha}} w_{\boldsymbol{\alpha}} E_G^{\mathcal{S}}(\hat{\psi}_{\boldsymbol{\alpha}}) \le \|\psi_\perp\|^2 = p$. By Jensen's inequality on concave non-decreasing $f$, $|\langle \psi | \mathcal{B} | \psi \rangle| \le \sum_{\boldsymbol{\alpha}} w_{\boldsymbol{\alpha}} f(E_G^{\mathcal{S}}(\hat{\psi}_{\boldsymbol{\alpha}})) \le f(p)$. Mixed states follow by convex-roof + Jensen (and fixed-state fidelity by Uhlmann purification). $\square$

---

## Theorem 3 (fixed-angle fully separable ceiling) and Conjecture 4 (all angles)

For $n \ge 3$ and fully separable states ($E_G^{\text{full}}$, $r = n$), define the piecewise concave ceiling with local bound $L$, quantum maximum $Q$, ratio $\kappa = Q/L$, and tangent point $p^* = \frac{1}{\kappa^2 + 1}$:
$$F_{L,Q}(p) \;:=\; \begin{cases} L + L(\kappa^2 - 1)\,p, & 0 \le p \le \dfrac{1}{\kappa^2 + 1}, \\[6pt] 2Q\sqrt{p(1-p)}, & \dfrac{1}{\kappa^2 + 1} \le p \le \dfrac{1}{2}, \\[6pt] Q, & \dfrac{1}{2} \le p \le 1. \end{cases}$$
Concretely:
- **$M_n$ ($n \ge 3$, $L = 2, Q = 2^{(n+1)/2}, \kappa^2 = 2^{n-1}$):**
  $$f_{n,1}(p) \;=\; \begin{cases} 2 + (2^n - 2)\,p, & 0 \le p \le \dfrac{1}{2^{n-1}+1}, \\[4pt] 2^{(n+3)/2}\sqrt{p(1-p)}, & \dfrac{1}{2^{n-1}+1} \le p \le \dfrac{1}{2}, \end{cases}$$
  inverting to:
  $$E_G^{\text{full}}(\rho) \;\ge\; \begin{cases} \dfrac{M_n - 2}{2^n - 2}, & 2 \le M_n \le \dfrac{2^{n+1}}{2^{n-1}+1}, \\[6pt] \dfrac{1 - \sqrt{1 - M_n^2/2^{n+1}}}{2}, & \dfrac{2^{n+1}}{2^{n-1}+1} \le M_n \le 2^{(n+1)/2}. \end{cases}$$
- **$S_3$ ($L = 4, Q = 4\sqrt{2}, \kappa^2 = 2$):**
  $$g_{3,1}(p) \;=\; \begin{cases} 4 + 4p, & 0 \le p \le \dfrac{1}{3}, \\[4pt] 8\sqrt{2}\,\sqrt{p(1-p)}, & \dfrac{1}{3} \le p \le \dfrac{1}{2}. \end{cases}$$

**Tightness.** At $\phi_j = \pi/4$ the bound is attained on $[p^*, \frac{1}{2}]$ by the $n$-qubit generalized GHZ state $\sqrt{1-p}|0\rangle^{\otimes n} + \sqrt{p}|1\rangle^{\otimes n}$. On $[0, p^*]$ no qubit state attains it at these settings: a product state reaches only $2\cdot 2^{-(n-1)/2}$. Attaining it on $[0, p^*]$ in $d \ge 4$ or with mixed states, by combining the classical product state at $p = 0$ with the $p = p^*$ generalized GHZ state in two Jordan blocks, is proposed but has not been checked.

### Theorem 3 ($\phi_1 = \dots = \phi_n = \pi/4$, all $n \ge 3$)
Theorem 3 is a bound at fixed measurements, the standard orthogonal MABK angles $\phi_j = \pi/4$. Lifting it to all measurements is Conjecture 4.

For every $n \ge 3$ and every $n$-qubit state $|\psi\rangle$ with $E_G^{\text{full}}(\psi) = p$, at the standard MABK angles $\phi_1 = \dots = \phi_n = \pi/4$:
$$\big|\langle \psi | M_n(\tfrac{\pi}{4}, \dots, \tfrac{\pi}{4}) | \psi \rangle\big| \;\le\; f_{n,1}(p).$$

*Proof (Legendre duality).* Since $f_{n,1}$ is concave, the bound is equivalent to $\lambda_{\max}(M_n + \mu|\phi\rangle\langle\phi|) \le f_{n,1}^*(\mu) = \max\big(2 + \mu,\; \frac{\mu + \sqrt{4Q_n^2 + \mu^2}}{2}\big)$ for every $\mu \ge 0$ and every unit product state $|\phi\rangle = \bigotimes_{j=1}^n (\cos\theta_j|0\rangle + e^{i\alpha_j}\sin\theta_j|1\rangle)$. At $\phi_j = \pi/4$, $M_n = Q_n(|\text{GHZ}_+\rangle\langle\text{GHZ}_+| - |\text{GHZ}_-\rangle\langle\text{GHZ}_-|)$ has rank 2 with eigenvalues $\pm Q_n$ and all other eigenvalues $0$. Let $u = \prod \cos\theta_j \ge 0$ and $v = \prod \sin\theta_j \ge 0$; by the generalized AM–GM inequality, $u^{2/n} + v^{2/n} \le 1$, so we may write $u \le x^n, v \le y^n$ with $x^2 + y^2 = 1$ ($x, y \ge 0$). The rank-1 secular function at $\lambda > Q_n$ is
$$F(\lambda) \;=\; \frac{1}{\lambda} + \frac{Q_n}{\lambda(\lambda^2 - Q_n^2)}\big(Q_n(u^2 + v^2) + 2\lambda u v\cos\gamma\big) \;\le\; \frac{1}{\lambda} + \frac{Q_n}{\lambda(\lambda^2 - Q_n^2)}\big(Q_n(x^{2n} + y^{2n}) + 2\lambda x^n y^n\big).$$
For $0 < \mu \le \mu_c = 2^n - 2$, take $\lambda = \frac{\mu + \sqrt{4Q_n^2 + \mu^2}}{2} \in (Q_n, 2^n]$, which satisfies $\frac{\lambda}{\lambda^2 - Q_n^2} = \frac{1}{\mu}$. Then $F(\lambda) \le \frac{1}{\mu}$ iff $Q_n(x^{2n} + y^{2n}) + 2\lambda x^n y^n \le Q_n$, i.e. $2\lambda x^n y^n \le Q_n(1 - x^{2n} - y^{2n})$. Since $(x^2 + y^2)^n = 1$, every cross term $\binom{n}{j} x^{2j} y^{2(n-j)}$ ($1 \le j \le n-1$) pairs with $\binom{n}{n-j} x^{2(n-j)} y^{2j}$ and satisfies $x^{2j} y^{2(n-j)} + x^{2(n-j)} y^{2j} \ge 2 x^n y^n$ by AM–GM; summing over $1 \le j \le n-1$ yields
$$1 - x^{2n} - y^{2n} \;\ge\; (2^n - 2)\, x^n y^n.$$
Since $2\lambda / Q_n \le 2 \cdot 2^n / 2^{(n+1)/2} = 2^{(n+1)/2} \le 2^n - 2$ for every $n \ge 3$ ($n=3: 4 \le 6$; $n=4: 4\sqrt{2} \le 14$; $n \ge 5: 2^{(n+1)/2} < 2^n - 2$), we obtain $F(\lambda) \le \frac{1}{\mu}$ for all $\mu \in (0, \mu_c]$. For $\mu > \mu_c$, take $\lambda = 2 + \mu > 2^n$; then $F(\lambda) \le \frac{1}{\lambda - 2}$ holds iff
$$Q_n^2(x^{2n} + y^{2n}) + 2\lambda Q_n x^n y^n \;\le\; \frac{2(\lambda^2 - Q_n^2)}{\lambda - 2}.$$
At $\lambda = 2^n = Q_n^2/2$, the RHS equals $Q_n^2$, so the inequality holds by the $\mu = \mu_c$ case above. Differentiating RHS minus LHS with respect to $\lambda$ gives
$$\frac{\partial}{\partial\lambda}\!\left[\frac{2(\lambda^2 - Q_n^2)}{\lambda - 2} - 2\lambda Q_n x^n y^n\right] \;=\; 2 + \frac{2(Q_n^2 - 4)}{(\lambda - 2)^2} - 2 Q_n x^n y^n \;\ge\; 2 - 2\cdot 2^{(n+1)/2}\cdot 2^{-n} \;=\; 2 - 2^{(3-n)/2} \;\ge\; 0$$
for all $n \ge 3$ (using $x^n y^n \le 2^{-n}$ and $Q_n^2 = 2^{n+1} > 4$). Hence $F(\lambda) \le \frac{1}{\lambda - 2}$ holds for all $\lambda \ge 2^n$ and all $n \ge 3$. $\square$

### Conjecture 4 (arbitrary measurement angles)
We conjecture that $M_n(\rho) \le f_{n,1}(E_G^{\text{full}}(\rho))$ for all $n \ge 3$, and $S_3(\rho) \le g_{3,1}(E_G^{\text{full}}(\rho))$, for all measurement angles $(\phi_1, \dots, \phi_n)$, not only $\phi_j = \pi/4$. By Theorem 2B this would extend to all dimensions and mixed states.

**Numerical evidence.**
1. *Legendre dual check over all angles $(\phi_1, \dots, \phi_n) \in [0, \frac{\pi}{2}]^n$ and all product states.* The maximum of $\lambda_{\max}(B + \mu|\phi\rangle\langle\phi|) - f^*(\mu)$ is zero to numerical precision (gap at most $10^{-9}$, the size of the optimizer's error) for $M_3$ ($\mu_c = 6$), $S_3$ ($\mu_c = 4$), $M_4$ ($\mu_c = 14$) and $M_5$, with $\mu$ from $0.5$ to $30$. The dual bound is attained and never exceeded.
2. *Direct optimization.* On 5,000 random three-qubit states plus 40 Nelder–Mead searches on $\text{value} - \text{bound}(p)$, the largest excess is $-0.0176$ for $M_3$ against $f_{3,1}$ and $-0.0065$ for $S_3$ against $g_{3,1}$. In a second test with all settings optimized and $E_G^{\text{full}}$ computed by alternating optimization (150 states each for $M_3$ and $S_3$, 40 for $M_4$, and 30 each for $M_3$ and $S_3$ on three qutrits with $\pm1$ qutrit observables), no value exceeds the bound by more than $10^{-4}$. The largest values sit at product states ($M$ at the local bound, $E_G = 0$).
3. *Supporting operator inequality.* To $10^{-6}$, over all angles and product states,
   $$\max_{|\phi\rangle \in \mathcal{S}_{\text{full}},\, \phi_j} \langle \phi | O^2 + \mu_c O | \phi \rangle \;=\; Q^2 \qquad \text{for } (O, \mu_c, Q^2) \in \{(M_3, 6, 16),\; (S_3, 4, 32),\; (M_4, 14, 32)\}.$$

**Open step.** Extend the rank-2 proof of Theorem 3 to arbitrary angles. There all $2^{n-1}$ symmetric blocks $\pm r_k$ are nonzero, and the condition to show is $F(\lambda) - \frac{1}{\mu} = \frac{1}{\mu} \sum_k \frac{p_k r_k^2 + \mu m_k - Q^2 p_k}{\lambda^2 - r_k^2} \le 0$.

---

## Audit summary (17 December 2026)

Every proof step was checked by hand, and the identities and bounds numerically, for random qubit and qutrit observables, random cuts and $n = 3$–$5$.
- **Theorem 1:** correct and tight. The splitting identities hold to $10^{-15}$. $E_G^{\text{GME}}(\psi_p) = p$ exactly for the tightness state, and with optimized settings the maxima of $M_n$ and $S_n$ equal the bound to four decimals at $p = 0.05, 0.2, 0.35, 0.5$ for $n = 3, 4$. No violations on random three-qubit, four-qubit and three-qutrit states. The audit found that the Svetlichny half fails at $n = 2$ and that its proof needs the side with $m \ge 2$ in the $\tilde U$ role; both are fixed above.
- **Theorem 2A:** the identity is the standard MABK recursion. The $p = 0$ corollary was first stated as new; it is the Werner–Wolf bound, and the sharp form is Nagata–Koashi–Imoto. The text above now says so.
- **Theorem 2B:** correct.
- **Theorem 3:** correct; every step checked. This includes the crossing point $\mu_c = 2^n - 2$ (from $\mu_c^2 + 4Q_n^2 = (2^n + 2)^2$), the rank-2 secular function (derived independently), the AM–GM reduction, the pairing bound, and the two conditions on $\lambda$.
- **Conjecture 4:** no counterexample (evidence above).
- **Novelty:** Theorem 1 inherits its novelty from the bipartite ceiling; Theorem 2 is standard. The piecewise fully separable ceiling $f_{n,1}$ (Theorem 3 and Conjecture 4) is the most original part.
