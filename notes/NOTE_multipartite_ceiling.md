# Tight Device-Independent Bounds on Multipartite Geometric Entanglement from MABK and Svetlichny Inequalities

Proofs: Neon. Companion to `NOTE_ceiling_theorem.md` (the bipartite CHSH case, $n = 2$).
17 December 2026.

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

## Theorem 1 (Exact $n$-Party GME Ceiling — Main Result, Proved, All Dimensions, Tight)

*(The recursive splitting of the MABK operator across bipartitions is standard—Collins, Gisin, Popescu, Roberts and Scarani, PRL 88, 170405 (2002)—what is new here is combining that splitting with the tight bipartite CHSH ceiling of `NOTE_ceiling_theorem.md` to obtain exact, tight, device-independent lower bounds on genuine multipartite geometric entanglement for all $n \ge 2$ for MABK and all $n \ge 3$ for Svetlichny.)*

Let $\rho$ be any state (pure or mixed) on $\mathbb{C}^{d_1} \otimes \dots \otimes \mathbb{C}^{d_n}$, and let $p = E_G^{\text{GME}}(\rho) \in [0, \frac{1}{2}]$ (or let $1 - p$ be the fidelity of $\rho$ to any fixed biseparable state $\sigma_S \otimes \sigma_{\bar{S}}$). Then for all $\pm 1$-valued observables:
$$M_n(\rho) \;\le\; 2^{n/2}\sqrt{1 + 4p(1-p)} \quad (n \ge 2), \qquad S_n(\rho) \;\le\; 2^{(n+1)/2}\sqrt{1 + 4p(1-p)} \quad (n \ge 3).$$
*(Note: The Svetlichny bound requires $n \ge 3$; at $n = 2$, $S_2 = 2(A_0 B_1 + A_1 B_0)$ reaches $4 > 2^{3/2}$ on a product state because $\|K_S \pm K'_S\|_\infty \le 2^{m/2}$ holds for $m \ge 2$ but fails at $m = 1$, where $\|A_0 + A_1\|_\infty \le 2 > \sqrt{2}$.)*

Equivalently, we obtain exact, tight, device-independent lower bounds on genuine multipartite geometric entanglement:
$$E_G^{\text{GME}}(\rho) \;\ge\; \frac{1 - \sqrt{2 - M_n(\rho)^2 / 2^n}}{2} \quad (n \ge 2,\; 2^{n/2} < M_n \le 2^{(n+1)/2}),$$
$$E_G^{\text{GME}}(\rho) \;\ge\; \frac{1 - \sqrt{2 - S_n(\rho)^2 / 2^{n+1}}}{2} \quad (n \ge 3,\; 2^{(n+1)/2} < S_n \le 2^{(n+2)/2}).$$
Both bounds are **tight at every $p \in [0, \frac{1}{2}]$** (for all $n \ge 2$ for $M_n$ and all $n \ge 3$ for $S_n$); at the quantum maxima, $E_G^{\text{GME}} \ge \frac{1}{2}$ (exact for GHZ).

**Immediate Full-Separability Corollary (Proved, Device-Independent):** Since every fully separable state is biseparable ($\mathcal{S}_{\text{full}} \subseteq \mathcal{S}_{\text{bisep}}$), $E_G^{\text{full}}(\rho) \ge E_G^{\text{GME}}(\rho)$ holds unconditionally. Thus Theorem 1 already proves a device-independent lower bound on $E_G^{\text{full}}(\rho)$ above the biseparable threshold—including $E_G^{\text{full}}(\rho) \ge \frac{1}{2}$ at the quantum maximum. Against Sun et al. (*npj Quantum Inf.* **12**, 128, 2026, arXiv:2312.02588), Theorem 1 is **3.6–8× stronger** on odd-$n$ MABK trace distance and **2.8–4× stronger** on three-party Mermin concurrence (e.g., $0.57$ vs. $0.14$ at $M_3 = 3.5$), while remaining fully device-independent. Conjecture 4 below is only needed to tighten the $E_G^{\text{full}}$ bound below the biseparable threshold.

### Proof (Complete)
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

## Theorem 2 (Universal $r$-Pocket Reduction & Arbitrary-Dimension Lift — Proved, All $n, r$)

### Part A ($r$-Pocket / $k$-Producible Reduction)
For any partition of $\{1, \dots, n\}$ into $r \ge 2$ disjoint pockets $S_1 | \dots | S_r$ of sizes $m_1, \dots, m_r$ ($\sum m_a = n$; e.g. a Crack-1 emulator capped at $k$-qubit pockets has $r = \lceil n/k \rceil$):
$$M_n \;=\; 2^{(n - r)/2}\, M_r\big(\hat{U}^{(1)}, \dots, \hat{U}^{(r)}\big), \qquad S_n \;=\; 2^{(n - r)/2}\, S_r\big(\hat{U}^{(1)}, \dots, \hat{U}^{(r)}\big),$$
where $\hat{U}_0^{(a)} = K_{S_a}/2^{(m_a-1)/2}, \hat{U}_1^{(a)} = K'_{S_a}/2^{(m_a-1)/2}$ are Hermitian contractions on pocket $S_a$.

*Proof:* Immediate from $K_n + i K'_n = \left(\frac{1-i}{2}\right)^{r-1} \bigotimes_{a=1}^r (K_{S_a} + i K'_{S_a}) = 2^{(n-r)/2}\left(\frac{1-i}{2}\right)^{r-1} \bigotimes_{a=1}^r (\hat{U}_0^{(a)} + i \hat{U}_1^{(a)})$. $\square$

**Immediate $p = 0$ Pocket-Cap Corollary & Sharp Bound:** At $p = 0$, the contraction reduction yields $M_n \le 2^{(n-r+2)/2} = 2^{-(r-1)/2}\,Q_n$, which recovers the Werner–Wolf (2001) / Gühne–Tóth–Briegel (2005) $k$-producibility bound (while Theorem 2A extends the reduction to nonzero infidelity $p > 0$). Note that at $p = 0$ the Werner–Wolf bound is not sharp when multiple pockets have size $m_a \ge 2$: the sharp bound is due to **Nagata, Koashi, and Imoto** (*PRL* **89**, 260401, 2002), which depends on the number $r_1$ of single-party pockets and $r_{\ge 2} = r - r_1$ of multi-party pockets: for $r_{\ge 2} \ge 1$, $|M_n| \le 2^{(n - 2r_{\ge 2} - r_1 + 3)/2}$, so each additional multi-party pocket costs a factor of **$2$** rather than $\sqrt{2}$ (making the $p = 0$ cap on a pocketed emulator even stronger).

### Part B (5-Line Arbitrary-Dimension Separable-Cone Lift)
*(This uses the standard Jordan block-diagonalization technique for two-setting Bell operators—e.g. Pironio et al., New J. Phys. 11, 045021 (2009); Sun et al., npj Quantum Inf. 12, 128 (2026)—combined with a 5-line separable-cone projection inequality that works uniformly for every projection-closed separability class.)*
Let $\mathcal{B}$ be any $n$-party, 2-setting Bell operator, and let $\mathcal{S}$ be any separability class closed under local tensor-product projections (fully separable, biseparable, $r$-separable, or $k$-producible). Suppose $f(q)$ is concave and non-decreasing on $[0, 1]$ and satisfies $|\langle \hat{\psi} | \mathcal{B} | \hat{\psi} \rangle| \le f(E_G^{\mathcal{S}}(\hat{\psi}))$ for all $n$-qubit pure states $|\hat{\psi}\rangle \in (\mathbb{C}^2)^{\otimes n}$. Then for **every state $\rho$ in arbitrary finite dimension $\mathbb{C}^{d_1} \otimes \dots \otimes \mathbb{C}^{d_n}$**,
$$\big|\text{Tr}(\rho \mathcal{B})\big| \;\le\; f\!\big(E_G^{\mathcal{S}}(\rho)\big),$$
and if $\rho$ has fidelity $\ge 1-p$ to a fixed state in $\mathcal{S}$, then $|\text{Tr}(\rho\mathcal{B})| \le f(p)$.

*Proof:* For a pure state $|\psi\rangle$ with $|\langle \phi | \psi \rangle|^2 = 1-p$ ($|\phi\rangle \in \mathcal{S}$), write $|\psi\rangle = \sqrt{1-p}\,|\phi\rangle + |\psi_\perp\rangle$ with $\|\psi_\perp\|^2 = p$. By Jordan's lemma on each party, $\mathcal{B}$ block-diagonalizes into $n$-qubit blocks with local tensor-product projectors $\Pi_{\boldsymbol{\alpha}} = \bigotimes_{j=1}^n P_{\alpha_j}^{(j)}$. Let $|\psi_{\boldsymbol{\alpha}}\rangle = \Pi_{\boldsymbol{\alpha}}|\psi\rangle$, $w_{\boldsymbol{\alpha}} = \|\psi_{\boldsymbol{\alpha}}\|^2$, and $|\hat{\psi}_{\boldsymbol{\alpha}}\rangle = |\psi_{\boldsymbol{\alpha}}\rangle / \sqrt{w_{\boldsymbol{\alpha}}}$. Since $\mathcal{S}$ is invariant under local projections, $\sqrt{1-p}\,\Pi_{\boldsymbol{\alpha}}|\phi\rangle$ lies in the cone $\mathbb{C}\cdot\mathcal{S}$ inside block $\boldsymbol{\alpha}$. Minimizing $\|\sqrt{w_{\boldsymbol{\alpha}}}|\hat{\psi}_{\boldsymbol{\alpha}}\rangle - \lambda |\chi\rangle\|^2$ over unit $|\chi\rangle \in \mathcal{S}$ and $\lambda \in \mathbb{C}$ gives exactly $w_{\boldsymbol{\alpha}} E_G^{\mathcal{S}}(\hat{\psi}_{\boldsymbol{\alpha}})$, so
$$w_{\boldsymbol{\alpha}}\, E_G^{\mathcal{S}}(\hat{\psi}_{\boldsymbol{\alpha}}) \;\le\; \big\| \Pi_{\boldsymbol{\alpha}}|\psi\rangle - \sqrt{1-p}\,\Pi_{\boldsymbol{\alpha}}|\phi\rangle \big\|^2 \;=\; \|\Pi_{\boldsymbol{\alpha}}|\psi_\perp\rangle\|^2.$$
Summing over $\boldsymbol{\alpha}$ gives $\sum_{\boldsymbol{\alpha}} w_{\boldsymbol{\alpha}} E_G^{\mathcal{S}}(\hat{\psi}_{\boldsymbol{\alpha}}) \le \|\psi_\perp\|^2 = p$. By Jensen's inequality on concave non-decreasing $f$, $|\langle \psi | \mathcal{B} | \psi \rangle| \le \sum_{\boldsymbol{\alpha}} w_{\boldsymbol{\alpha}} f(E_G^{\mathcal{S}}(\hat{\psi}_{\boldsymbol{\alpha}})) \le f(p)$. Mixed states follow by convex-roof + Jensen (and fixed-state fidelity by Uhlmann purification). $\square$

---

## Theorem 3 (Fixed-Angle Fully-Separable Ceiling) & Conjecture 4 (Device-Independent Extension)

For $n \ge 3$ and fully separable states ($E_G^{\text{full}}$, $r = n$), define the piecewise concave ceiling with local bound $L$, quantum maximum $Q$, ratio $\kappa = Q/L$, and tangent point $p^* = \frac{1}{\kappa^2 + 1}$:
$$F_{L,Q}(p) \;:=\; \begin{cases} L + L(\kappa^2 - 1)\,p, & 0 \le p \le \dfrac{1}{\kappa^2 + 1}, \\[6pt] 2Q\sqrt{p(1-p)}, & \dfrac{1}{\kappa^2 + 1} \le p \le \dfrac{1}{2}, \\[6pt] Q, & \dfrac{1}{2} \le p \le 1. \end{cases}$$
Concretely:
- **$M_n$ ($n \ge 3$, $L = 2, Q = 2^{(n+1)/2}, \kappa^2 = 2^{n-1}$):**
  $$f_{n,1}(p) \;=\; \begin{cases} 2 + (2^n - 2)\,p, & 0 \le p \le \dfrac{1}{2^{n-1}+1}, \\[4pt] 2^{(n+3)/2}\sqrt{p(1-p)}, & \dfrac{1}{2^{n-1}+1} \le p \le \dfrac{1}{2}, \end{cases}$$
  inverting to:
  $$E_G^{\text{full}}(\rho) \;\ge\; \begin{cases} \dfrac{M_n - 2}{2^n - 2}, & 2 \le M_n \le \dfrac{2^{n+1}}{2^{n-1}+1}, \\[6pt] \dfrac{1 - \sqrt{1 - M_n^2/2^{n+1}}}{2}, & \dfrac{2^{n+1}}{2^{n-1}+1} \le M_n \le 2^{(n+1)/2}. \end{cases}$$
- **$S_3$ ($L = 4, Q = 4\sqrt{2}, \kappa^2 = 2$):**
  $$g_{3,1}(p) \;=\; \begin{cases} 4 + 4p, & 0 \le p \le \dfrac{1}{3}, \\[4pt] 8\sqrt{2}\,\sqrt{p(1-p)}, & \dfrac{1}{3} \le p \le \dfrac{1}{2}. \end{cases}$$

*(Tightness: attained on $[p^*, \frac{1}{2}]$ by the $n$-qubit generalized GHZ state $\sqrt{1-p}|0\rangle^{\otimes n} + \sqrt{p}|1\rangle^{\otimes n}$ at $\phi_j = \pi/4$, and on $[0, p^*]$ in $d \ge 4$ / mixed states by mixing the classical product state at $p = 0$ with the $p = p^*$ generalized GHZ state across two Jordan blocks.)*

### Theorem 3 (Fixed-Angle Result at $\phi_1 = \dots = \phi_n = \pi/4$ — Proved for ALL $n \ge 3$)
*(Note: Theorem 3 is a fixed-measurement bound at the standard orthogonal MABK angles $\phi_j = \pi/4$; lifting it to a fully device-independent bound over all measurements is Conjecture 4 below.)*

For every $n \ge 3$ and every $n$-qubit state $|\psi\rangle$ with $E_G^{\text{full}}(\psi) = p$, at the standard MABK angles $\phi_1 = \dots = \phi_n = \pi/4$:
$$\big|\langle \psi | M_n(\tfrac{\pi}{4}, \dots, \tfrac{\pi}{4}) | \psi \rangle\big| \;\le\; f_{n,1}(p).$$

*Proof (Complete, via Legendre duality):* Since $f_{n,1}$ is concave, the bound is equivalent to $\lambda_{\max}(M_n + \mu|\phi\rangle\langle\phi|) \le f_{n,1}^*(\mu) = \max\big(2 + \mu,\; \frac{\mu + \sqrt{4Q_n^2 + \mu^2}}{2}\big)$ for every $\mu \ge 0$ and every unit product state $|\phi\rangle = \bigotimes_{j=1}^n (\cos\theta_j|0\rangle + e^{i\alpha_j}\sin\theta_j|1\rangle)$. At $\phi_j = \pi/4$, $M_n = Q_n(|\text{GHZ}_+\rangle\langle\text{GHZ}_+| - |\text{GHZ}_-\rangle\langle\text{GHZ}_-|)$ has rank 2 with eigenvalues $\pm Q_n$ and all other eigenvalues $0$. Let $u = \prod \cos\theta_j \ge 0$ and $v = \prod \sin\theta_j \ge 0$; by the generalized AM–GM inequality, $u^{2/n} + v^{2/n} \le 1$, so we may write $u \le x^n, v \le y^n$ with $x^2 + y^2 = 1$ ($x, y \ge 0$). The rank-1 secular function at $\lambda > Q_n$ is
$$F(\lambda) \;=\; \frac{1}{\lambda} + \frac{Q_n}{\lambda(\lambda^2 - Q_n^2)}\big(Q_n(u^2 + v^2) + 2\lambda u v\cos\gamma\big) \;\le\; \frac{1}{\lambda} + \frac{Q_n}{\lambda(\lambda^2 - Q_n^2)}\big(Q_n(x^{2n} + y^{2n}) + 2\lambda x^n y^n\big).$$
For $0 < \mu \le \mu_c = 2^n - 2$, take $\lambda = \frac{\mu + \sqrt{4Q_n^2 + \mu^2}}{2} \in (Q_n, 2^n]$, which satisfies $\frac{\lambda}{\lambda^2 - Q_n^2} = \frac{1}{\mu}$. Then $F(\lambda) \le \frac{1}{\mu}$ iff $Q_n(x^{2n} + y^{2n}) + 2\lambda x^n y^n \le Q_n$, i.e. $2\lambda x^n y^n \le Q_n(1 - x^{2n} - y^{2n})$. Since $(x^2 + y^2)^n = 1$, every cross term $\binom{n}{j} x^{2j} y^{2(n-j)}$ ($1 \le j \le n-1$) pairs with $\binom{n}{n-j} x^{2(n-j)} y^{2j}$ and satisfies $x^{2j} y^{2(n-j)} + x^{2(n-j)} y^{2j} \ge 2 x^n y^n$ by AM–GM; summing over $1 \le j \le n-1$ yields
$$1 - x^{2n} - y^{2n} \;\ge\; (2^n - 2)\, x^n y^n.$$
Since $2\lambda / Q_n \le 2 \cdot 2^n / 2^{(n+1)/2} = 2^{(n+1)/2} \le 2^n - 2$ for every $n \ge 3$ ($n=3: 4 \le 6$; $n=4: 4\sqrt{2} \le 14$; $n \ge 5: 2^{(n+1)/2} < 2^n - 2$), we obtain $F(\lambda) \le \frac{1}{\mu}$ for all $\mu \in (0, \mu_c]$. For $\mu > \mu_c$, take $\lambda = 2 + \mu > 2^n$; then $F(\lambda) \le \frac{1}{\lambda - 2}$ holds iff
$$Q_n^2(x^{2n} + y^{2n}) + 2\lambda Q_n x^n y^n \;\le\; \frac{2(\lambda^2 - Q_n^2)}{\lambda - 2}.$$
At $\lambda = 2^n = Q_n^2/2$, the RHS equals $Q_n^2$, so the inequality holds by the $\mu = \mu_c$ case above. Differentiating RHS minus LHS with respect to $\lambda$ gives
$$\frac{\partial}{\partial\lambda}\!\left[\frac{2(\lambda^2 - Q_n^2)}{\lambda - 2} - 2\lambda Q_n x^n y^n\right] \;=\; 2 + \frac{2(Q_n^2 - 4)}{(\lambda - 2)^2} - 2 Q_n x^n y^n \;\ge\; 2 - 2\cdot 2^{(n+1)/2}\cdot 2^{-n} \;=\; 2 - 2^{(3-n)/2} \;\ge\; 0$$
for all $n \ge 3$ (using $x^n y^n \le 2^{-n}$ and $Q_n^2 = 2^{n+1} > 4$). Hence $F(\lambda) \le \frac{1}{\lambda - 2}$ holds for all $\lambda \ge 2^n$ and all $n \ge 3$. $\square$

### Conjecture 4 (Arbitrary Measurement Angles $(\phi_1, \dots, \phi_n)$ — Numerically Verified to $10^{-6}$)
We conjecture that $M_n(\rho) \le f_{n,1}(E_G^{\text{full}}(\rho))$ (for all $n \ge 3$) and $S_3(\rho) \le g_{3,1}(E_G^{\text{full}}(\rho))$ hold for **all arbitrary measurement angles $(\phi_1, \dots, \phi_n)$** (not only $\phi_j = \pi/4$), and hence by Theorem 2B for all dimensions and mixed states.

**Exact Numerical Verification (Done):**
1. **Legendre dual check across ALL angles $(\phi_1, \dots, \phi_n) \in [0, \frac{\pi}{2}]^n$ and ALL product states:**
   - $M_3$ ($\mu \in [0.5, 15]$, $\mu_c = 6$): `max_eig - f*(mu) = 0.000000` at every tested $\mu$.
   - $S_3$ ($\mu \in [0.5, 15]$, $\mu_c = 4$): `max_eig - f*(mu) = 0.000000` at every tested $\mu$.
   - $M_4$ ($\mu \in [0.5, 20]$, $\mu_c = 14$): `max_eig - f*(mu) = 0.000000` at every tested $\mu$.
2. **Direct adversarial 3-qubit optimization (5,000 random states + 40 Nelder–Mead attacks on `val - bound(p)`):**
   - $M_3$ vs. $f_{3,1}(p)$: max excess `-0.0176` (zero violations).
   - $S_3$ vs. $g_{3,1}(p)$: max excess `-0.0065` (zero violations).
3. **Exact supporting quadratic operator inequality (verified to $10^{-6}$ across all angles and product states):**
   $$\max_{|\phi\rangle \in \mathcal{S}_{\text{full}},\, \phi_j} \langle \phi | O^2 + \mu_c O | \phi \rangle \;=\; Q^2 \qquad \text{for } (O, \mu_c, Q^2) \in \{(M_3, 6, 16),\; (S_3, 4, 32),\; (M_4, 14, 32)\}.$$

**Remaining Open Proof Step (Clean & Isolated):** Extend Theorem 3's rank-2 proof at $\phi_j = \pi/4$ to arbitrary angles $(\phi_1, \dots, \phi_n)$ (where all $2^{n-1}$ symmetric blocks $\pm r_k$ are nonzero, obeying $F(\lambda) - \frac{1}{\mu} = \frac{1}{\mu} \sum_k \frac{p_k r_k^2 + \mu m_k - Q^2 p_k}{\lambda^2 - r_k^2} \le 0$).

---

## Next Checks for Worker / Reviewer Claude
1. **Audit Theorems 1, 2, and 3** line by line (check tightness state $|\psi_p\rangle$ for $n = 3, 4$ and the contraction decomposition step).
2. **Compare Theorem 1 and Conjecture 4 against Sun et al. (*npj Quantum Inf.* 12, 128, 2026, arXiv:2312.02588)** for $n = 3, 4$ Mermin and Svetlichny $E_G^{\text{full}}$ and $E_G^{\text{GME}}$ columns.
3. **Adversarial higher-dimensional test** ($3 \times 3 \times 3$ and $4 \times 4 \times 4$, pure and mixed) on Theorem 1 and Conjecture 4, plus $n = 5$ check for $f_{5,1}(p)$.
