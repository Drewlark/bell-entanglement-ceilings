# A tight CHSH bound from the overlap with a product state, and on the geometric measure of entanglement

Proof: Neon. Checks, corollaries and comparison: the tensor-geometry project (`findings_tensor_geometry.md`, T8).
17 December 2026.

## Result

**Theorem.** Let $\rho_{AB}$ be any state on $\mathbb{C}^{d_A}\otimes\mathbb{C}^{d_B}$, and let $|u\otimes v\rangle$ be a unit
product vector with $\langle u\otimes v|\rho_{AB}|u\otimes v\rangle = 1-p$, $0\le p\le \tfrac12$. For all observables with
$A_x^2 = B_y^2 = I$, the CHSH value $S = \langle A_0B_0 + A_0B_1 + A_1B_0 - A_1B_1\rangle_\rho$ satisfies

$$S \;\le\; f(p) := 2\sqrt{1+4p(1-p)} \;\approx\; 2 + 4p .$$

The bound is tight: $\sqrt{1-p}\,|00\rangle + \sqrt{p}\,|11\rangle$ attains it.

**Corollary 1 (device-independent geometric measure).** For every state in every dimension, with $E_G$ the convex-roof
geometric measure of entanglement,

$$E_G(\rho) \;\ge\; \frac{1-\sqrt{2-S^2/4}}{2}\qquad (2 < S \le 2\sqrt2),$$

with equality for the states above. At Tsirelson's bound $E_G \ge \tfrac12$.

**Corollary 2 (emulator ceiling).** If an emulator's state on $A\cup B$ is a product $\sigma_A\otimes\sigma_B$ (pure or mixed)
with fidelity at least $1-p$ to the true $\rho_{AB}$, then $S(\rho_{AB}) \le f(p)$. In particular, a deterministic emulator
that predicts one configuration $|x_Ax_B\rangle$ with basis error $p$ allows at most $f(p)$; $S\ge 2.45$ forces
$p\ge 0.147$, and Tsirelson's bound forces $p \ge \tfrac12$.

## Proof (Neon)

1. *Pure states.* Write $|\psi\rangle$ as a $d_A\times d_B$ matrix $\Psi$ with largest singular value $\lambda_0$ and
   $\Psi = \lambda_0|a_0\rangle\langle b_0| + \Psi_\perp$. Since $\lambda_0 = \max|\langle a\otimes b|\psi\rangle| \ge \sqrt{1-p}$,
   $\|\Psi_\perp\|_F^2 = 1-\lambda_0^2 \le p$.
2. By Jordan's lemma, $(A_0, A_1)$ and $(B_0, B_1)$ split into blocks $P_\alpha$, $Q_\beta$ of dimension at most 2, so the Bell
   operator is block diagonal and $\langle\psi|\mathcal B|\psi\rangle = \sum_{\alpha\beta}\langle\psi_{\alpha\beta}|\mathcal B_{\alpha\beta}|\psi_{\alpha\beta}\rangle$.
3. Each block $M_{\alpha\beta} = P_\alpha\Psi Q_\beta$ has singular values $\sigma_1\ge\sigma_2$, weight $w = \sigma_1^2+\sigma_2^2$ and
   minor weight $q = \sigma_2^2/w \in[0,\tfrac12]$. Gisin's two-qubit bound gives $|\langle\psi_{\alpha\beta}|\mathcal B_{\alpha\beta}|\psi_{\alpha\beta}\rangle| \le w\,f(q)$.
4. Eckart–Young with the rank-one comparison $R = \lambda_0 P_\alpha|a_0\rangle\langle b_0|Q_\beta$:
   $w\,q = \sigma_2^2 \le \|M_{\alpha\beta}-R\|_F^2 = \|P_\alpha\Psi_\perp Q_\beta\|_F^2$.
5. Summing, $\sum w\,q \le \|\Psi_\perp\|_F^2 \le p$. Since $f$ is concave and increasing on $[0,\tfrac12]$ ($f''\propto 2gg''-g'^2<0$
   with $g = 1+4q-4q^2$), Jensen gives $S \le \sum w f(q) \le f(\sum wq) \le f(p)$.
6. *Mixed states.* Extend $f$ by the constant $2\sqrt2$ on $[\tfrac12,1]$; it stays concave and non-decreasing because
   $f'(\tfrac12)=0$. For $\rho = \sum_k r_k|\psi_k\rangle\langle\psi_k|$ with $p_k = 1-|\langle u\otimes v|\psi_k\rangle|^2$ and
   $\sum r_kp_k = p$, Jensen gives $S(\rho)\le\sum r_k f(p_k)\le f(p)$. ∎

*Corollary 1.* For a pure state the best product vector gives $p = E_G(\psi)$, so $S(\psi)\le f(E_G(\psi))$. For the optimal
convex-roof decomposition of $\rho$, $S(\rho) = \sum r_kS(\psi_k) \le \sum r_k f(E_G(\psi_k)) \le f(E_G(\rho))$ by Jensen; invert $f$.

*Corollary 2.* Purify $\sigma_A\otimes\sigma_B$ as $|a\rangle_{AE_1}|b\rangle_{BE_2}$. By Uhlmann's theorem some purification
$|Q\rangle$ of $\rho_{AB}$ on $ABE_1E_2$ has $|\langle Q|a\,b\rangle|^2 \ge 1-p$. Apply the theorem to $|Q\rangle$ across the cut
$(AE_1)|(BE_2)$; observables on $A$ and $B$ alone are a special case.

## Checks

- All 192,000 (S, p) pairs of the near-π scan of a quantum cellular automaton (`t8_near_pi_scan.py`; blocks of 2 to 4
  qubits, see-saw optimised S) lie at or below $f(p)$.
- Random and adversarial pure and mixed states with $d_A = d_B = 2, 4, 8$ (see-saw, 20 starts) never exceed $f(p)$; the
  adversarial ones saturate it (`t8_ceiling_check.py`).
- Each step of the proof was checked by hand.

## Comparison with the literature

Sun, Zhou, Xu and Yu, *Lower-bounding entanglement in a general Bell scenario*, npj Quantum Inf. 12, 128 (2026)
([arXiv:2312.02588](https://arxiv.org/abs/2312.02588)), Table 1, give for CHSH $E_G \ge \beta_v^2$ with
$\beta_v = (S-2)/(4\sqrt2)$, and a tightened $E_G \ge \tilde\beta_v^2$ with $\tilde\beta_v = 0.25$ at $S = 2\sqrt2$.

| S | Corollary 1 | Sun et al., generic | ratio | Sun et al., tightened |
|---|---|---|---|---|
| 2.2 | 0.0556 | 0.00125 | 44 | |
| 2.4 | 0.1258 | 0.00500 | 25 | |
| 2.6 | 0.2216 | 0.01125 | 20 | |
| 2√2 | 0.5 (exact) | 0.0214 | 23 | 0.0625 (factor 8) |

Relation to known results. For two qubits, $S \le 2\sqrt{1+C^2}$ (Verstraete and Wolf 2002) and $E_G = (1-\sqrt{1-C^2})/2$
(Wei and Goldbart 2003) combine to Corollary 1. Zhu, Zhang and Ma, *Interplay among entanglement, measurement
incompatibility, and nonlocality* ([arXiv:2303.08407](https://arxiv.org/abs/2303.08407)), prove the two-qubit concurrence
bound and lift entanglement-of-formation bounds to every dimension with Jordan's lemma and convexity; the same lift
gives Corollary 1. We found no paper that states Corollary 1 or the theorem (two searches; not a full review). The
proof above is self-contained and gives the fixed-product-state form that Corollary 2 needs. (Read in full for this note: Sun et al. and Zhu–Zhang–Ma. Verstraete–Wolf and Wei–Goldbart are cited from
memory as standard two-qubit results.)

## Use

In a superdeterministic or deterministic emulation of quantum dynamics, Corollary 2 caps the Bell violation that can
appear while the emulator's predictions for the same regions stay within error $p$. In the toy automaton near its
classical point, violations inside the window reach $S = 2.07$ for whole-chain error $p\le 0.1$ ($2.10$ for $p\le 0.3$),
and at best 43% of the ceiling for the blocks' own $p$ (`findings_tensor_geometry.md`, T8).
