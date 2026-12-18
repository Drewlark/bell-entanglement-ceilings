# Tight Bell–Entanglement Ceilings & Arithmetic No-Go Theorems

Machine-checked Lean 4 formalizations, self-contained mathematical notes, and Python verification scripts for a series of exact results on:

1. **Tight Device-Independent CHSH–Geometric-Entanglement Ceiling** (`NOTE_ceiling_theorem.md`, `CHSHCeiling.lean`)
2. **Exact $n$-Party Genuine Multipartite Entanglement (GME) Ceilings for MABK and Svetlichny Inequalities** (`NOTE_multipartite_ceiling.md`, `CHSHCeiling.lean`)
3. **Fixed-Angle $n \ge 3$ Fully-Separable Mermin Ceilings & $r$-Pocket Reduction** (`NOTE_multipartite_ceiling.md`, `FixedAngleMermin.lean`)
4. **Arithmetic No-Go for Exact Determinism in the Free T6 Quantum Cellular Automaton** (`NOTE_t6_arithmetic_nogo.md`, `T6ArithmeticNoGo.lean`)

---

## Formalization Scope & Theorem Hypotheses

All Lean 4 files compile with **zero `sorry`s** and **zero custom axioms** (verified via `#print axioms`: only `propext`, `Classical.choice`, and `Quot.sound`).

- **T6 Arithmetic No-Go (`T6ArithmeticNoGo.lean`)** is formalized **end-to-end at the matrix trace level**: `G_even`, `G_odd`, and `W = G_odd * G_even` are defined as explicit `Matrix (Fin (N + 1)) (Fin (N + 1)) R`, we prove `Matrix.trace (W N c s) = T₁ N c` and `Matrix.trace (W N c s * W N c s) = T₂ N c` for all `N ≥ 2` and `c² + s² = 1`, and we deduce `t6_matrix_rational_nogo` directly from the matrix traces.
- **CHSH, Multipartite GME, and Fixed-Angle Mermin (`CHSHCeiling.lean`, `FixedAngleMermin.lean`)** formalize the **complete algebraic, analytic, and convex-analytic core**; the standard operator-to-scalar reductions from finite-dimensional Hilbert spaces (Jordan's lemma block-diagonalization—not currently in Mathlib—and Schmidt/Bloch reduction on two qubits) are proved on paper in `notes/NOTE_ceiling_theorem.md` and `notes/NOTE_multipartite_ceiling.md`.

| Lean Theorem | Formalized Statement | Key Hypotheses |
| :--- | :--- | :--- |
| `T6.t6_trace_W`, `T6.t6_trace_W_sq` | `Tr(W) = T₁(N,c)` and `Tr(W²) = T₂(N,c)` for explicit `W = G_odd * G_even` | `2 ≤ N`, `c² + s² = 1` over any `CommRing R` |
| `T6.t6_matrix_rational_nogo` | `Tr(W)` and `Tr(W²)` cannot both be integers | `2 ≤ N`, `c : ℚ ∈ (-1, 1) \ {0}`, `c² + s² = 1` |
| `T6.t6_conjugate_N_bound`, `T6.t6_sqrt2_minus_1_unique` | `N ≤ (‖c̃‖ + 1)/(‖c̃‖ - 1)`; `N = 2` unique for `c = √2 - 1` | `1 ≤ N`, `1 < ‖c̃‖`, `‖T₁ N c̃‖ ≤ N + 1` |
| `CHSH.two_qubit_chsh_bound`, `two_qubit_chsh_tight` | `|a₀·T(b₀+b₁) + a₁·T(b₀-b₁)| ≤ chshCeil p` and tightness | `0 ≤ p ≤ 1/2`, Bloch vectors `‖aᵢ‖ ≤ 1`, `‖bⱼ‖ = 1` |
| `CHSH.cone_projection_le_residual` | `‖v‖² - |⟨u,v⟩|²/‖u‖² ≤ ‖v - u‖²` in any complex inner product space | `v, u : E` (`InnerProductSpace ℂ E`) |
| `CHSH.chsh_arbitrary_dim_lift`, `chsh_mixed_state_lift` | `|∑ Sᵢ| ≤ chshCeil p` via `chshCeil_jensen` | `∑ wᵢ = 1`, `∑ wᵢ qᵢ ≤ p`, block bounds `|Sᵢ| ≤ wᵢ chshCeil(qᵢ)` |
| `CHSH.contraction_convex_hull_involutions` | Every `λ ∈ [-1, 1]^d` is a finite convex combination of `{-1, +1}^d` | `∀ i, -1 ≤ lam i ≤ 1` |
| `CHSH.mabk_bipartition_chsh`, `svetlichny_bipartition_chsh` | Exact Collins et al. (2002) rescaled CHSH identities in any `ℝ`-algebra | `1 ≤ m, 1 ≤ r` (MABK); `2 ≤ m, 1 ≤ r` (Svetlichny) |
| `CHSH.mabk_gme_ceiling`, `svetlichny_gme_ceiling`, `*_EG_lower_bound` | Exact `M_n` (`n ≥ 2`) and `S_n` (`n ≥ 3`) GME ceilings & `E_G^GME` inversions | `hsplit` (bipartition identity) and `hchsh : |chsh_val| ≤ chshCeil p` |
| `CHSH.mabk_r_pocket_scale`, `mabk_r_pocket_cap` | `∏ √(2^(mₐ-1)) = √(2^(n-r))` and Werner–Wolf `r`-pocket cap | `∀ a, 1 ≤ m a`; `hsplit` and `|M_r_eff| ≤ 2` |
| `FixedAngleMermin.fixed_angle_mermin_ceiling`, `fixed_angle_mermin_tight` | `Qₙ(α² - β²) ≤ f_{n,1}(p)` for all `n ≥ 3`, and GHZ tightness | `3 ≤ n`, normalized `(α,β,w)`, `(a,b,c_⊥)` obeying product GHZ overlap relations, `1 - p ≤ (aα+bβ+c_⊥ w)²` |

---

## Headline Results

### 1. Bipartite CHSH Ceiling (`CHSHCeiling.lean`)
For any state $\rho_{AB}$ in arbitrary finite dimension $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$ with overlap $\langle u \otimes v | \rho_{AB} | u \otimes v \rangle = 1 - p$ ($0 \le p \le \frac{1}{2}$) to a product state (or fidelity $\ge 1 - p$ to a mixed product state $\sigma_A \otimes \sigma_B$), every pair of $\pm 1$-valued observables obeys the **tight** bound:
$$S \;\le\; 2\sqrt{1 + 4p(1 - p)}.$$
Inverting yields a tight, device-independent lower bound on the convex-roof geometric measure of entanglement:
$$E_G(\rho_{AB}) \;\ge\; \frac{1 - \sqrt{2 - S^2/4}}{2} \qquad (2 < S \le 2\sqrt{2}),$$
improving the CHSH entries of Sun et al., *npj Quantum Inf.* **12**, 128 (2026) ([arXiv:2312.02588](https://arxiv.org/abs/2312.02588)) by **$8\times$** at Tsirelson's bound on their Jordan-tightened column and **$19\text{–}44\times$** on their generic column.

### 2. Exact $n$-Party GME Ceilings for MABK & Svetlichny (`CHSHCeiling.lean`)
Combining the recursive MABK complex splitting (Collins, Gisin, Popescu, Roberts, and Scarani, *PRL* **88**, 170405, 2002) across any bipartition $S|\bar{S}$ with our bipartite CHSH ceiling yields **exact, tight, arbitrary-dimension, device-independent** ceilings for genuine multipartite geometric entanglement $E_G^{\text{GME}}$ for every $n \ge 2$ (MABK) and $n \ge 3$ (Svetlichny):
$$M_n(\rho) \;\le\; 2^{n/2}\sqrt{1 + 4\,E_G^{\text{GME}}(\rho)\big(1 - E_G^{\text{GME}}(\rho)\big)} \quad (n \ge 2), \qquad S_n(\rho) \;\le\; 2^{(n+1)/2}\sqrt{1 + 4\,E_G^{\text{GME}}(\rho)\big(1 - E_G^{\text{GME}}(\rho)\big)} \quad (n \ge 3).$$
*(Since $\mathcal{S}_{\text{full}} \subseteq \mathcal{S}_{\text{bisep}}$, Theorem 1 also immediately yields a proved, device-independent lower bound on $E_G^{\text{full}}(\rho)$ above the biseparable threshold—3.6–8× stronger than Sun et al. (2026) on odd-$n$ MABK trace distance and 2.8–4× stronger on 3-party Mermin concurrence.)*
For any partition into $r$ disjoint pockets ($k$-producible states, $r = \lceil n/k \rceil$), the exact complex splitting gives $M_n = 2^{(n-r)/2} M_r(\hat{U}^{(1)}, \dots, \hat{U}^{(r)})$, extending the $p = 0$ Werner–Wolf (2001) / Gühne–Tóth–Briegel (2005) $k$-producibility bound to nonzero infidelity $p > 0$ (note that at $p = 0$ the sharp bound is Nagata–Koashi–Imoto, *PRL* **89**, 260401, 2002, where each extra multi-party pocket costs a factor of $2$ rather than $\sqrt{2}$). We also formalize the Jordan + separable-cone projection lift from $n$-qubits to arbitrary finite dimension for any separability class closed under local projections.

### 3. Fixed-Angle $n \ge 3$ Fully-Separable Mermin Ceiling (`FixedAngleMermin.lean`)
For every $n \ge 3$ and every $n$-qubit state $|\psi\rangle$ with $E_G^{\text{full}}(\psi) = p$, at the standard orthogonal MABK measurement angles $\phi_1 = \dots = \phi_n = \pi/4$:
$$M_n \;\le\; f_{n,1}(p) \;=\; \begin{cases} 2 + (2^n - 2)\,p, & 0 \le p \le \dfrac{1}{2^{n-1}+1}, \\[6pt] 2^{(n+3)/2}\sqrt{p(1-p)}, & \dfrac{1}{2^{n-1}+1} \le p \le \dfrac{1}{2}. \end{cases}$$
Proved via Legendre duality, the rank-2 secular equation, and the exact binomial AM–GM bound $1 - x^{2n} - y^{2n} \ge (2^n - 2)x^n y^n$. Numerically verified to $10^{-6}$ across arbitrary measurement angles for $M_3$, $S_3$, and $M_4$ (Conjecture 4).

### 4. T6 QCA Arithmetic No-Go (`T6ArithmeticNoGo.lean`)
For the single-wall brickwork matrix $W = G_{\text{odd}} G_{\text{even}} \in SO(N+1)$ of the 1D free T6 brickwork quantum cellular automaton with $c = \cos(\theta/2) \in (-1, 1) \setminus \{0\}$:
- **Exact elimination identity ($N \ge 2$):** $T_2 + 2 T_1 = c^2(3 T_1 + 4 - 2c - 2c^2)$, where $T_1 = (N-1)c^2 + 2c$ and $T_2 = (3N-5)c^4 + 4c^3 - (2N-6)c^2 - 4c$.
- **Part 1 (Rational cosines):** For every rational $c = a/d$ ($\gcd(a, d) = 1, d \ge 2$) and every $N \ge 2$, at least one of $T_1, T_2$ is non-integral, ruling out exact determinism in any basis (with any number of ancillas).
- **Part 2 (Algebraic-integer cosines):** Any algebraic-integer cosine with Galois conjugate $|\tilde{c}| > 1$ obeys the explicit system-size cap $N \le \frac{|\tilde{c}| + 1}{|\tilde{c}| - 1}$ (proving $N = 2$ is the unique exception for $c = \sqrt{2} - 1$).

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
│       ├── T6ArithmeticNoGo.lean      # T6 trace elimination, Part 1 (rational), Part 2 (explicit N-bound)
│       ├── FixedAngleMermin.lean      # Theorem 3: exact n >= 3 fixed-angle Mermin ceiling f_{n,1}(p)
│       └── CHSHCeiling.lean           # CHSH ceiling, E_G bound, Theorem 1 (n-party GME), Theorem 2 (r-pocket + cone lift)
├── notes/
│   ├── NOTE_ceiling_theorem.md        # Standalone bipartite CHSH ceiling note + Sun et al. (2026) table
│   ├── NOTE_multipartite_ceiling.md   # Multipartite GME ceilings, r-pocket reduction, Theorem 3 & Conjecture 4
│   ├── NOTE_t6_arithmetic_nogo.md     # Standalone T6 Arithmetic No-Go (Parts 1–3)
│   ├── BRIEF_telescoping_d1.md        # Strict role-free Bell theorems on linear fractals
│   ├── PROOF_feasibility.md           # Feasibility pricing of correlated initial states (F1–F4)
│   ├── PROOF_triangle_theorem.md      # Tripartite free-fermion classification theorem
│   └── SUMMARY_principal_findings.md  # Concise synthesis of the broader experimental & theoretical arc
└── verification/
    └── verify_all.py                  # Standalone numerical verification of all theorems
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

## License

MIT
