/-
Copyright (c) 2026. Released under the MIT license.

# Maximality and the cosine: no-kink chain violation, slowest response, CP Hadamard closure, and finite-Z chains

For two parties, reflection positivity plus flat setting frequencies gives the ceiling `|S| ≤ 2√2`
(`ReflectionPositivity.lean`), and maximal chains force the cosine. This module formalises what
forces nonlocality or maximality — and where positive-weight mechanisms stop:

1. **No kink at `Δ = 0` forces nonlocality on a fine enough chain (no covariance needed):**
   * `local_chain_disagreement_le`: in any local hidden-variable model, disagreement probability
     `d(j, k) = (1 - E(j, k)) / 2` obeys the `M`-step triangle inequality `d(0, M) ≤ ∑_j d(j, j+1)`.
   * `zero_kink_violates_chain`: if `E` has nontrivial departure `E 0 θ_* < 1` (`0 < θ_*`) and
     uniform quadratic small-angle bound `1 - E θ (θ + δ) ≤ C * δ²` (`0 ≤ C`), then every `M`-step
     chain with `C * θ_*² < M * (1 - E 0 θ_*)` strictly violates the local triangle inequality.

2. **Slowest response with rotation covariance uniquely selects the cosine:**
   * `covariant_odd_curvature_ge_one`: for any finite odd-harmonic PSD expansion `p_k ≥ 0`,
     `∑ p_k = 1`, the curvature at zero obeys `1 ≤ ∑ (2k + 1)² p_k`.
   * `covariant_odd_curvature_eq_one_iff`: equality holds iff `p_k = 0` for all `k ≠ 0`
     (pure first harmonic `E(Δ) = cos Δ`).

3. **Pointwise positive nonlinearities cannot restore nonlocality once diffusion enters CP:**
   * `isCP_hadamard`: the entrywise (Hadamard) product of two completely positive kernels is
     completely positive.
   * `isCP_hadamard_pow`: every Hadamard power `K^{∘ p}` (`p ≥ 1`) of a CP kernel is CP (hence
     obeys `|S| ≤ 2` via `cp_chsh_le_two`).

4. **Finite-`Z` replacement for "no kink":**
   * `finite_Z_chain_local_disagreement_ge`: for an exact integer local model with flat history
     count `Z` and endpoint flip (`D_end = Z`), integer step disagreements obey `Z ≤ ∑_j D_j`.
   * `finite_Z_strict_chain_requires_Z_gt`: violating the `M`-step chain without collapsing
     adjacent settings (`1 ≤ D_j` on every step) forces `M < Z` (and `2 M < Z` when every step
     has `2 ≤ D_j`, as in unbiased chains).
-/
import Mathlib
import BellCeilings.ReflectionPositivity

namespace CorrelationBudget

open scoped BigOperators

-- ============================================================================
-- Part 1: No kink at Δ = 0 forces nonlocality on fine chains (no covariance)
-- ============================================================================

section ZeroKinkNonlocality

/-- Pointwise triangle inequality for `±1`-valued outcomes:
`(1 - a * c) ≤ (1 - a * b) + (1 - b * c)` whenever `a, b, c ∈ {-1, +1}`. -/
lemma pm_one_disagreement_triangle {a b c : ℝ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    (1 - a * c) / 2 ≤ (1 - a * b) / 2 + (1 - b * c) / 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num

/-- Pointwise `M`-step chain triangle inequality for `±1`-valued outcomes `f : ℕ → ℝ`. -/
lemma pm_one_chain_triangle (f : ℕ → ℝ) (hf : ∀ j, f j = 1 ∨ f j = -1) :
    ∀ M : ℕ, (1 - f 0 * f M) / 2 ≤ ∑ j ∈ Finset.range M, (1 - f j * f (j + 1)) / 2
  | 0 => by
    rcases hf 0 with h | h <;> simp [h]
  | M + 1 => by
    rw [Finset.sum_range_succ]
    have htri := pm_one_disagreement_triangle (hf 0) (hf M) (hf (M + 1))
    linarith [pm_one_chain_triangle f hf M]

/-- **Local hidden-variable `M`-step chain triangle inequality:**
For any probability distribution `p` on a finite hidden-variable space `ω` and any `±1`-valued
deterministic outcomes `a j l ∈ {-1, +1}`, the disagreement probabilities
`d(j, k) = (1 - ∑ l, p l * a j l * a k l) / 2` obey `d(0, M) ≤ ∑_{j < M} d(j, j + 1)`. -/
theorem local_chain_disagreement_le {ω : Type*} [Fintype ω]
    (p : ω → ℝ) (hp : ∀ l, 0 ≤ p l) (hsum : ∑ l, p l = 1)
    (a : ℕ → ω → ℝ) (ha : ∀ j l, a j l = 1 ∨ a j l = -1) (M : ℕ) :
    (1 - ∑ l, p l * a 0 l * a M l) / 2 ≤
      ∑ j ∈ Finset.range M, (1 - ∑ l, p l * a j l * a (j + 1) l) / 2 := by
  have hrew : ∀ j k, (1 - ∑ l, p l * a j l * a k l) / 2 =
      ∑ l, p l * ((1 - a j l * a k l) / 2) := by
    intro j k
    have : ∑ l, p l * ((1 - a j l * a k l) / 2) =
        (∑ l, p l - ∑ l, p l * a j l * a k l) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro l _; ring
    rw [this, hsum]
  rw [hrew 0 M]
  calc ∑ l, p l * ((1 - a 0 l * a M l) / 2)
      ≤ ∑ l, p l * (∑ j ∈ Finset.range M, (1 - a j l * a (j + 1) l) / 2) := by
        apply Finset.sum_le_sum; intro l _
        exact mul_le_mul_of_nonneg_left (pm_one_chain_triangle (fun j => a j l) (fun j => ha j l) M) (hp l)
    _ = ∑ l, ∑ j ∈ Finset.range M, p l * ((1 - a j l * a (j + 1) l) / 2) := by
        apply Finset.sum_congr rfl; intro l _; rw [Finset.mul_sum]
    _ = ∑ j ∈ Finset.range M, ∑ l, p l * ((1 - a j l * a (j + 1) l) / 2) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range M, (1 - ∑ l, p l * a j l * a (j + 1) l) / 2 := by
        apply Finset.sum_congr rfl; intro j _; rw [← hrew j (j + 1)]

/-- **No-kink nonlocality theorem (no rotation covariance or `E(π) = -1` required):**
If a correlator `E : ℝ → ℝ → ℝ` has nontrivial departure `E 0 θ₀ < 1` (`0 < θ₀`) and obeys a
uniform quadratic bound `1 - E θ (θ + δ) ≤ C * δ²` (`0 ≤ C`) for small positive steps `δ ≥ 0`,
then for every `M ≥ 1` with `C * θ₀² < M * (1 - E 0 θ₀)`, the `M`-step chain strictly violates
the local triangle inequality (`local_chain_disagreement_le`). -/
theorem zero_kink_violates_chain (E : ℝ → ℝ → ℝ) (θ₀ C : ℝ)
    (hθ : 0 < θ₀) (_hC : 0 ≤ C) (_hdep : E 0 θ₀ < 1)
    (hquad : ∀ θ δ : ℝ, 0 ≤ δ → 1 - E θ (θ + δ) ≤ C * δ ^ 2)
    (M : ℕ) (hM : 1 ≤ M) (hlarge : C * θ₀ ^ 2 < (M : ℝ) * (1 - E 0 θ₀)) :
    ∑ j ∈ Finset.range M,
        (1 - E ((j : ℝ) * (θ₀ / (M : ℝ))) (((j + 1 : ℕ) : ℝ) * (θ₀ / (M : ℝ)))) / 2 <
      (1 - E 0 θ₀) / 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ : 0 ≤ θ₀ / (M : ℝ) := div_nonneg hθ.le hMpos.le
  have hstep : ∀ j ∈ Finset.range M,
      (1 - E ((j : ℝ) * (θ₀ / (M : ℝ))) (((j + 1 : ℕ) : ℝ) * (θ₀ / (M : ℝ)))) / 2 ≤
        (C * (θ₀ / (M : ℝ)) ^ 2) / 2 := by
    intro j _
    have heq : (((j + 1 : ℕ) : ℝ) * (θ₀ / (M : ℝ))) =
        (j : ℝ) * (θ₀ / (M : ℝ)) + θ₀ / (M : ℝ) := by
      push_cast; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (hquad _ _ hδ) (by norm_num)
  have hsum_le : ∑ j ∈ Finset.range M,
        (1 - E ((j : ℝ) * (θ₀ / (M : ℝ))) (((j + 1 : ℕ) : ℝ) * (θ₀ / (M : ℝ)))) / 2 ≤
      (M : ℝ) * ((C * (θ₀ / (M : ℝ)) ^ 2) / 2) := by
    calc ∑ j ∈ Finset.range M, _
        ≤ ∑ _j ∈ Finset.range M, (C * (θ₀ / (M : ℝ)) ^ 2) / 2 := Finset.sum_le_sum hstep
      _ = (M : ℝ) * ((C * (θ₀ / (M : ℝ)) ^ 2) / 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsimp : (M : ℝ) * ((C * (θ₀ / (M : ℝ)) ^ 2) / 2) = (C * θ₀ ^ 2 / (M : ℝ)) / 2 := by
    field_simp [hMpos.ne']
  have hlt : C * θ₀ ^ 2 / (M : ℝ) < 1 - E 0 θ₀ := (div_lt_iff₀ hMpos).mpr (by linarith)
  linarith

end ZeroKinkNonlocality

-- ============================================================================
-- Part 2: Slowest response with rotation covariance => unique cosine
-- ============================================================================

section SlowestResponse

/-- **Slowest-response curvature floor (`κ ≥ 1`):**
For any finite odd-harmonic PSD expansion `p : Fin K → ℝ` (`p_k ≥ 0`, `∑ p_k = 1`, where `k`
indexes frequency `2k + 1`), the curvature at zero `∑ (2k + 1)² p_k` is at least `1`. -/
theorem covariant_odd_curvature_ge_one {K : ℕ} (p : Fin K → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k : Fin K, p k = 1) :
    1 ≤ ∑ k : Fin K, ((2 * k.val + 1 : ℝ) ^ 2) * p k := by
  calc (1 : ℝ) = ∑ k : Fin K, p k := hsum.symm
    _ ≤ ∑ k : Fin K, ((2 * k.val + 1 : ℝ) ^ 2) * p k := by
        apply Finset.sum_le_sum; intro k _
        have h1 : (1 : ℝ) ≤ (2 * k.val + 1 : ℝ) ^ 2 := by
          have hk : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
          nlinarith
        nlinarith [hp k]

/-- **Slowest-response uniqueness (`κ = 1 ↔ p_k = 0` for all `k ≠ 0`):**
Minimum curvature `∑ (2k + 1)² p_k = 1` holds if and only if every higher odd harmonic `k ≥ 1`
vanishes — i.e., `E(Δ) = cos Δ` uniquely. -/
theorem covariant_odd_curvature_eq_one_iff {K : ℕ} (p : Fin K → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k : Fin K, p k = 1) :
    (∑ k : Fin K, ((2 * k.val + 1 : ℝ) ^ 2) * p k = 1) ↔
      (∀ k : Fin K, k.val ≠ 0 → p k = 0) := by
  constructor
  · intro heq k hk
    have hdiff : ∑ j : Fin K, (((2 * j.val + 1 : ℝ) ^ 2 - 1) * p j) = 0 := by
      have : ∑ j : Fin K, (((2 * j.val + 1 : ℝ) ^ 2 - 1) * p j) =
          (∑ j : Fin K, ((2 * j.val + 1 : ℝ) ^ 2) * p j) - ∑ j : Fin K, p j := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      linarith
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin K)),
        0 ≤ (((2 * j.val + 1 : ℝ) ^ 2 - 1) * p j) := by
      intro j _
      have hj : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) (hp j)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff k (Finset.mem_univ k)
    have hpos : (0 : ℝ) < (2 * k.val + 1 : ℝ) ^ 2 - 1 := by
      have hk1 : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      nlinarith
    rcases mul_eq_zero.mp hzero with h1 | h2
    · linarith
    · exact h2
  · intro hzero
    calc ∑ k : Fin K, ((2 * k.val + 1 : ℝ) ^ 2) * p k
        = ∑ k : Fin K, p k := by
          apply Finset.sum_congr rfl; intro k _
          by_cases hk : k.val = 0
          · simp [hk]
          · simp [hzero k hk]
      _ = 1 := hsum

end SlowestResponse

-- ============================================================================
-- Part 3: Hadamard closure of complete positivity (blocks pointwise restoration)
-- ============================================================================

section HadamardCP

variable {σ : Type} [Fintype σ]

/-- **Hadamard product preserves complete positivity:**
If `K₁` and `K₂` are completely positive (`IsCP`), then their entrywise product
`(i, j) ↦ K₁ i j * K₂ i j` is completely positive. -/
theorem isCP_hadamard {K₁ K₂ : σ → σ → ℝ} (h₁ : IsCP K₁) (h₂ : IsCP K₂) :
    IsCP (fun i j => K₁ i j * K₂ i j) := by
  rcases h₁ with ⟨ι₁, inst₁, c₁, w₁, hc₁, hw₁, hK₁⟩
  rcases h₂ with ⟨ι₂, inst₂, c₂, w₂, hc₂, hw₂, hK₂⟩
  refine ⟨ι₁ × ι₂, inferInstance, fun rs => c₁ rs.1 * c₂ rs.2,
    fun rs i => w₁ rs.1 i * w₂ rs.2 i,
    fun rs => mul_nonneg (hc₁ rs.1) (hc₂ rs.2),
    fun rs i => mul_nonneg (hw₁ rs.1 i) (hw₂ rs.2 i), ?_⟩
  intro i j
  dsimp only
  rw [hK₁ i j, hK₂ i j, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _
  ring

/-- **Every Hadamard power of a CP kernel is CP:**
Once diffusion drops visibility into the CP regime (`V ≤ 1/2`), no positive Hadamard power
`K^{∘ p}` (`p ≥ 1`) can ever leave the CP cone (and therefore every such power obeys `|S| ≤ 2`
via `cp_chsh_le_two`). -/
theorem isCP_hadamard_pow {K : σ → σ → ℝ} (hK : IsCP K) :
    ∀ p : ℕ, 1 ≤ p → IsCP (fun i j => (K i j) ^ p)
  | 0, h => absurd h (by norm_num)
  | 1, _ => by simpa using hK
  | p + 2, _ => by
    have ih := isCP_hadamard_pow hK (p + 1) (by omega)
    have hprod := isCP_hadamard ih hK
    simpa [pow_succ] using hprod

end HadamardCP

-- ============================================================================
-- Part 4: Finite-Z replacement for "no kink"
-- ============================================================================

section FiniteZChains

/-- **Finite-`Z` exact integer chain local floor:**
For an exact integer local model with `Z > 0` total histories (uniform over `Fin Z` or weighted by
non-negative integer multiplicities `mult : ω → ℤ` summing to `Z`) and `±1`-valued outcomes
`a j l ∈ {-1, +1}`, the integer disagreement counts `D(j, k) := (Z - ∑ l, mult l * a j l * a k l) / 2`
satisfy `D(0, M) ≤ ∑_{j < M} D(j, j + 1)` — in particular, `Z ≤ ∑_j D(j, j + 1)` when `D(0, M) = Z`. -/
theorem finite_Z_chain_local_disagreement_ge {ω : Type*} [Fintype ω]
    (mult : ω → ℤ) (hmult : ∀ l, 0 ≤ mult l) (hZ : ∑ l, mult l = Z)
    (a : ℕ → ω → ℤ) (ha : ∀ j l, a j l = 1 ∨ a j l = -1)
    (M : ℕ) (hflip : ∑ l, mult l * a 0 l * a M l = -Z) :
    2 * Z ≤ ∑ j ∈ Finset.range M, (Z - ∑ l, mult l * a j l * a (j + 1) l) := by
  have hpt : ∀ l, 1 - a 0 l * a M l ≤ ∑ j ∈ Finset.range M, (1 - a j l * a (j + 1) l) := by
    intro l
    have hcast := pm_one_chain_triangle (fun j => (a j l : ℝ))
      (fun j => by rcases ha j l with h | h <;> simp [h]) M
    have h2 : (1 - (a 0 l : ℝ) * (a M l : ℝ)) ≤
        ∑ j ∈ Finset.range M, (1 - (a j l : ℝ) * (a (j + 1) l : ℝ)) := by
      have hsum_div : ∑ j ∈ Finset.range M, (1 - (a j l : ℝ) * (a (j + 1) l : ℝ)) / 2 =
          (∑ j ∈ Finset.range M, (1 - (a j l : ℝ) * (a (j + 1) l : ℝ))) / 2 := by
        rw [Finset.sum_div]
      rw [hsum_div] at hcast; linarith
    exact_mod_cast h2
  have hrew : ∀ j k, Z - ∑ l, mult l * a j l * a k l =
      ∑ l, mult l * (1 - a j l * a k l) := by
    intro j k
    rw [← hZ, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro l _; ring
  have h0M : 2 * Z = ∑ l, mult l * (1 - a 0 l * a M l) := by
    rw [← hrew 0 M, hflip]; ring
  rw [h0M]
  calc ∑ l, mult l * (1 - a 0 l * a M l)
      ≤ ∑ l, mult l * ∑ j ∈ Finset.range M, (1 - a j l * a (j + 1) l) := by
        apply Finset.sum_le_sum; intro l _
        exact mul_le_mul_of_nonneg_left (hpt l) (hmult l)
    _ = ∑ l, ∑ j ∈ Finset.range M, mult l * (1 - a j l * a (j + 1) l) := by
        apply Finset.sum_congr rfl; intro l _; rw [Finset.mul_sum]
    _ = ∑ j ∈ Finset.range M, ∑ l, mult l * (1 - a j l * a (j + 1) l) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range M, (Z - ∑ l, mult l * a j l * a (j + 1) l) := by
        apply Finset.sum_congr rfl; intro j _; rw [← hrew j (j + 1)]

/-- **Finite-`Z` strict non-collapsed chain resolution threshold (`M < Z`):**
If every step of an `M`-step chain has at least `c` disagreeing histories (`c ≤ D j`, with `c = 1`
for general distinct settings or `c = 2` for unbiased even-`Z` distinct settings) and the chain
violates the local floor (`∑ j, D j < Z`), then `c * M < Z`. -/
theorem finite_Z_strict_chain_requires_Z_gt (M : ℕ) (c Z : ℤ) (D : Fin M → ℤ)
    (hstep : ∀ j : Fin M, c ≤ D j) (hviol : ∑ j : Fin M, D j < Z) :
    c * (M : ℤ) < Z := by
  have hsum : c * (M : ℤ) ≤ ∑ j : Fin M, D j := by
    calc c * (M : ℤ) = ∑ _j : Fin M, c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j : Fin M, D j := Finset.sum_le_sum fun j _ => hstep j
  linarith

end FiniteZChains

end CorrelationBudget
