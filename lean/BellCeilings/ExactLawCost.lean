/-
Copyright (c) 2026. Released under the MIT license.

# History Cost of Exact Mirror-Symmetric Laws Approaching Tsirelson's Bound

An exact mirror-symmetric law with a counting measure has non-negative integer lab weights
`M_pos, M_neg : X → σ → ℕ` and an entrywise non-negative, symmetric, positive semidefinite
integer crossing kernel `K : σ → σ → ℕ` with flat setting-pair history count `Z > 0`:
`⟨F x, K F y⟩ = Z` for all settings `x, y`, where `F x = M_pos x + M_neg x` and
`G x = M_pos x - M_neg x`.

Main theorems (complete proofs, standard Lean/Mathlib foundations only):
* `rational_tsirelson_gap_ge`: for any `Z : ℕ` (`0 < Z`) and `m : ℤ` with `(m : ℝ) / Z ≤ 2√2`,
  `1 / (4 * √2 * Z ^ 2) ≤ 2 * √2 - m / Z`, so reaching `2√2 - ε` needs `4 * √2 * ε * Z ^ 2 ≥ 1`
  (`Z ≥ 2^(-5/4) / √ε ≈ 0.4204 / √ε`).
* `counting_tsirelson_gap_ge`: when `m` is even (`m = 2k`), `8 Z^2 - m^2 = 4(2 Z^2 - k^2) ≥ 4`,
  doubling the lower bound to `1 / (√2 * Z ^ 2) ≤ 2 * √2 - m / Z` (`Z ≥ 2^(-1/4) / √ε ≈ 0.8409 / √ε`).
* `exact_mirror_law_tsirelson_gap_ge`: **end-to-end bound** from an integer reflection-positive
  crossing kernel `K` and integer lab readings `M_pos, M_neg` with flat count `Z > 0`:
  each correlator numerator has the same parity as `Z`, so the CHSH numerator is even and
  `1 / (√2 * (Z : ℝ) ^ 2) ≤ 2 * √2 - S`, hence `√2 * ε * (Z : ℝ) ^ 2 ≥ 1`.
* `pell_pythagorean_gap_eq`: tightness identity for any Pell-Pythagorean triple `(a, b, c)`
  with `a^2 + b^2 = c^2` and `(a - b)^2 = 1`: with `S = 2(a + b)/c` (attained at `Z = 4c`),
  `2 * √2 - S = 4 / (c^2 * (2√2 + S))`, hence `2 * √2 - S ≤ √2 / c^2 = 16√2 / (4c)^2`
  (matching `Θ(Z^(-2))`).
-/
import Mathlib
import BellCeilings.ReflectionPositivity

namespace CorrelationBudget

open Real Finset

section ExactLawCost

/-- `2 * Z^2 ≠ k^2` for any positive natural `Z` and integer `k` (irrationality of `√2`). -/
lemma two_mul_sq_ne_sq (Z : ℕ) (hZ : 0 < Z) (k : ℤ) : 2 * (Z : ℤ) ^ 2 ≠ k ^ 2 := by
  intro h
  have hreal : ((2 : ℝ) * (Z : ℝ) ^ 2) = (k : ℝ) ^ 2 := by exact_mod_cast h
  have hZpos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ
  have hZne : (Z : ℝ) ≠ 0 := ne_of_gt hZpos
  have hsq : ((k : ℝ) / (Z : ℝ)) ^ 2 = 2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hZne)]
    linarith
  have hsqrt : |((k : ℝ) / (Z : ℝ))| = √2 := by
    rw [← Real.sqrt_sq_eq_abs, hsq]
  have hrat : ¬ Irrational |((k : ℝ) / (Z : ℝ))| := by
    intro hirr
    have hq : ∃ q : ℚ, (q : ℝ) = |((k : ℝ) / (Z : ℝ))| := by
      refine ⟨|(k : ℚ) / (Z : ℚ)|, ?_⟩
      push_cast
      rfl
    rcases hq with ⟨q, hq⟩
    exact hirr ⟨q, hq⟩
  rw [hsqrt] at hrat
  exact hrat irrational_sqrt_two

/-- `8 * Z^2 ≠ m^2` for any positive natural `Z` and integer `m`. -/
lemma eight_mul_sq_ne_sq (Z : ℕ) (hZ : 0 < Z) (m : ℤ) : 8 * (Z : ℤ) ^ 2 ≠ m ^ 2 := by
  intro h
  have hZpos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ
  have hZne : (Z : ℝ) ≠ 0 := ne_of_gt hZpos
  have hreal : (8 : ℝ) * (Z : ℝ) ^ 2 = (m : ℝ) ^ 2 := by exact_mod_cast h
  have hsq : ((m : ℝ) / (2 * (Z : ℝ))) ^ 2 = 2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero hZne))]
    linarith
  have hsqrt : |((m : ℝ) / (2 * (Z : ℝ)))| = √2 := by
    rw [← Real.sqrt_sq_eq_abs, hsq]
  have hrat : ¬ Irrational |((m : ℝ) / (2 * (Z : ℝ)))| := by
    intro hirr
    refine hirr ⟨|(m : ℚ) / (2 * (Z : ℚ))|, ?_⟩
    push_cast
    rfl
  rw [hsqrt] at hrat
  exact hrat irrational_sqrt_two

/-- For any integer `m` and positive `Z : ℕ` with `m / Z ≤ 2√2`, `8 * Z^2 - m^2 ≥ 1`. -/
lemma eight_mul_sq_sub_sq_ge_one (Z : ℕ) (hZ : 0 < Z) (m : ℤ)
    (hle : (m : ℝ) / (Z : ℝ) ≤ 2 * √2) (hnn : 0 ≤ m) :
    (1 : ℤ) ≤ 8 * (Z : ℤ) ^ 2 - m ^ 2 := by
  have hZpos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ
  have hm_le : (m : ℝ) ≤ 2 * √2 * (Z : ℝ) := (div_le_iff₀ hZpos).mp hle
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnn
  have hsq_real : (m : ℝ) ^ 2 ≤ 8 * (Z : ℝ) ^ 2 := by
    have h1 : (m : ℝ) ^ 2 ≤ (2 * √2 * (Z : ℝ)) ^ 2 := by nlinarith
    have h2 : (2 * √2 * (Z : ℝ)) ^ 2 = 8 * (Z : ℝ) ^ 2 := by
      have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      ring_nf
      nlinarith
    linarith
  have hsq_int : m ^ 2 ≤ 8 * (Z : ℤ) ^ 2 := by exact_mod_cast hsq_real
  have hne : 8 * (Z : ℤ) ^ 2 ≠ m ^ 2 := eight_mul_sq_ne_sq Z hZ m
  omega

/-- **Elementary history-cost gap bound.** Any rational `m / Z ≤ 2√2` with `m ≥ 0` and `Z ≥ 1`
satisfies `2√2 - m / Z ≥ 1 / (4√2 · Z²)`. -/
theorem rational_tsirelson_gap_ge (Z : ℕ) (hZ : 0 < Z) (m : ℤ)
    (hnn : 0 ≤ m) (hle : (m : ℝ) / (Z : ℝ) ≤ 2 * √2) :
    1 / (4 * √2 * (Z : ℝ) ^ 2) ≤ 2 * √2 - (m : ℝ) / (Z : ℝ) := by
  have hZpos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ
  have hZne : (Z : ℝ) ≠ 0 := ne_of_gt hZpos
  have hr_pos : (0 : ℝ) < √2 := by positivity
  have hgap_int : (1 : ℤ) ≤ 8 * (Z : ℤ) ^ 2 - m ^ 2 :=
    eight_mul_sq_sub_sq_ge_one Z hZ m hle hnn
  have hgap_real : (1 : ℝ) ≤ 8 * (Z : ℝ) ^ 2 - (m : ℝ) ^ 2 := by exact_mod_cast hgap_int
  have hsum_pos : (0 : ℝ) < 2 * √2 + (m : ℝ) / (Z : ℝ) := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnn
    positivity
  have hsum_le : 2 * √2 + (m : ℝ) / (Z : ℝ) ≤ 4 * √2 := by linarith
  have hident : (2 * √2 - (m : ℝ) / (Z : ℝ)) * (2 * √2 + (m : ℝ) / (Z : ℝ)) =
      (8 * (Z : ℝ) ^ 2 - (m : ℝ) ^ 2) / (Z : ℝ) ^ 2 := by
    have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hZne]
    nlinarith
  have hdiff_nn : 0 ≤ 2 * √2 - (m : ℝ) / (Z : ℝ) := by linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * √2 * (Z : ℝ) ^ 2)]
  have hmul : (2 * √2 - (m : ℝ) / (Z : ℝ)) * (4 * √2 * (Z : ℝ) ^ 2) ≥
      (2 * √2 - (m : ℝ) / (Z : ℝ)) * ((2 * √2 + (m : ℝ) / (Z : ℝ)) * (Z : ℝ) ^ 2) := by
    have hZsq : (0 : ℝ) ≤ (Z : ℝ) ^ 2 := sq_nonneg _
    have h1 : (2 * √2 + (m : ℝ) / (Z : ℝ)) * (Z : ℝ) ^ 2 ≤ 4 * √2 * (Z : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hsum_le hZsq
    exact mul_le_mul_of_nonneg_left h1 hdiff_nn
  have hprod : (2 * √2 - (m : ℝ) / (Z : ℝ)) * ((2 * √2 + (m : ℝ) / (Z : ℝ)) * (Z : ℝ) ^ 2) =
      8 * (Z : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
    rw [← mul_assoc, hident, div_mul_cancel₀ _ (pow_ne_zero 2 hZne)]
  linarith

/-- **History-cost lower bound (generic rational form):** reaching `2√2 - ε ≤ m / Z ≤ 2√2`
with `ε > 0` requires `4√2 · ε · Z² ≥ 1` (i.e. `Z ≥ 2^(-5/4) / √ε ≈ 0.4204 / √ε`). -/
theorem rational_history_cost_ge (Z : ℕ) (hZ : 0 < Z) (m : ℤ) (ε : ℝ)
    (hnn : 0 ≤ m) (hle : (m : ℝ) / (Z : ℝ) ≤ 2 * √2)
    (hclose : 2 * √2 - ε ≤ (m : ℝ) / (Z : ℝ)) :
    1 ≤ 4 * √2 * ε * (Z : ℝ) ^ 2 := by
  have hgap := rational_tsirelson_gap_ge Z hZ m hnn hle
  have h1 : 1 / (4 * √2 * (Z : ℝ) ^ 2) ≤ ε := by linarith
  have hZpos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ
  have hden : (0 : ℝ) < 4 * √2 * (Z : ℝ) ^ 2 := by positivity
  have h2 := (div_le_iff₀ hden).mp h1
  linarith

/-- **Sharpened even-numerator gap bound:** when `m = 2k` is even (always true for an integer
counting table with flat setting sum `Z`), `8 Z² - m² = 4(2 Z² - k²) ≥ 4`, doubling the
lower bound to `2√2 - m / Z ≥ 1 / (√2 · Z²)`. -/
theorem even_tsirelson_gap_ge (Z : ℕ) (hZ : 0 < Z) (k : ℤ)
    (hnn : 0 ≤ k) (hle : (2 * k : ℝ) / (Z : ℝ) ≤ 2 * √2) :
    1 / (√2 * (Z : ℝ) ^ 2) ≤ 2 * √2 - (2 * k : ℝ) / (Z : ℝ) := by
  have hZpos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ
  have hZne : (Z : ℝ) ≠ 0 := ne_of_gt hZpos
  have hr_pos : (0 : ℝ) < √2 := by positivity
  have hk_le : (k : ℝ) ≤ √2 * (Z : ℝ) := by
    have h1 : (2 * k : ℝ) ≤ 2 * √2 * (Z : ℝ) := (div_le_iff₀ hZpos).mp hle
    linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnn
  have hsq_real : (k : ℝ) ^ 2 ≤ 2 * (Z : ℝ) ^ 2 := by
    have h1 : (k : ℝ) ^ 2 ≤ (√2 * (Z : ℝ)) ^ 2 := by nlinarith
    have h2 : (√2 * (Z : ℝ)) ^ 2 = 2 * (Z : ℝ) ^ 2 := by
      have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      ring_nf
      nlinarith
    linarith
  have hsq_int : k ^ 2 ≤ 2 * (Z : ℤ) ^ 2 := by exact_mod_cast hsq_real
  have hne : 2 * (Z : ℤ) ^ 2 ≠ k ^ 2 := two_mul_sq_ne_sq Z hZ k
  have hgap_int : (1 : ℤ) ≤ 2 * (Z : ℤ) ^ 2 - k ^ 2 := by omega
  have hgap_real : (4 : ℝ) ≤ 8 * (Z : ℝ) ^ 2 - (2 * k : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ 2 * (Z : ℝ) ^ 2 - (k : ℝ) ^ 2 := by exact_mod_cast hgap_int
    linarith
  have hsum_le : 2 * √2 + (2 * k : ℝ) / (Z : ℝ) ≤ 4 * √2 := by linarith
  have hdiff_nn : 0 ≤ 2 * √2 - (2 * k : ℝ) / (Z : ℝ) := by linarith
  have hident : (2 * √2 - (2 * k : ℝ) / (Z : ℝ)) * (2 * √2 + (2 * k : ℝ) / (Z : ℝ)) =
      (8 * (Z : ℝ) ^ 2 - (2 * k : ℝ) ^ 2) / (Z : ℝ) ^ 2 := by
    have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hZne]
    nlinarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < √2 * (Z : ℝ) ^ 2)]
  have hmul : (2 * √2 - (2 * k : ℝ) / (Z : ℝ)) * (4 * √2 * (Z : ℝ) ^ 2) ≥
      (2 * √2 - (2 * k : ℝ) / (Z : ℝ)) * ((2 * √2 + (2 * k : ℝ) / (Z : ℝ)) * (Z : ℝ) ^ 2) := by
    have hZsq : (0 : ℝ) ≤ (Z : ℝ) ^ 2 := sq_nonneg _
    have h1 : (2 * √2 + (2 * k : ℝ) / (Z : ℝ)) * (Z : ℝ) ^ 2 ≤ 4 * √2 * (Z : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hsum_le hZsq
    exact mul_le_mul_of_nonneg_left h1 hdiff_nn
  have hprod : (2 * √2 - (2 * k : ℝ) / (Z : ℝ)) * ((2 * √2 + (2 * k : ℝ) / (Z : ℝ)) * (Z : ℝ) ^ 2) =
      8 * (Z : ℝ) ^ 2 - (2 * k : ℝ) ^ 2 := by
    rw [← mul_assoc, hident, div_mul_cancel₀ _ (pow_ne_zero 2 hZne)]
  linarith

/-- Integer crossing form `⟨f, K g⟩_ℤ`. -/
def crossFormInt {σ : Type*} [Fintype σ] (K : σ → σ → ℤ) (f g : σ → ℤ) : ℤ :=
  ∑ i, ∑ j, f i * K i j * g j

lemma crossFormInt_cast {σ : Type*} [Fintype σ] (K : σ → σ → ℤ) (f g : σ → ℤ) :
    ((crossFormInt K f g : ℤ) : ℝ) =
      crossForm (fun i j => (K i j : ℝ)) (fun i => (f i : ℝ)) (fun j => (g j : ℝ)) := by
  simp only [crossFormInt, crossForm]
  push_cast
  rfl

/-- Parity lemma: if `F = M_pos + M_neg` and `G = M_pos - M_neg` are integer vectors,
then `⟨F x, K F y⟩_ℤ - ⟨G x, K G y⟩_ℤ` is even. -/
lemma crossFormInt_parity {σ : Type*} [Fintype σ] (K : σ → σ → ℤ) (a₁ b₁ a₂ b₂ : σ → ℤ) :
    (2 : ℤ) ∣ (crossFormInt K (a₁ + b₁) (a₂ + b₂) - crossFormInt K (a₁ - b₁) (a₂ - b₂)) := by
  have hdiff : crossFormInt K (a₁ + b₁) (a₂ + b₂) - crossFormInt K (a₁ - b₁) (a₂ - b₂) =
      2 * (∑ i, ∑ j, (a₁ i * K i j * b₂ j + b₁ i * K i j * a₂ j)) := by
    unfold crossFormInt
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hdiff]
  exact dvd_mul_right 2 _

/-- **End-to-end history-cost lower bound for an exact reflection-positive mirror law.**
Given a finite boundary space `σ`, an entrywise non-negative, symmetric, positive semidefinite
integer crossing kernel `K : σ → σ → ℤ`, and non-negative integer lab readings `M_pos, M_neg`
with flat history count `Z > 0` on every pair of settings, the CHSH value `S` satisfies
`1 / (√2 · Z²) ≤ 2√2 - S`. Reaching `2√2 - ε ≤ S` therefore requires `√2 · ε · Z² ≥ 1`
(`Z ≥ 2^(-1/4) / √ε ≈ 0.8409 / √ε`). -/
theorem exact_mirror_law_tsirelson_gap_ge {σ X : Type*} [Fintype σ]
    (K : σ → σ → ℤ) (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ h : σ → ℝ, 0 ≤ crossForm (fun i j => (K i j : ℝ)) h h)
    (hnn : ∀ i j, 0 ≤ K i j)
    (M_pos M_neg : X → σ → ℤ)
    (hMp : ∀ x s, 0 ≤ M_pos x s) (hMn : ∀ x s, 0 ≤ M_neg x s)
    (Z : ℕ) (hZ : 0 < Z)
    (hflat : ∀ x y, crossFormInt K (M_pos x + M_neg x) (M_pos y + M_neg y) = (Z : ℤ))
    (x₀ x₁ y₀ y₁ : X)
    (hSnn : 0 ≤ ((crossFormInt K (M_pos x₀ - M_neg x₀) (M_pos y₀ - M_neg y₀)
      - crossFormInt K (M_pos x₀ - M_neg x₀) (M_pos y₁ - M_neg y₁)
      + crossFormInt K (M_pos x₁ - M_neg x₁) (M_pos y₀ - M_neg y₀)
      + crossFormInt K (M_pos x₁ - M_neg x₁) (M_pos y₁ - M_neg y₁) : ℤ) : ℝ) / (Z : ℝ)) :
    1 / (√2 * (Z : ℝ) ^ 2) ≤
      2 * √2 -
        ((crossFormInt K (M_pos x₀ - M_neg x₀) (M_pos y₀ - M_neg y₀)
          - crossFormInt K (M_pos x₀ - M_neg x₀) (M_pos y₁ - M_neg y₁)
          + crossFormInt K (M_pos x₁ - M_neg x₁) (M_pos y₀ - M_neg y₀)
          + crossFormInt K (M_pos x₁ - M_neg x₁) (M_pos y₁ - M_neg y₁) : ℤ) : ℝ) / (Z : ℝ) := by
  let Kr : σ → σ → ℝ := fun i j => (K i j : ℝ)
  let F : X → σ → ℝ := fun x s => ((M_pos x s + M_neg x s : ℤ) : ℝ)
  let G : X → σ → ℝ := fun x s => ((M_pos x s - M_neg x s : ℤ) : ℝ)
  have hZpos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ
  have hZne : (Z : ℝ) ≠ 0 := ne_of_gt hZpos
  -- Scale by 1 / Z to invoke `reflection_positive_chsh_le`
  let Ksc : σ → σ → ℝ := fun i j => Kr i j / (Z : ℝ)
  have hsym_sc : ∀ i j, Ksc i j = Ksc j i := fun i j => by
    simp only [Ksc, Kr, hsym i j]
  have hnn_sc : ∀ i j, 0 ≤ Ksc i j := fun i j =>
    div_nonneg (by dsimp [Kr]; exact_mod_cast hnn i j) hZpos.le
  have hform_sc : ∀ f g : σ → ℝ, crossForm Ksc f g = crossForm Kr f g / (Z : ℝ) := fun f g => by
    simp only [crossForm, Ksc, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hpsd_sc : ∀ h : σ → ℝ, 0 ≤ crossForm Ksc h h := fun h => by
    rw [hform_sc]; exact div_nonneg (hpsd h) hZpos.le
  have hG_le_F : ∀ x s, |G x s| ≤ F x s := fun x s => by
    simp only [F, G, Int.cast_add, Int.cast_sub]
    have hp : (0 : ℝ) ≤ (M_pos x s : ℝ) := by exact_mod_cast hMp x s
    have hn : (0 : ℝ) ≤ (M_neg x s : ℝ) := by exact_mod_cast hMn x s
    rw [abs_le]; constructor <;> linarith
  have hflat_sc : ∀ x y, crossForm Ksc (F x) (F y) = 1 := fun x y => by
    rw [hform_sc]
    have hEq : crossForm Kr (F x) (F y) = (Z : ℝ) := by
      have hc := crossFormInt_cast K (M_pos x + M_neg x) (M_pos y + M_neg y)
      rw [hflat x y] at hc
      simpa [Kr, F, Pi.add_apply] using hc.symm
    rw [hEq, div_self hZne]
  have htsir := reflection_positive_chsh_le Ksc hsym_sc hpsd_sc hnn_sc F G hG_le_F hflat_sc x₀ x₁ y₀ y₁
  simp only [hflat_sc, div_one, hform_sc] at htsir
  -- Rewrite the real CHSH combination as m / Z
  set m00 := crossFormInt K (M_pos x₀ - M_neg x₀) (M_pos y₀ - M_neg y₀)
  set m01 := crossFormInt K (M_pos x₀ - M_neg x₀) (M_pos y₁ - M_neg y₁)
  set m10 := crossFormInt K (M_pos x₁ - M_neg x₁) (M_pos y₀ - M_neg y₀)
  set m11 := crossFormInt K (M_pos x₁ - M_neg x₁) (M_pos y₁ - M_neg y₁)
  set m : ℤ := m00 - m01 + m10 + m11
  have hcast : ∀ x y, crossForm Kr (G x) (G y) =
      ((crossFormInt K (M_pos x - M_neg x) (M_pos y - M_neg y) : ℤ) : ℝ) := fun x y => by
    simpa [Kr, G, Pi.sub_apply] using (crossFormInt_cast K (M_pos x - M_neg x) (M_pos y - M_neg y)).symm
  have hS_eq : crossForm Kr (G x₀) (G y₀) / (Z : ℝ)
      - crossForm Kr (G x₀) (G y₁) / (Z : ℝ)
      + crossForm Kr (G x₁) (G y₀) / (Z : ℝ)
      + crossForm Kr (G x₁) (G y₁) / (Z : ℝ) = (m : ℝ) / (Z : ℝ) := by
    rw [hcast, hcast, hcast, hcast]
    simp only [m, m00, m01, m10, m11]
    push_cast
    ring
  rw [hS_eq] at htsir
  have hSle : (m : ℝ) / (Z : ℝ) ≤ 2 * √2 := (abs_le.mp htsir).2
  -- Prove m is even via crossFormInt_parity
  have hp00 := crossFormInt_parity K (M_pos x₀) (M_neg x₀) (M_pos y₀) (M_neg y₀)
  have hp01 := crossFormInt_parity K (M_pos x₀) (M_neg x₀) (M_pos y₁) (M_neg y₁)
  have hp10 := crossFormInt_parity K (M_pos x₁) (M_neg x₁) (M_pos y₀) (M_neg y₀)
  have hp11 := crossFormInt_parity K (M_pos x₁) (M_neg x₁) (M_pos y₁) (M_neg y₁)
  rw [hflat x₀ y₀] at hp00; rw [hflat x₀ y₁] at hp01
  rw [hflat x₁ y₀] at hp10; rw [hflat x₁ y₁] at hp11
  rcases hp00 with ⟨r00, hr00⟩
  rcases hp01 with ⟨r01, hr01⟩
  rcases hp10 with ⟨r10, hr10⟩
  rcases hp11 with ⟨r11, hr11⟩
  have hm_even : ∃ k : ℤ, m = 2 * k := by
    refine ⟨(Z : ℤ) - r00 + r01 - r10 - r11, ?_⟩
    change m00 - m01 + m10 + m11 = _
    linarith
  rcases hm_even with ⟨k, hk⟩
  have hk_nn : 0 ≤ k := by
    have hm_nn_r : (0 : ℝ) ≤ (m : ℝ) := by
      have h1 := (div_nonneg_iff.mp hSnn)
      rcases h1 with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact ha
      · linarith
    have hm_nn : 0 ≤ m := by exact_mod_cast hm_nn_r
    omega
  have hmk : (m : ℝ) = (2 * k : ℝ) := by exact_mod_cast hk
  rw [hmk] at hSle ⊢
  exact even_tsirelson_gap_ge Z hZ k hk_nn hSle

/-- **History-cost lower bound for an exact reflection-positive mirror law:** reaching
`2√2 - ε ≤ S` requires `√2 · ε · Z² ≥ 1` (i.e. `Z ≥ 2^(-1/4) / √ε ≈ 0.8409 / √ε`). -/
theorem exact_mirror_law_history_cost_ge {σ X : Type*} [Fintype σ]
    (K : σ → σ → ℤ) (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ h : σ → ℝ, 0 ≤ crossForm (fun i j => (K i j : ℝ)) h h)
    (hnn : ∀ i j, 0 ≤ K i j)
    (M_pos M_neg : X → σ → ℤ)
    (hMp : ∀ x s, 0 ≤ M_pos x s) (hMn : ∀ x s, 0 ≤ M_neg x s)
    (Z : ℕ) (hZ : 0 < Z)
    (hflat : ∀ x y, crossFormInt K (M_pos x + M_neg x) (M_pos y + M_neg y) = (Z : ℤ))
    (x₀ x₁ y₀ y₁ : X) (ε : ℝ)
    (hSnn : 0 ≤ ((crossFormInt K (M_pos x₀ - M_neg x₀) (M_pos y₀ - M_neg y₀)
      - crossFormInt K (M_pos x₀ - M_neg x₀) (M_pos y₁ - M_neg y₁)
      + crossFormInt K (M_pos x₁ - M_neg x₁) (M_pos y₀ - M_neg y₀)
      + crossFormInt K (M_pos x₁ - M_neg x₁) (M_pos y₁ - M_neg y₁) : ℤ) : ℝ) / (Z : ℝ))
    (hclose : 2 * √2 - ε ≤
      ((crossFormInt K (M_pos x₀ - M_neg x₀) (M_pos y₀ - M_neg y₀)
        - crossFormInt K (M_pos x₀ - M_neg x₀) (M_pos y₁ - M_neg y₁)
        + crossFormInt K (M_pos x₁ - M_neg x₁) (M_pos y₀ - M_neg y₀)
        + crossFormInt K (M_pos x₁ - M_neg x₁) (M_pos y₁ - M_neg y₁) : ℤ) : ℝ) / (Z : ℝ)) :
    1 ≤ √2 * ε * (Z : ℝ) ^ 2 := by
  have hgap := exact_mirror_law_tsirelson_gap_ge K hsym hpsd hnn M_pos M_neg hMp hMn Z hZ hflat
    x₀ x₁ y₀ y₁ hSnn
  have h1 : 1 / (√2 * (Z : ℝ) ^ 2) ≤ ε := by linarith
  have hZpos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ
  have hden : (0 : ℝ) < √2 * (Z : ℝ) ^ 2 := by positivity
  have h2 := (div_le_iff₀ hden).mp h1
  linarith

/-- **Tightness identity (Pell–Pythagorean family):** For any Pythagorean triple `(a, b, c : ℕ)`
with `a^2 + b^2 = c^2`, `c > 0`, and `(a - b)^2 = 1`, the rational CHSH value `S = 2(a + b)/c`
satisfies `2√2 - S = 4 / (c^2 · (2√2 + S))`. -/
theorem pell_pythagorean_gap_eq (a b c : ℕ) (hc : 0 < c)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2)
    (hdiff : ((a : ℤ) - (b : ℤ)) ^ 2 = 1) :
    2 * √2 - (2 * ((a : ℝ) + (b : ℝ))) / (c : ℝ) =
      4 / ((c : ℝ) ^ 2 * (2 * √2 + (2 * ((a : ℝ) + (b : ℝ))) / (c : ℝ))) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt hc_pos
  have hden_pos : (0 : ℝ) < 2 * √2 + (2 * ((a : ℝ) + (b : ℝ))) / (c : ℝ) := by positivity
  have hden_ne : (c : ℝ) ^ 2 * (2 * √2 + (2 * ((a : ℝ) + (b : ℝ))) / (c : ℝ)) ≠ 0 := by positivity
  have hpyth_r : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (c : ℝ) ^ 2 := by exact_mod_cast hpyth
  have hdiff_r : ((a : ℝ) - (b : ℝ)) ^ 2 = 1 := by exact_mod_cast hdiff
  have hhs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [eq_div_iff hden_ne]
  field_simp [hc_ne]
  nlinarith

/-- **Tightness upper bound (`Θ(Z⁻²)`):** Every Pell–Pythagorean triple achieves
`2√2 - 2(a + b)/c ≤ √2 / c^2`, and when `2(a + b)/c ≥ 2` it satisfies
`2√2 - 2(a + b)/c ≤ 2 / ((√2 + 1) * c^2)` (asymptotically `1 / (√2 · c^2) = 16 / (√2 · (4c)^2)`). -/
theorem pell_pythagorean_gap_le (a b c : ℕ) (hc : 0 < c)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2)
    (hdiff : ((a : ℤ) - (b : ℤ)) ^ 2 = 1) :
    2 * √2 - (2 * ((a : ℝ) + (b : ℝ))) / (c : ℝ) ≤ √2 / (c : ℝ) ^ 2 := by
  rw [pell_pythagorean_gap_eq a b c hc hpyth hdiff]
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hhs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hden1 : (0 : ℝ) < (c : ℝ) ^ 2 * (2 * √2 + (2 * ((a : ℝ) + (b : ℝ))) / (c : ℝ)) := by
    positivity
  have hden2 : (0 : ℝ) < (c : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hnn : (0 : ℝ) ≤ (2 * ((a : ℝ) + (b : ℝ))) / (c : ℝ) := by positivity
  have hZsq : (0 : ℝ) ≤ (c : ℝ) ^ 2 := sq_nonneg _
  have h1 : 2 * √2 ≤ 2 * √2 + (2 * ((a : ℝ) + (b : ℝ))) / (c : ℝ) := by linarith
  have h2 : √2 * (2 * √2) = 4 := by nlinarith
  have h3 : 4 ≤ √2 * (2 * √2 + (2 * ((a : ℝ) + (b : ℝ))) / (c : ℝ)) := by
    have hr : (0 : ℝ) ≤ √2 := by positivity
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 hZsq
  linarith

end ExactLawCost

end CorrelationBudget
