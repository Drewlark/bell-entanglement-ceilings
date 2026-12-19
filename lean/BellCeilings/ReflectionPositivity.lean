/-
Copyright (c) 2026. Released under the MIT license.

# Reflection positivity gives Tsirelson's bound for mirror-symmetric positive laws

A mirror-symmetric all-at-once law with positive weights has the same lab weights `M(x, a, u) ≥ 0` on both sides
and a crossing kernel `K(u, v) = K(v, u) ≥ 0` between the two boundary states. With
`F x = M(x, +) + M(x, -)` and `G x = M(x, +) - M(x, -)`, the setting-pair frequencies are `⟨F x, K F y⟩` and the
correlators are `⟨G x, K G y⟩ / ⟨F x, K F y⟩`, so `|G x| ≤ F x` entrywise.

* `crossForm_le_of_abs_le`: for an entrywise non-negative kernel, `|g| ≤ f` gives `⟨g, K g⟩ ≤ ⟨f, K f⟩`.
* `chsh_le_of_posSemidef`: for a symmetric positive semidefinite form, four vectors with `⟨v, K v⟩ ≤ 1` have
  CHSH combination at most `2√2` (Tsirelson's sum-of-squares argument, written for the form).
* `reflection_positive_chsh_le`: **a reflection-positive mirror law with flat setting frequencies obeys
  `|S| ≤ 2√2`.** A completely positive kernel gives instead `S ≤ 2` (`chsh_le_all_pairs` with `ΔZ = 0`); a kernel
  that is only non-negative reaches 4 (`notes/NOTE_reflection_positivity.md`).
* `crossForm_nonneg_of_posSemidef`: Mathlib's `Matrix.PosSemidef` supplies the positivity hypothesis.
-/
import Mathlib

namespace CorrelationBudget

open Real Finset

section ReflectionPositive

variable {σ X : Type*} [Fintype σ]

/-- The crossing form `⟨f, K g⟩ = ∑ᵢ ∑ⱼ f i K i j g j`. -/
def crossForm (K : σ → σ → ℝ) (f g : σ → ℝ) : ℝ := ∑ i, ∑ j, f i * K i j * g j

lemma crossForm_add_left (K : σ → σ → ℝ) (f g h : σ → ℝ) :
    crossForm K (f + g) h = crossForm K f h + crossForm K g h := by
  simp only [crossForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma crossForm_sub_left (K : σ → σ → ℝ) (f g h : σ → ℝ) :
    crossForm K (f - g) h = crossForm K f h - crossForm K g h := by
  simp only [crossForm, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma crossForm_smul_left (K : σ → σ → ℝ) (c : ℝ) (f h : σ → ℝ) :
    crossForm K (c • f) h = c * crossForm K f h := by
  simp only [crossForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma crossForm_add_right (K : σ → σ → ℝ) (f g h : σ → ℝ) :
    crossForm K f (g + h) = crossForm K f g + crossForm K f h := by
  simp only [crossForm, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma crossForm_sub_right (K : σ → σ → ℝ) (f g h : σ → ℝ) :
    crossForm K f (g - h) = crossForm K f g - crossForm K f h := by
  simp only [crossForm, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma crossForm_smul_right (K : σ → σ → ℝ) (c : ℝ) (f h : σ → ℝ) :
    crossForm K f (c • h) = c * crossForm K f h := by
  simp only [crossForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma crossForm_neg_left (K : σ → σ → ℝ) (f h : σ → ℝ) :
    crossForm K (-f) h = -crossForm K f h := by
  simp only [crossForm, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma crossForm_neg_right (K : σ → σ → ℝ) (f h : σ → ℝ) :
    crossForm K f (-h) = -crossForm K f h := by
  simp only [crossForm, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma crossForm_symm (K : σ → σ → ℝ) (hK : ∀ i j, K i j = K j i) (f g : σ → ℝ) :
    crossForm K f g = crossForm K g f := by
  unfold crossForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hK j i]; ring

/-- For an entrywise non-negative kernel, `|g| ≤ f` entrywise gives `⟨g, K g⟩ ≤ ⟨f, K f⟩`. -/
theorem crossForm_le_of_abs_le (K : σ → σ → ℝ) (hK : ∀ i j, 0 ≤ K i j) (f g : σ → ℝ)
    (hg : ∀ i, |g i| ≤ f i) : crossForm K g g ≤ crossForm K f f := by
  unfold crossForm
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc g i * K i j * g j ≤ |g i * K i j * g j| := le_abs_self _
    _ = |g i| * K i j * |g j| := by rw [abs_mul, abs_mul, abs_of_nonneg (hK i j)]
    _ ≤ f i * K i j * f j := by
        have hfi : 0 ≤ f i := (abs_nonneg _).trans (hg i)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hg i) (hK i j)) (hg j) (abs_nonneg _)
          (mul_nonneg hfi (hK i j))

/-- **Tsirelson's bound for a positive semidefinite form.** If `K` is symmetric and `⟨h, K h⟩ ≥ 0` for all `h`,
four vectors with `⟨v, K v⟩ ≤ 1` have `⟨a₀,b₀⟩ - ⟨a₀,b₁⟩ + ⟨a₁,b₀⟩ + ⟨a₁,b₁⟩ ≤ 2√2`. The proof is the
sum of squares `⟨√2 a₀ - (b₀ - b₁)⟩² + ⟨√2 a₁ - (b₀ + b₁)⟩² ≥ 0`. -/
theorem chsh_le_of_posSemidef (K : σ → σ → ℝ) (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ h : σ → ℝ, 0 ≤ crossForm K h h) (a₀ a₁ b₀ b₁ : σ → ℝ)
    (ha₀ : crossForm K a₀ a₀ ≤ 1) (ha₁ : crossForm K a₁ a₁ ≤ 1)
    (hb₀ : crossForm K b₀ b₀ ≤ 1) (hb₁ : crossForm K b₁ b₁ ≤ 1) :
    crossForm K a₀ b₀ - crossForm K a₀ b₁ + crossForm K a₁ b₀ + crossForm K a₁ b₁ ≤ 2 * √2 := by
  set r := √2 with hr_def
  have hr : r * r = 2 := Real.mul_self_sqrt (by norm_num)
  have hr0 : 0 < r := by positivity
  have h₁ := hpsd (r • a₀ - (b₀ - b₁))
  have h₂ := hpsd (r • a₁ - (b₀ + b₁))
  simp only [crossForm_sub_left, crossForm_sub_right, crossForm_add_left, crossForm_add_right,
    crossForm_smul_left, crossForm_smul_right] at h₁ h₂
  have s₀ : r * crossForm K b₀ a₀ = r * crossForm K a₀ b₀ := by rw [crossForm_symm K hsym b₀ a₀]
  have s₁ : r * crossForm K b₁ a₀ = r * crossForm K a₀ b₁ := by rw [crossForm_symm K hsym b₁ a₀]
  have s₂ : r * crossForm K b₀ a₁ = r * crossForm K a₁ b₀ := by rw [crossForm_symm K hsym b₀ a₁]
  have s₃ : r * crossForm K b₁ a₁ = r * crossForm K a₁ b₁ := by rw [crossForm_symm K hsym b₁ a₁]
  have e₀ : r * (r * crossForm K a₀ a₀) = 2 * crossForm K a₀ a₀ := by rw [← mul_assoc, hr]
  have e₁ : r * (r * crossForm K a₁ a₁) = 2 * crossForm K a₁ a₁ := by rw [← mul_assoc, hr]
  have key : r * (crossForm K a₀ b₀ - crossForm K a₀ b₁ + crossForm K a₁ b₀ + crossForm K a₁ b₁) ≤ 4 := by
    linarith
  nlinarith

/-- Mathlib's positive semidefiniteness supplies the hypothesis of `chsh_le_of_posSemidef`. -/
theorem crossForm_nonneg_of_posSemidef (A : Matrix σ σ ℝ) (hA : A.PosSemidef) (h : σ → ℝ) :
    0 ≤ crossForm (fun i j => A i j) h h := by
  have hform : crossForm (fun i j => A i j) h h = dotProduct (star h) (Matrix.mulVec A h) := by
    simp only [crossForm, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hform]
  exact hA.dotProduct_mulVec_nonneg h

/-- **A reflection-positive mirror law with flat setting frequencies obeys Tsirelson's bound.** With the same lab
weights on both sides (`|G x| ≤ F x`), an entrywise non-negative, symmetric, positive semidefinite crossing kernel,
and `⟨F x, K F y⟩ = 1` for every pair of settings, the correlators `⟨G x, K G y⟩ / ⟨F x, K F y⟩` satisfy
`|S| ≤ 2√2` for any four settings. -/
theorem reflection_positive_chsh_le (K : σ → σ → ℝ) (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ h : σ → ℝ, 0 ≤ crossForm K h h) (hnn : ∀ i j, 0 ≤ K i j) (F G : X → σ → ℝ)
    (hG : ∀ x s, |G x s| ≤ F x s) (hflat : ∀ x y, crossForm K (F x) (F y) = 1) (x₀ x₁ y₀ y₁ : X) :
    |crossForm K (G x₀) (G y₀) / crossForm K (F x₀) (F y₀)
      - crossForm K (G x₀) (G y₁) / crossForm K (F x₀) (F y₁)
      + crossForm K (G x₁) (G y₀) / crossForm K (F x₁) (F y₀)
      + crossForm K (G x₁) (G y₁) / crossForm K (F x₁) (F y₁)| ≤ 2 * √2 := by
  simp only [hflat, div_one]
  have hQ : ∀ x, crossForm K (G x) (G x) ≤ 1 := fun x =>
    (crossForm_le_of_abs_le K hnn (F x) (G x) (hG x)).trans (hflat x x).le
  have hQn : ∀ x, crossForm K (-G x) (-G x) ≤ 1 := fun x => by
    rw [crossForm_neg_left, crossForm_neg_right, neg_neg]; exact hQ x
  have up := chsh_le_of_posSemidef K hsym hpsd (G x₀) (G x₁) (G y₀) (G y₁) (hQ x₀) (hQ x₁) (hQ y₀) (hQ y₁)
  have lo := chsh_le_of_posSemidef K hsym hpsd (-G x₀) (-G x₁) (G y₀) (G y₁) (hQn x₀) (hQn x₁) (hQ y₀) (hQ y₁)
  simp only [crossForm_neg_left] at lo
  rw [abs_le]; constructor <;> linarith

end ReflectionPositive

end CorrelationBudget
