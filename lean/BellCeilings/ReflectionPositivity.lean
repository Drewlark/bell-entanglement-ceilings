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

Exact laws with an invertible boundary reading:
* `zeroOne_psd_isCP`: a positive semidefinite symmetric 0/1 matrix is completely positive, `B = ∑ᵢ (1/dᵢ) rᵢ rᵢᵀ`
  (a zero diagonal entry kills its row; ones are transitive, by the witness `e_i − e_j + e_k`).
* `isCP_conj`: complete positivity is preserved by `C (·) Cᵀ` with `C ≥ 0`.
* `psd_conj_zeroOne_isCP`: **if `C ≥ 0` is invertible, `B` is a symmetric 0/1 matrix and `C B Cᵀ` is positive
  semidefinite, then `C B Cᵀ` is completely positive** (`B = C⁻¹ (C B Cᵀ) (C⁻¹)ᵀ` is positive semidefinite).
* `cp_chsh_le_two`: a completely positive crossing with flat setting frequencies gives CHSH `≤ 2`
  (`chsh_le_all_pairs` with `ΔZ = 0`).
* `exact_law_invertible_reading_chsh_le_two`: the two combined, for mirror-symmetric exact laws.
-/
import Mathlib
import BellCeilings.MeasurementDependence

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

open Matrix

section ExactLawInertia

variable {σ : Type} {X : Type*} [Fintype σ] [DecidableEq σ]

/-- A kernel is completely positive if it is a non-negative combination of `w wᵀ` with `w ≥ 0`. -/
def IsCP (K : σ → σ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (w : ι → σ → ℝ),
    (∀ r, 0 ≤ c r) ∧ (∀ r i, 0 ≤ w r i) ∧ ∀ i j, K i j = ∑ r, c r * w r i * w r j

lemma crossForm_single (K : σ → σ → ℝ) (i j : σ) :
    crossForm K (Pi.single i 1) (Pi.single j 1) = K i j := by
  simp [crossForm, Pi.single_apply]

section ZeroOne

variable (B : σ → σ → ℝ) (h01 : ∀ i j, B i j = 0 ∨ B i j = 1) (hsym : ∀ i j, B i j = B j i)
  (hpsd : ∀ h : σ → ℝ, 0 ≤ crossForm B h h)
include h01 hsym hpsd

/-- In a PSD 0/1 matrix, a one in row `i` forces `B i i = 1` (witness `e_j − e_i`). -/
lemma zeroOne_diag (i j : σ) (hij : B i j = 1) : B i i = 1 := by
  rcases h01 i i with h | h
  · exfalso
    have hq := hpsd (Pi.single j 1 - Pi.single i 1)
    simp only [crossForm_sub_left, crossForm_sub_right, crossForm_single] at hq
    have hjj : B j j ≤ 1 := by rcases h01 j j with h' | h' <;> linarith
    rw [hsym j i, hij, h] at hq
    linarith
  · exact h

/-- In a PSD 0/1 matrix, ones are transitive (witness `e_i − e_j + e_k`). -/
lemma zeroOne_trans (i j k : σ) (hij : B i j = 1) (hjk : B j k = 1) : B i k = 1 := by
  rcases h01 i k with h | h
  · exfalso
    have hii := zeroOne_diag B h01 hsym hpsd i j hij
    have hjj := zeroOne_diag B h01 hsym hpsd j k hjk
    have hkk := zeroOne_diag B h01 hsym hpsd k j (by rw [hsym]; exact hjk)
    have hq := hpsd (Pi.single i 1 - Pi.single j 1 + Pi.single k 1)
    simp only [crossForm_add_left, crossForm_add_right, crossForm_sub_left, crossForm_sub_right,
      crossForm_single] at hq
    rw [hsym j i, hsym k i, hsym k j, hij, hjk, h, hii, hjj, hkk] at hq
    linarith
  · exact h

/-- Rows that share a one are equal. -/
lemma zeroOne_row (i j : σ) (hij : B i j = 1) (k : σ) : B i k = B j k := by
  rcases h01 j k with h | h
  · rcases h01 i k with h' | h'
    · rw [h, h']
    · exfalso
      have := zeroOne_trans B h01 hsym hpsd j i k (by rw [hsym]; exact hij) h'
      rw [h] at this; norm_num at this
  · rw [h]; exact zeroOne_trans B h01 hsym hpsd i j k hij h

/-- **A PSD symmetric 0/1 matrix is completely positive:** `B = ∑ᵢ (1/dᵢ) rᵢ rᵢᵀ` with `rᵢ` its rows and `dᵢ` the
number of ones in row `i`. -/
theorem zeroOne_psd_isCP : IsCP B := by
  let d : σ → ℝ := fun i => ∑ k, B i k
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j => by rcases h01 i j with h | h <;> simp [h]
  refine ⟨σ, inferInstance, fun i => 1 / d i, fun i k => B i k, fun i => ?_, hB0, fun a b => ?_⟩
  · exact div_nonneg zero_le_one (Finset.sum_nonneg fun k _ => hB0 i k)
  have hterm : ∀ i, 1 / d i * B i a * B i b = B i a * (1 / d a * B a b) := by
    intro i
    rcases h01 i a with h | h
    · rw [h]; ring
    · have hrow := zeroOne_row B h01 hsym hpsd i a h
      have hd : d i = d a := Finset.sum_congr rfl fun k _ => hrow k
      rw [h, hd, hrow b]; ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul]
  have hcol : ∑ i, B i a = d a := Finset.sum_congr rfl fun i _ => hsym i a
  rw [hcol]
  by_cases hd : d a = 0
  · have hrow0 : ∀ k, B a k = 0 := by
      intro k
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hB0 a k).mp hd k (Finset.mem_univ k)
      exact this
    rw [hrow0 b]; ring
  · field_simp

end ZeroOne

omit [DecidableEq σ] in
/-- Complete positivity is preserved by `C (·) Cᵀ` with `C ≥ 0`. -/
theorem isCP_conj (C B : σ → σ → ℝ) (hC0 : ∀ i j, 0 ≤ C i j) (hB : IsCP B) :
    IsCP (fun i j => ∑ k, ∑ l, C i k * B k l * C j l) := by
  obtain ⟨ι, _, c, w, hc, hw, hBw⟩ := hB
  refine ⟨ι, inferInstance, c, fun r i => ∑ k : σ, C i k * w r k, hc,
    fun r i => Finset.sum_nonneg fun k _ => mul_nonneg (hC0 i k) (hw r k), fun i j => ?_⟩
  show ∑ k, ∑ l, C i k * B k l * C j l = ∑ r, c r * (∑ k, C i k * w r k) * (∑ l, C j l * w r l)
  have lhs : ∑ k, ∑ l, C i k * B k l * C j l =
      ∑ k, ∑ l, ∑ r, c r * (C i k * w r k) * (C j l * w r l) := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hBw, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  have rhs : ∑ r, c r * (∑ k, C i k * w r k) * (∑ l, C j l * w r l) =
      ∑ r, ∑ k, ∑ l, c r * (C i k * w r k) * (C j l * w r l) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [lhs, rhs]
  calc ∑ k, ∑ l, ∑ r, c r * (C i k * w r k) * (C j l * w r l)
      = ∑ k, ∑ r, ∑ l, c r * (C i k * w r k) * (C j l * w r l) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ r, ∑ k, ∑ l, c r * (C i k * w r k) * (C j l * w r l) := Finset.sum_comm

/-- **An invertible non-negative reading preserves the shape.** If `C ≥ 0` is invertible, `B` is a symmetric 0/1
matrix and `C B Cᵀ` is positive semidefinite, then `C B Cᵀ` is completely positive. -/
theorem psd_conj_zeroOne_isCP (C B : Matrix σ σ ℝ) (hC0 : ∀ i j, 0 ≤ C i j) (hC : IsUnit C.det)
    (h01 : ∀ i j, B i j = 0 ∨ B i j = 1) (hsym : ∀ i j, B i j = B j i)
    (hK : (C * B * Cᵀ).PosSemidef) : IsCP (fun i j => (C * B * Cᵀ) i j) := by
  have hBpsd : B.PosSemidef := by
    have h := hK.mul_mul_conjTranspose_same C⁻¹
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have e : C⁻¹ * (C * B * Cᵀ) * (C⁻¹)ᵀ = B := by
      have h1 : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hC
      have h2 : Cᵀ * (C⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
      calc C⁻¹ * (C * B * Cᵀ) * (C⁻¹)ᵀ = (C⁻¹ * C) * B * (Cᵀ * (C⁻¹)ᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = B := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rwa [e] at h
  have hcp := isCP_conj (fun i j => C i j) (fun i j => B i j) hC0
    (zeroOne_psd_isCP (fun i j => B i j) h01 hsym
      (fun h => crossForm_nonneg_of_posSemidef B hBpsd h))
  have hfun : (fun i j => (C * B * Cᵀ) i j) = fun i j => ∑ k, ∑ l, C i k * B k l * C j l := by
    funext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hfun]; exact hcp

omit [DecidableEq σ] in
/-- The crossing form of a decomposed kernel. -/
lemma crossForm_of_decomp {ι : Type} [Fintype ι] (K : σ → σ → ℝ) (c : ι → ℝ) (w : ι → σ → ℝ)
    (hK : ∀ i j, K i j = ∑ r, c r * w r i * w r j) (f g : σ → ℝ) :
    crossForm K f g = ∑ r, c r * (∑ s, w r s * f s) * (∑ s, w r s * g s) := by
  unfold crossForm
  have lhs : ∑ i, ∑ j, f i * K i j * g j = ∑ i, ∑ j, ∑ r, c r * (w r i * f i) * (w r j * g j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hK, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  have rhs : ∑ r, c r * (∑ s, w r s * f s) * (∑ s, w r s * g s) =
      ∑ r, ∑ i, ∑ j, c r * (w r i * f i) * (w r j * g j) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [lhs, rhs]
  calc ∑ i, ∑ j, ∑ r, c r * (w r i * f i) * (w r j * g j)
      = ∑ i, ∑ r, ∑ j, c r * (w r i * f i) * (w r j * g j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ j, c r * (w r i * f i) * (w r j * g j) := Finset.sum_comm

/-- **A completely positive crossing with flat setting frequencies obeys Bell's bound.** With the same lab
weights on both sides (`|G x| ≤ F x`, `F ≥ 0`) and `⟨F x, K F y⟩ = 1` for every pair of settings,
`E(x₀,y₀) + E(x₀,y₁) + E(x₁,y₀) − E(x₁,y₁) ≤ 2`, through `chsh_le_all_pairs` with `ΔZ = 0`. -/
theorem cp_chsh_le_two (K : σ → σ → ℝ) (hK : IsCP K) (F G : X → σ → ℝ) (hF : ∀ x s, 0 ≤ F x s)
    (hG : ∀ x s, |G x s| ≤ F x s) (hflat : ∀ x y, crossForm K (F x) (F y) = 1) (x₀ x₁ y₀ y₁ : X) :
    crossForm K (G x₀) (G y₀) + crossForm K (G x₀) (G y₁) + crossForm K (G x₁) (G y₀)
      - crossForm K (G x₁) (G y₁) ≤ 2 := by
  obtain ⟨ι, _, c, w, hc, hw, hKw⟩ := hK
  let f : X → ι → ℝ := fun x r => √(c r) * ∑ s, w r s * F x s
  let D : X → ι → ℝ := fun x r => √(c r) * ∑ s, w r s * G x s
  have hsq : ∀ r, √(c r) * √(c r) = c r := fun r => Real.mul_self_sqrt (hc r)
  have hgram : ∀ x y, gram f x y = crossForm K (F x) (F y) := by
    intro x y
    rw [crossForm_of_decomp K c w hKw]
    unfold gram
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [f]
    rw [mul_mul_mul_comm, hsq r]; ring
  have hD : ∀ x y, ∑ r, D x r * D y r = crossForm K (G x) (G y) := by
    intro x y
    rw [crossForm_of_decomp K c w hKw]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [D]
    rw [mul_mul_mul_comm, hsq r]; ring
  have hf0 : ∀ x r, 0 ≤ f x r := fun x r =>
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun s _ => mul_nonneg (hw r s) (hF x s))
  have hDf : ∀ x r, |D x r| ≤ f x r := by
    intro x r
    simp only [D, f, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    calc |∑ s, w r s * G x s| ≤ ∑ s, |w r s * G x s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s, w r s * F x s := Finset.sum_le_sum fun s _ => by
          rw [abs_mul, abs_of_nonneg (hw r s)]; exact mul_le_mul_of_nonneg_left (hG x s) (hw r s)
  have hZ : ∀ u v, 1 - 0 ≤ gram f u v ∧ gram f u v ≤ 1 := fun u v => by
    rw [hgram, hflat]; constructor <;> norm_num
  have h := chsh_le_all_pairs f D hf0 hDf 0 le_rfl zero_lt_one hZ x₀ x₁ y₀ y₁
  have hdelta : allPairsDelta 0 = 0 := by simp [allPairsDelta]
  simp only [gramCorr, hD, hgram, hflat, div_one, hdelta, mul_zero, add_zero] at h
  exact h

/-- **Corollary: a mirror-symmetric exact law with an invertible non-negative boundary reading obeys Bell's
bound.** If the crossing is a symmetric 0/1 matrix `B`, the reading `C ≥ 0` is invertible, the coarse-grained
coupling `C B Cᵀ` is positive semidefinite and the setting frequencies are flat, then CHSH `≤ 2`. -/
theorem exact_law_invertible_reading_chsh_le_two (C B : Matrix σ σ ℝ) (hC0 : ∀ i j, 0 ≤ C i j)
    (hC : IsUnit C.det) (h01 : ∀ i j, B i j = 0 ∨ B i j = 1) (hsym : ∀ i j, B i j = B j i)
    (hK : (C * B * Cᵀ).PosSemidef) (F G : X → σ → ℝ) (hF : ∀ x s, 0 ≤ F x s)
    (hG : ∀ x s, |G x s| ≤ F x s)
    (hflat : ∀ x y, crossForm (fun i j => (C * B * Cᵀ) i j) (F x) (F y) = 1) (x₀ x₁ y₀ y₁ : X) :
    let K := fun i j => (C * B * Cᵀ) i j
    crossForm K (G x₀) (G y₀) + crossForm K (G x₀) (G y₁) + crossForm K (G x₁) (G y₀)
      - crossForm K (G x₁) (G y₁) ≤ 2 :=
  cp_chsh_le_two _ (psd_conj_zeroOne_isCP C B hC0 hC h01 hsym hK) F G hF hG hflat x₀ x₁ y₀ y₁

end ExactLawInertia

end CorrelationBudget
