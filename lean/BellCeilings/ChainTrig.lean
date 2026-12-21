/-
Copyright (c) 2026. Released under the MIT license.

# Tangent-line estimates for the cosine

`cos_le_tangent` and `cos_le_tangent_sub_sq` bound the cosine on `[0, π]` and `[0, π/2]` by its tangent at `θ ≤ π/4`,
the second with a quadratic gap. They are used in `BellCeilings.ChainCosine`.
-/
import Mathlib

namespace BellCeilings.ChainCosine

open Real

/-- `sin a - a cos a ≥ a² sin a / 3` on `[0, π/2]`. -/
lemma sin_sub_mul_cos_ge {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ π / 2) :
    a ^ 2 * sin a / 3 ≤ sin a - a * cos a := by
  have aux : ∀ x ∈ Set.Icc (0 : ℝ) (π / 2), x * cos x ≤ sin x := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with h | h
    · rw [h, cos_pi_div_two, sin_pi_div_two]; norm_num
    · have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], h⟩
      have := le_tan hx.1 h
      rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at this
      exact this
  let D : ℝ → ℝ := fun x => sin x - x * cos x - x ^ 2 * sin x / 3
  have hD : ∀ x, HasDerivAt D (x * (sin x - x * cos x) / 3) x := by
    intro x
    have h := ((hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x))).sub
      ((((hasDerivAt_id x).pow 2).mul (hasDerivAt_sin x)).div_const 3)
    refine (h.congr_deriv ?_)
    simp only [id, Pi.pow_apply]
    push_cast
    ring
  have hmono : MonotoneOn D (Set.Icc 0 (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hD x).continuousAt.continuousWithinAt)
      (fun x _ => (hD x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hD x).deriv]
    have := aux x ⟨hx.1.le, hx.2.le⟩
    have : 0 ≤ x * (sin x - x * cos x) := mul_nonneg hx.1.le (by linarith)
    positivity
  have := hmono ⟨le_refl 0, by positivity⟩ ⟨h0, h1⟩ h0
  simp only [D, sin_zero, cos_zero] at this
  linarith

lemma sqrt_two_div_two_le_cos {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 4) : √2 / 2 ≤ cos θ := by
  rw [← cos_pi_div_four]
  exact cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [pi_pos]) h1

/-- The tangent line to the cosine at `θ ≤ π/4`, with a quadratic gap on `[0, π/2]`. -/
lemma cos_le_tangent_sub_sq {θ y : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π / 4) (hy0 : 0 ≤ y) (hy1 : y ≤ π / 2) :
    cos y ≤ cos θ - sin θ * (y - θ) - (y - θ) ^ 2 / 7 := by
  obtain ⟨a, rfl⟩ : ∃ a, y = θ + a := ⟨y - θ, by ring⟩
  have hc := sqrt_two_div_two_le_cos h0.le h1
  have hr : (1.4142 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith [pi_pos])
  have hpi : π < 3.1416 := pi_lt_d4
  have hpi0 := pi_gt_three
  rw [cos_add, add_sub_cancel_left]
  rcases le_total a 0 with ha | ha
  · have h2 : cos a ≤ 1 - 2 / π ^ 2 * a ^ 2 :=
      cos_le_one_sub_mul_cos_sq (by rw [abs_of_nonpos ha]; linarith)
    have h3 : a ≤ sin a := by
      have := sin_le (neg_nonneg.mpr ha); rw [sin_neg] at this; linarith
    have hk : (1 : ℝ) / 7 ≤ cos θ * (2 / π ^ 2) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have h4 : cos θ * cos a ≤ cos θ - cos θ * (2 / π ^ 2) * a ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ cos θ)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg a), mul_le_mul_of_nonneg_left h3 hs]
  · rcases eq_or_lt_of_le ha with rfl | hapos
    · simp
    have ha2 : a < π / 2 := by linarith
    have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi hapos (by linarith)
    have hcot : sin θ * sin a ≤ cos θ * cos a := by
      have : 0 ≤ cos (θ + a) := cos_nonneg_of_mem_Icc ⟨by linarith, hy1⟩
      rw [cos_add] at this; linarith
    have hmain := sin_sub_mul_cos_ge ha ha2.le
    have h5 : a - sin a ≥ 0 := by linarith [sin_le ha]
    -- multiply the goal by `sin a`
    have key : sin a * (a ^ 2 / 7) ≤
        sin a * (cos θ * (1 - cos a) + sin θ * (sin a - a)) := by
      have e1 : sin a * (cos θ * (1 - cos a) + sin θ * (sin a - a)) ≥
          cos θ * (sin a - a * cos a) := by
        nlinarith [mul_le_mul_of_nonneg_right hcot h5, sin_sq_add_cos_sq a]
      have e2 : cos θ * (a ^ 2 * sin a / 3) ≤ cos θ * (sin a - a * cos a) :=
        mul_le_mul_of_nonneg_left hmain (by linarith)
      have e3 : sin a * (a ^ 2 / 7) ≤ cos θ * (a ^ 2 * sin a / 3) := by
        have : 0 ≤ a ^ 2 * sin a := by positivity
        nlinarith
      linarith
    have := le_of_mul_le_mul_left key hsa
    linarith

/-- The tangent line to the cosine at `θ ≤ π/4` lies above it on all of `[0, π]`. -/
lemma cos_le_tangent {θ y : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π / 4) (hy0 : 0 ≤ y) (hy1 : y ≤ π) :
    cos y ≤ cos θ - sin θ * (y - θ) := by
  rcases le_total y (π / 2) with h | h
  · have := cos_le_tangent_sub_sq h0 h1 hy0 h
    nlinarith [sq_nonneg (y - θ)]
  · have hpi : π < 3.1416 := pi_lt_d4
    have hpi1 : 3.1415 < π := pi_gt_d4
    have hchord : cos y ≤ 1 - 2 / π * y := by
      have := one_sub_mul_le_cos (x := π - y) (by linarith) (by linarith)
      rw [cos_pi_sub] at this
      have e : 2 / π * (π - y) = 2 - 2 / π * y := by field_simp
      rw [e] at this; linarith
    refine hchord.trans ?_
    have hc := sqrt_two_div_two_le_cos h0.le h1
    have hr2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    have hr : (1.4142 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hr' : √2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith)
    -- endpoint `π/2`
    have e1 : 0 ≤ cos θ - sin θ * (π / 2 - θ) := by
      have := cos_le_tangent_sub_sq h0 h1 (by positivity : (0 : ℝ) ≤ π / 2) le_rfl
      rw [cos_pi_div_two] at this
      nlinarith [sq_nonneg (π / 2 - θ)]
    -- endpoint `π`
    have e2 : -1 ≤ cos θ - sin θ * (π - θ) := by
      have hz : sin θ ≤ √2 / 2 * (1 - 2 / π * (π / 4 - θ)) := by
        have h3 := mul_le_sin (x := π / 4 - θ) (by linarith) (by linarith)
        have h4 : sin θ = √2 / 2 * (cos (π / 4 - θ) - sin (π / 4 - θ)) := by
          have : θ = π / 4 - (π / 4 - θ) := by ring
          conv_lhs => rw [this, sin_sub, cos_pi_div_four, sin_pi_div_four]
          ring
        rw [h4]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [cos_le_one (π / 4 - θ)]
      have hq : 2 / π ≥ 0.6 := by
        rw [ge_iff_le, le_div_iff₀ pi_pos]; linarith
      set z := π / 4 - θ with hzdef
      have hz0 : 0 ≤ z := by linarith
      have hπθ : π - θ = 3 * π / 4 + z := by rw [hzdef]; ring
      rw [hπθ]
      have h6 : sin θ ≤ √2 / 2 * (1 - 0.6 * z) :=
        hz.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
      have h7 : sin θ * (3 * π / 4 + z) ≤ √2 / 2 * (1 - 0.6 * z) * (3 * π / 4 + z) :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
      have h8 : (1 - 0.6 * z) * (3 * π / 4 + z) ≤ 2.3562 := by nlinarith
      nlinarith
    -- both sides are affine in `y`
    have hw : y = (2 - 2 / π * y) * (π / 2) + (2 / π * y - 1) * π := by field_simp; ring
    have hw1 : 0 ≤ 2 / π * y - 1 := by
      have : 2 / π * (π / 2) ≤ 2 / π * y := mul_le_mul_of_nonneg_left h (by positivity)
      have e : 2 / π * (π / 2) = 1 := by field_simp
      linarith
    have hw2 : 0 ≤ 2 - 2 / π * y := by
      have : 2 / π * y ≤ 2 / π * π := mul_le_mul_of_nonneg_left hy1 (by positivity)
      have e : 2 / π * π = 2 := by field_simp
      linarith
    set q := 2 / π * y
    have := mul_nonneg hw2 e1
    have := mul_nonneg hw1 (by linarith : 0 ≤ cos θ - sin θ * (π - θ) + 1)
    have hy : sin θ * y = sin θ * ((2 - q) * (π / 2) + (q - 1) * π) := by rw [← hw]
    nlinarith

end BellCeilings.ChainCosine
