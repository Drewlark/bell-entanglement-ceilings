import Mathlib

/-!
# Locally-Mediated Device–Particle–Source Chain (`cos^{2m}` / Haar `U(2)`)

This module formalises the nearest-neighbour all-at-once chain:
`device A — particle A — random-matrix source — particle B — device B`,
with strictly positive weights:
- source weight `1 - cos(α - β)` (Haar `U(2)` eigen-angle density from `DysonWeylSource.lean`),
- device–particle axis-alignment weight `cos^{2m}(α - x)` at lab A and `cos^{2m}(β - y)` at lab B,
- local outcomes `a = sgn(cos(α - x))` and `b = -sgn(cos(β - y))` (relabelled).

Main machine-checked theorems:
1. **Nonnegativity & flat setting frequencies (`chain_flat_Z`):**
   `Z_m(x, y) = ∫₀^{2π} ∫₀^{2π} W_m(α, β; x, y) dβ dα = (cosPowNorm m)²`, independent of `(x, y)`.
2. **Exact no-signalling (`chain_no_signalling_A`, `chain_no_signalling_B`):**
   `𝔼[a | x, y] = 𝔼[b | x, y] = 0` identically for every `m` and all `(x, y)`.
3. **Exact pure-cosine correlator & CHSH (`chain_correlator_eq`, `chain_chsh_eq`):**
   `E_m(x, y) = c_m² cos(x - y)` and `S_m = 2√2 · c_m²`, where `c_m = 𝔼_{cos^{2m}}[|cos θ|]`
   satisfies the exact Wallis recurrence `c_0 = 2/π`, `c_{m+1}/c_m = 4(m+1)² / ((2m+1)(2m+3))`.
4. **Sharp threshold at `m = 1` (`chain_chsh_zero_lt_two`, `chain_chsh_one_gt_two`):**
   `S_0 = 8√2 / π² < 2`, whereas even the mildest smooth form (`m = 1`, `cos²(α - x)`) gives
   `S_1 = 128√2 / (9π²) > 2` (approx. `2.0379`).
5. **Single-principle Haar `U(2)` shift equivalence & necessity of angle doubling
   (`sin_pow_shift_equiv`, `undoubled_chain_nonflat_Z`):**
   Replacing `cos^{2m}(α - x)` by repulsive angle-doubled Haar `U(2)` weights `sin^{2m}(α - x)`
   merely shifts both setting axes by `π/2` (preserving `x - y`, flat `Z`, no-signalling, and
   `S_m = 2√2 · c_m²`), whereas the *undoubled* Haar `U(2)` lab weight `1 - cos(α - x)` breaks
   flatness: `Z(x, y) = 4π² (1 - ¼ cos(x - y))`.
6. **3D spherical chain (`sphere_chain_vis`, `sphere_chsh_one_lt_two`, `sphere_chsh_two_lt_two`,
   `sphere_chsh_three_gt_two`):**
   With Krishnapur's spherical source `1 - a · b` and weight `(a · x)^{2m}` on `S²`,
   `c_m^{(3D)} = (2m + 1)/(2m + 2)`, so `S_1^{(3D)} = 9√2/8 < 2`, `S_2^{(3D)} = 25√2/18 < 2`,
   and Bell violation first appears at `m = 3` (`S_3^{(3D)} = 49√2/32 > 2`).
-/

namespace LocalChainModel

open Real MeasureTheory

/-! ### Helper integral lemmas on `[0, 2π]` -/

/-- Exact sign of `cos θ` (taking `0` on the two measure-zero roots `cos θ = 0`), so that
`sgnCos (θ + π) = -sgnCos θ`, `sgnCos (-θ) = sgnCos θ`, and `sgnCos θ * cos θ = |cos θ|`
hold pointwise everywhere. -/
noncomputable def sgnCos (θ : ℝ) : ℝ :=
  if 0 < Real.cos θ then 1 else if Real.cos θ < 0 then -1 else 0

lemma sgnCos_add_pi (θ : ℝ) : sgnCos (θ + Real.pi) = -sgnCos θ := by
  unfold sgnCos
  rw [Real.cos_add_pi]
  split_ifs <;> linarith

lemma sgnCos_add_two_pi (θ : ℝ) : sgnCos (θ + 2 * Real.pi) = sgnCos θ := by
  unfold sgnCos
  rw [Real.cos_add_two_pi]

lemma sgnCos_neg (θ : ℝ) : sgnCos (-θ) = sgnCos θ := by
  unfold sgnCos
  rw [Real.cos_neg]

lemma sgnCos_mul_cos (θ : ℝ) : sgnCos θ * Real.cos θ = |Real.cos θ| := by
  unfold sgnCos
  split_ifs with h1 h2
  · rw [one_mul, abs_of_pos h1]
  · rw [neg_one_mul, abs_of_neg h2]
  · have h0 : Real.cos θ = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    simp [h0]

lemma abs_sgnCos_le_one (θ : ℝ) : |sgnCos θ| ≤ 1 := by
  unfold sgnCos
  split_ifs <;> norm_num

lemma measurable_sgnCos : Measurable sgnCos := by
  unfold sgnCos
  have h1 : MeasurableSet {θ : ℝ | 0 < Real.cos θ} :=
    measurableSet_lt measurable_const Real.continuous_cos.measurable
  have h2 : MeasurableSet {θ : ℝ | Real.cos θ < 0} :=
    measurableSet_lt Real.continuous_cos.measurable measurable_const
  exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const measurable_const)

lemma intervalIntegrable_sgnCos_mul_continuous {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun θ => sgnCos θ * g θ) volume a b := by
  have hm : AEStronglyMeasurable (fun θ => sgnCos θ * g θ) (volume.restrict (Set.uIoc a b)) :=
    (measurable_sgnCos.mul hg.measurable).aestronglyMeasurable
  have hdom : IntervalIntegrable (fun θ => |g θ|) volume a b :=
    (continuous_abs.comp hg).intervalIntegrable a b
  rw [intervalIntegrable_iff] at hdom ⊢
  refine hdom.mono' hm (Filter.Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |sgnCos θ| * |g θ| ≤ 1 * |g θ| :=
      mul_le_mul_of_nonneg_right (abs_sgnCos_le_one θ) (abs_nonneg _)
    _ = |g θ| := one_mul _

lemma periodic_integral_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ - c) = ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
  rw [intervalIntegral.integral_comp_sub_right]
  have h : (2 * Real.pi) - c = (-c) + (2 * Real.pi) := by ring
  rw [zero_sub, h, hf.intervalIntegral_add_eq (-c) 0, zero_add]

/-- Any `π`-antiperiodic integrable function (`g(θ + π) = -g(θ)`) has zero integral over `[0, 2π]`. -/
lemma integral_antiperiodic_pi_eq_zero {g : ℝ → ℝ}
    (hg : ∀ θ, g (θ + Real.pi) = -g θ)
    (hi1 : IntervalIntegrable g volume 0 Real.pi)
    (hi2 : IntervalIntegrable g volume Real.pi (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 0 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hshift : ∫ θ in Real.pi..(2 * Real.pi), g θ = -(∫ θ in (0 : ℝ)..Real.pi, g θ) := by
    have h1 : (∫ θ in (0 : ℝ)..Real.pi, g (θ + Real.pi)) = ∫ θ in Real.pi..(2 * Real.pi), g θ := by
      rw [intervalIntegral.integral_comp_add_right]
      have ha : (0 : ℝ) + Real.pi = Real.pi := zero_add _
      have hb : Real.pi + Real.pi = 2 * Real.pi := by ring
      rw [ha, hb]
    rw [← h1]
    simp_rw [hg]
    exact intervalIntegral.integral_neg
  linarith

/-- Any `2π`-periodic odd function (`g(-θ) = -g(θ)`) has zero integral over `[0, 2π]`. -/
lemma integral_periodic_odd_eq_zero {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi))
    (hodd : ∀ θ, g (-θ) = -g θ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 0 := by
  have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) = ∫ θ in (-Real.pi)..Real.pi, g θ := by
    have h := hper.intervalIntegral_add_eq 0 (-Real.pi)
    have ha : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
    have hb : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [ha, hb] at h
    exact h
  rw [h1]
  have hneg : (∫ θ in (-Real.pi)..Real.pi, g (-θ)) = ∫ θ in (-Real.pi)..Real.pi, g θ := by
    rw [intervalIntegral.integral_comp_neg]
    simp
  simp_rw [hodd] at hneg
  rw [intervalIntegral.integral_neg] at hneg
  linarith

/-! ### 1. Exact Wallis integrals and `c_m = 𝔼_{cos^{2m}}[|cos θ|]` -/

/-- Normalization integral `∫₀^{2π} cos^{2m}(θ) dθ`. -/
noncomputable def cosPowNorm (m : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (2 * m)

/-- First-moment integral `∫₀^{2π} |cos θ| · cos^{2m}(θ) dθ`. -/
noncomputable def absCosPowInt (m : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| * (Real.cos θ) ^ (2 * m)

/-- Quarter-circle odd-power integral `∫₀^{π/2} cos^{2m+1}(θ) dθ`. -/
noncomputable def quarterCosOddInt (m : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ (2 * m + 1)

/-- Average of `|cos θ|` under the weight `cos^{2m}(θ)`: `c_m = absCosPowInt m / cosPowNorm m`. -/
noncomputable def avgAbsCos (m : ℕ) : ℝ :=
  absCosPowInt m / cosPowNorm m

lemma cosPowNorm_zero : cosPowNorm 0 = 2 * Real.pi := by
  unfold cosPowNorm
  simp

lemma cosPowNorm_succ (m : ℕ) :
    cosPowNorm (m + 1) = ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * cosPowNorm m := by
  unfold cosPowNorm
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x => Real.sin x * (Real.cos x) ^ (2 * m + 1))
        ((2 * (m : ℝ) + 2) * (Real.cos θ) ^ (2 * (m + 1))
          - (2 * (m : ℝ) + 1) * (Real.cos θ) ^ (2 * m)) θ := by
    intro θ _
    have hpow : HasDerivAt (fun x => (Real.cos x) ^ (2 * m + 1))
        (((2 * m + 1 : ℕ) : ℝ) * (Real.cos θ) ^ (2 * m) * (-Real.sin θ)) θ := by
      convert (Real.hasDerivAt_cos θ).pow (2 * m + 1) using 1
      simp only [Nat.add_sub_cancel]
    have hmul := (Real.hasDerivAt_sin θ).mul hpow
    convert hmul using 1
    have hsc := Real.sin_sq_add_cos_sq θ
    have h1 : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by linarith
    push_cast
    calc
      (2 * (m : ℝ) + 2) * (Real.cos θ) ^ (2 * (m + 1))
          - (2 * (m : ℝ) + 1) * (Real.cos θ) ^ (2 * m)
        = (Real.cos θ) ^ (2 * m) * ((Real.cos θ) ^ 2
            - (2 * (m : ℝ) + 1) * (1 - (Real.cos θ) ^ 2)) := by
              rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]; ring
      _ = (Real.cos θ) ^ (2 * m) * ((Real.cos θ) ^ 2
            - (2 * (m : ℝ) + 1) * (Real.sin θ) ^ 2) := by rw [← h1]
      _ = Real.cos θ * (Real.cos θ) ^ (2 * m + 1)
            + Real.sin θ * ((2 * (m : ℝ) + 1) * (Real.cos θ) ^ (2 * m) * -Real.sin θ) := by
              rw [pow_succ]; ring
  have hint : IntervalIntegrable
      (fun θ => (2 * (m : ℝ) + 2) * (Real.cos θ) ^ (2 * (m + 1))
        - (2 * (m : ℝ) + 1) * (Real.cos θ) ^ (2 * m)) volume 0 (2 * Real.pi) :=
    (((Real.continuous_cos.pow _).const_mul _).sub
      ((Real.continuous_cos.pow _).const_mul _)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Real.sin_two_pi, Real.sin_zero, zero_mul, sub_self] at hftc
  have hi1 : IntervalIntegrable (fun θ => (2 * (m : ℝ) + 2) * (Real.cos θ) ^ (2 * (m + 1)))
      volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.pow _).const_mul _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => (2 * (m : ℝ) + 1) * (Real.cos θ) ^ (2 * m))
      volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.pow _).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have hden : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hden]
  linarith

lemma cosPowNorm_pos (m : ℕ) : 0 < cosPowNorm m := by
  induction m with
  | zero =>
    rw [cosPowNorm_zero]
    positivity
  | succ m ih =>
    rw [cosPowNorm_succ]
    positivity

lemma quarterCosOddInt_zero : quarterCosOddInt 0 = 1 := by
  unfold quarterCosOddInt
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt Real.sin ((Real.cos θ) ^ (2 * 0 + 1)) θ := by
    intro θ _
    simpa using Real.hasDerivAt_sin θ
  have hint : IntervalIntegrable (fun θ => (Real.cos θ) ^ (2 * 0 + 1)) volume 0 (Real.pi / 2) :=
    (Real.continuous_cos.pow _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.sin_pi_div_two, Real.sin_zero, sub_zero]

lemma quarterCosOddInt_succ (m : ℕ) :
    quarterCosOddInt (m + 1) = ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 3)) * quarterCosOddInt m := by
  unfold quarterCosOddInt
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x => Real.sin x * (Real.cos x) ^ (2 * m + 2))
        ((2 * (m : ℝ) + 3) * (Real.cos θ) ^ (2 * (m + 1) + 1)
          - (2 * (m : ℝ) + 2) * (Real.cos θ) ^ (2 * m + 1)) θ := by
    intro θ _
    have hpow : HasDerivAt (fun x => (Real.cos x) ^ (2 * m + 2))
        (((2 * m + 2 : ℕ) : ℝ) * (Real.cos θ) ^ (2 * m + 1) * (-Real.sin θ)) θ := by
      convert (Real.hasDerivAt_cos θ).pow (2 * m + 2) using 1
      simp only [show 2 * m + 2 - 1 = 2 * m + 1 by omega]
    have hmul := (Real.hasDerivAt_sin θ).mul hpow
    convert hmul using 1
    have hsc := Real.sin_sq_add_cos_sq θ
    have h1 : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by linarith
    push_cast
    calc
      (2 * (m : ℝ) + 3) * (Real.cos θ) ^ (2 * (m + 1) + 1)
          - (2 * (m : ℝ) + 2) * (Real.cos θ) ^ (2 * m + 1)
        = (Real.cos θ) ^ (2 * m + 1) * ((Real.cos θ) ^ 2
            - (2 * (m : ℝ) + 2) * (1 - (Real.cos θ) ^ 2)) := by
              rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add]; ring
      _ = (Real.cos θ) ^ (2 * m + 1) * ((Real.cos θ) ^ 2
            - (2 * (m : ℝ) + 2) * (Real.sin θ) ^ 2) := by rw [← h1]
      _ = Real.cos θ * (Real.cos θ) ^ (2 * m + 2)
            + Real.sin θ * ((2 * (m : ℝ) + 2) * (Real.cos θ) ^ (2 * m + 1) * -Real.sin θ) := by
              rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, pow_succ]; ring
  have hint : IntervalIntegrable
      (fun θ => (2 * (m : ℝ) + 3) * (Real.cos θ) ^ (2 * (m + 1) + 1)
        - (2 * (m : ℝ) + 2) * (Real.cos θ) ^ (2 * m + 1)) volume 0 (Real.pi / 2) :=
    (((Real.continuous_cos.pow _).const_mul _).sub
      ((Real.continuous_cos.pow _).const_mul _)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Real.cos_pi_div_two, zero_pow (by omega : 2 * m + 2 ≠ 0), mul_zero,
    Real.sin_zero, zero_mul, sub_self] at hftc
  have hi1 : IntervalIntegrable (fun θ => (2 * (m : ℝ) + 3) * (Real.cos θ) ^ (2 * (m + 1) + 1))
      volume 0 (Real.pi / 2) :=
    ((Real.continuous_cos.pow _).const_mul _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => (2 * (m : ℝ) + 2) * (Real.cos θ) ^ (2 * m + 1))
      volume 0 (Real.pi / 2) :=
    ((Real.continuous_cos.pow _).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have hden : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  field_simp [hden]
  linarith

lemma absCosPowInt_eq_four_quarter (m : ℕ) :
    absCosPowInt m = 4 * quarterCosOddInt m := by
  unfold absCosPowInt quarterCosOddInt
  set f : ℝ → ℝ := fun θ => |Real.cos θ| * (Real.cos θ) ^ (2 * m)
  have hf_cont : Continuous f :=
    (continuous_abs.comp Real.continuous_cos).mul (Real.continuous_cos.pow _)
  have hf_pi : ∀ θ, f (θ + Real.pi) = f θ := by
    intro θ
    simp only [f, Real.cos_add_pi, abs_neg, pow_mul, neg_sq]
  have hf_refl : ∀ θ, f (Real.pi - θ) = f θ := by
    intro θ
    simp only [f, Real.cos_pi_sub, abs_neg, pow_mul, neg_sq]
  have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) = 2 * ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable 0 Real.pi)
          (hf_cont.intervalIntegrable Real.pi (2 * Real.pi))]
    have hsh : (∫ θ in Real.pi..(2 * Real.pi), f θ) = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
      have h := intervalIntegral.integral_comp_add_right f Real.pi (a := (0 : ℝ)) (b := Real.pi)
      have ha : (0 : ℝ) + Real.pi = Real.pi := zero_add _
      have hb : Real.pi + Real.pi = 2 * Real.pi := by ring
      rw [ha, hb] at h
      rw [← h]
      simp_rw [hf_pi]
    linarith
  have h2 : (∫ θ in (0 : ℝ)..Real.pi, f θ) = 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable 0 (Real.pi / 2))
          (hf_cont.intervalIntegrable (Real.pi / 2) Real.pi)]
    have hsh : (∫ θ in (Real.pi / 2)..Real.pi, f θ) = ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
      have h := intervalIntegral.integral_comp_sub_left f Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
      have ha : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      have hb : Real.pi - (0 : ℝ) = Real.pi := sub_zero _
      rw [ha, hb] at h
      rw [← h]
      simp_rw [hf_refl]
    linarith
  have h3 : (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ)
      = ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ (2 * m + 1) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    simp only [f, abs_of_nonneg hcos, pow_succ]
    ring
  rw [h1, h2, h3]
  ring

/-- Base case `c_0 = 2 / π`. -/
theorem avgAbsCos_zero : avgAbsCos 0 = 2 / Real.pi := by
  unfold avgAbsCos
  rw [absCosPowInt_eq_four_quarter, quarterCosOddInt_zero, cosPowNorm_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Exact Wallis recurrence `c_{m+1} = (4(m+1)² / ((2m+1)(2m+3))) · c_m`. -/
theorem avgAbsCos_succ (m : ℕ) :
    avgAbsCos (m + 1)
      = ((2 * (m : ℝ) + 2) ^ 2 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) * avgAbsCos m := by
  unfold avgAbsCos
  rw [absCosPowInt_eq_four_quarter (m + 1), quarterCosOddInt_succ,
      ← mul_assoc, mul_comm 4, mul_assoc, ← absCosPowInt_eq_four_quarter m, cosPowNorm_succ]
  have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  have h3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  have h4 : cosPowNorm m ≠ 0 := ne_of_gt (cosPowNorm_pos m)
  field_simp [h1, h2, h3, h4]

/-- Exact value for the mildest smooth form (`m = 1`, `cos²`): `c_1 = 8 / (3π)`. -/
theorem avgAbsCos_one : avgAbsCos 1 = 8 / (3 * Real.pi) := by
  have h := avgAbsCos_succ 0
  rw [avgAbsCos_zero] at h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [h]
  norm_num
  field_simp [hpi]
  ring

/-! ### 2. The device–particle–source chain: flat `Z`, no-signalling, and `S_m = 2√2 c_m²` -/

/-- The unnormalized joint weight of the chain `x — α — β — y`:
`W_m(x, y, α, β) = cos^{2m}(α - x) · (1 - cos(α - β)) · cos^{2m}(β - y)`. -/
noncomputable def chainWeight (m : ℕ) (x y α β : ℝ) : ℝ :=
  (Real.cos (α - x)) ^ (2 * m) * (1 - Real.cos (α - β)) * (Real.cos (β - y)) ^ (2 * m)

/-- Every weight in the chain is nonnegative. -/
theorem chainWeight_nonneg (m : ℕ) (x y α β : ℝ) :
    0 ≤ chainWeight m x y α β := by
  unfold chainWeight
  have h1 : 0 ≤ (Real.cos (α - x)) ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  have h2 : 0 ≤ 1 - Real.cos (α - β) := by linarith [Real.cos_le_one (α - β)]
  have h3 : 0 ≤ (Real.cos (β - y)) ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  positivity

private lemma cos_pow_two_mul_periodic (m : ℕ) :
    Function.Periodic (fun θ => (Real.cos θ) ^ (2 * m)) (2 * Real.pi) := fun θ => by
  simp [Real.cos_add_two_pi]

private lemma integral_cos_pow_mul_cos_eq_zero (m : ℕ) (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (θ - c)) ^ (2 * m) * Real.cos θ = 0 := by
  refine integral_antiperiodic_pi_eq_zero ?_ ?_ ?_
  · intro θ
    have h1 : θ + Real.pi - c = (θ - c) + Real.pi := by ring
    rw [h1, Real.cos_add_pi, Real.cos_add_pi, pow_mul, neg_sq]
    ring
  · exact (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul
      Real.continuous_cos).intervalIntegrable _ _
  · exact (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul
      Real.continuous_cos).intervalIntegrable _ _

private lemma integral_cos_pow_mul_sin_eq_zero (m : ℕ) (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (θ - c)) ^ (2 * m) * Real.sin θ = 0 := by
  refine integral_antiperiodic_pi_eq_zero ?_ ?_ ?_
  · intro θ
    have h1 : θ + Real.pi - c = (θ - c) + Real.pi := by ring
    rw [h1, Real.cos_add_pi, Real.sin_add_pi, pow_mul, neg_sq]
    ring
  · exact (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul
      Real.continuous_sin).intervalIntegrable _ _
  · exact (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul
      Real.continuous_sin).intervalIntegrable _ _

private lemma integral_sgnCos_mul_cos_pow_eq_zero (m : ℕ) (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), sgnCos (θ - c) * (Real.cos (θ - c)) ^ (2 * m) = 0 := by
  have hper : Function.Periodic (fun θ => sgnCos θ * (Real.cos θ) ^ (2 * m)) (2 * Real.pi) :=
    fun θ => by simp [sgnCos_add_two_pi, Real.cos_add_two_pi]
  rw [periodic_integral_shift hper c]
  refine integral_antiperiodic_pi_eq_zero ?_ ?_ ?_
  · intro θ
    rw [sgnCos_add_pi, Real.cos_add_pi, pow_mul, neg_sq]
    ring
  · exact intervalIntegrable_sgnCos_mul_continuous (Real.continuous_cos.pow _) _ _
  · exact intervalIntegrable_sgnCos_mul_continuous (Real.continuous_cos.pow _) _ _

private lemma integral_sgnCos_mul_cos_pow_mul_cos (m : ℕ) (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), sgnCos (θ - c) * (Real.cos (θ - c)) ^ (2 * m) * Real.cos θ
      = absCosPowInt m * Real.cos c := by
  have hper : Function.Periodic
      (fun u => sgnCos u * (Real.cos u) ^ (2 * m) * Real.cos (u + c)) (2 * Real.pi) := fun u => by
    dsimp only
    have h : u + 2 * Real.pi + c = (u + c) + 2 * Real.pi := by ring
    rw [sgnCos_add_two_pi, Real.cos_add_two_pi, h, Real.cos_add_two_pi]
  have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        sgnCos (θ - c) * (Real.cos (θ - c)) ^ (2 * m) * Real.cos θ)
      = ∫ u in (0 : ℝ)..(2 * Real.pi),
        sgnCos u * (Real.cos u) ^ (2 * m) * Real.cos (u + c) := by
    have h := periodic_integral_shift hper c
    simpa [sub_add_cancel] using h
  rw [hshift]
  have hexp : ∀ u : ℝ,
      sgnCos u * (Real.cos u) ^ (2 * m) * Real.cos (u + c)
        = Real.cos c * (|Real.cos u| * (Real.cos u) ^ (2 * m))
          - Real.sin c * (sgnCos u * ((Real.cos u) ^ (2 * m) * Real.sin u)) := by
    intro u
    rw [Real.cos_add, ← sgnCos_mul_cos u]
    ring
  simp_rw [hexp]
  have hi1 : IntervalIntegrable
      (fun u => Real.cos c * (|Real.cos u| * (Real.cos u) ^ (2 * m))) volume 0 (2 * Real.pi) :=
    (((continuous_abs.comp Real.continuous_cos).mul
      (Real.continuous_cos.pow _)).const_mul _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun u => Real.sin c * (sgnCos u * ((Real.cos u) ^ (2 * m) * Real.sin u)))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_sgnCos_mul_continuous
      ((Real.continuous_cos.pow _).mul Real.continuous_sin) _ _).const_mul _
  rw [intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hodd : (∫ u in (0 : ℝ)..(2 * Real.pi),
      sgnCos u * ((Real.cos u) ^ (2 * m) * Real.sin u)) = 0 := by
    refine integral_periodic_odd_eq_zero ?_ ?_
    · intro u; simp [sgnCos_add_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · intro u; rw [sgnCos_neg, Real.cos_neg, Real.sin_neg]; ring
  rw [hodd, mul_zero, sub_zero]
  unfold absCosPowInt
  ring

private lemma integral_sgnCos_mul_cos_pow_mul_sin (m : ℕ) (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), sgnCos (θ - c) * (Real.cos (θ - c)) ^ (2 * m) * Real.sin θ
      = absCosPowInt m * Real.sin c := by
  have hper : Function.Periodic
      (fun u => sgnCos u * (Real.cos u) ^ (2 * m) * Real.sin (u + c)) (2 * Real.pi) := fun u => by
    dsimp only
    have h : u + 2 * Real.pi + c = (u + c) + 2 * Real.pi := by ring
    rw [sgnCos_add_two_pi, Real.cos_add_two_pi, h, Real.sin_add_two_pi]
  have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        sgnCos (θ - c) * (Real.cos (θ - c)) ^ (2 * m) * Real.sin θ)
      = ∫ u in (0 : ℝ)..(2 * Real.pi),
        sgnCos u * (Real.cos u) ^ (2 * m) * Real.sin (u + c) := by
    have h := periodic_integral_shift hper c
    simpa [sub_add_cancel] using h
  rw [hshift]
  have hexp : ∀ u : ℝ,
      sgnCos u * (Real.cos u) ^ (2 * m) * Real.sin (u + c)
        = Real.sin c * (|Real.cos u| * (Real.cos u) ^ (2 * m))
          + Real.cos c * (sgnCos u * ((Real.cos u) ^ (2 * m) * Real.sin u)) := by
    intro u
    rw [Real.sin_add, ← sgnCos_mul_cos u]
    ring
  simp_rw [hexp]
  have hi1 : IntervalIntegrable
      (fun u => Real.sin c * (|Real.cos u| * (Real.cos u) ^ (2 * m))) volume 0 (2 * Real.pi) :=
    (((continuous_abs.comp Real.continuous_cos).mul
      (Real.continuous_cos.pow _)).const_mul _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun u => Real.cos c * (sgnCos u * ((Real.cos u) ^ (2 * m) * Real.sin u)))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_sgnCos_mul_continuous
      ((Real.continuous_cos.pow _).mul Real.continuous_sin) _ _).const_mul _
  rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hodd : (∫ u in (0 : ℝ)..(2 * Real.pi),
      sgnCos u * ((Real.cos u) ^ (2 * m) * Real.sin u)) = 0 := by
    refine integral_periodic_odd_eq_zero ?_ ?_
    · intro u; simp [sgnCos_add_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · intro u; rw [sgnCos_neg, Real.cos_neg, Real.sin_neg]; ring
  rw [hodd, mul_zero, add_zero]
  unfold absCosPowInt
  ring

/-- **Exact flat setting frequencies:**
The chain normaliser `Z_m(x, y) = ∫₀^{2π} ∫₀^{2π} W_m(x, y, α, β) dβ dα` equals `(cosPowNorm m)²`,
strictly independent of `(x, y)`. -/
theorem chain_flat_Z (m : ℕ) (x y : ℝ) :
    (∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi), chainWeight m x y α β)
      = (cosPowNorm m) ^ 2 := by
  have hinner : ∀ α : ℝ,
      (∫ β in (0 : ℝ)..(2 * Real.pi), chainWeight m x y α β)
        = (Real.cos (α - x)) ^ (2 * m) * cosPowNorm m := by
    intro α
    have hexp : ∀ β : ℝ, chainWeight m x y α β
        = (Real.cos (α - x)) ^ (2 * m) * (Real.cos (β - y)) ^ (2 * m)
          - ((Real.cos (α - x)) ^ (2 * m) * Real.cos α) * ((Real.cos (β - y)) ^ (2 * m) * Real.cos β)
          - ((Real.cos (α - x)) ^ (2 * m) * Real.sin α) * ((Real.cos (β - y)) ^ (2 * m) * Real.sin β) := by
      intro β
      unfold chainWeight
      rw [Real.cos_sub α β]
      ring
    simp_rw [hexp]
    have h1 : IntervalIntegrable
        (fun β => (Real.cos (α - x)) ^ (2 * m) * (Real.cos (β - y)) ^ (2 * m)) volume 0 (2 * Real.pi) :=
      (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).const_mul _).intervalIntegrable _ _
    have h2 : IntervalIntegrable
        (fun β => ((Real.cos (α - x)) ^ (2 * m) * Real.cos α) * ((Real.cos (β - y)) ^ (2 * m) * Real.cos β))
        volume 0 (2 * Real.pi) :=
      ((((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul
        Real.continuous_cos).const_mul _).intervalIntegrable _ _
    have h3 : IntervalIntegrable
        (fun β => ((Real.cos (α - x)) ^ (2 * m) * Real.sin α) * ((Real.cos (β - y)) ^ (2 * m) * Real.sin β))
        volume 0 (2 * Real.pi) :=
      ((((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul
        Real.continuous_sin).const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        integral_cos_pow_mul_cos_eq_zero, integral_cos_pow_mul_sin_eq_zero,
        periodic_integral_shift (cos_pow_two_mul_periodic m) y]
    unfold cosPowNorm
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, periodic_integral_shift (cos_pow_two_mul_periodic m) x]
  unfold cosPowNorm
  ring

/-- **Exact no-signalling (Alice's marginal):**
`∫₀^{2π} ∫₀^{2π} sgnCos(α - x) · W_m(x, y, α, β) dβ dα = 0` for every `(x, y)`. -/
theorem chain_no_signalling_A (m : ℕ) (x y : ℝ) :
    (∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi),
      sgnCos (α - x) * chainWeight m x y α β) = 0 := by
  have hinner : ∀ α : ℝ,
      (∫ β in (0 : ℝ)..(2 * Real.pi), sgnCos (α - x) * chainWeight m x y α β)
        = (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m)) * cosPowNorm m := by
    intro α
    rw [intervalIntegral.integral_const_mul]
    have hβ : (∫ β in (0 : ℝ)..(2 * Real.pi), chainWeight m x y α β)
        = (Real.cos (α - x)) ^ (2 * m) * cosPowNorm m := by
      have hexp : ∀ β : ℝ, chainWeight m x y α β
          = (Real.cos (α - x)) ^ (2 * m) * (Real.cos (β - y)) ^ (2 * m)
            - ((Real.cos (α - x)) ^ (2 * m) * Real.cos α) * ((Real.cos (β - y)) ^ (2 * m) * Real.cos β)
            - ((Real.cos (α - x)) ^ (2 * m) * Real.sin α) * ((Real.cos (β - y)) ^ (2 * m) * Real.sin β) := by
        intro β; unfold chainWeight; rw [Real.cos_sub α β]; ring
      simp_rw [hexp]
      have h1 : IntervalIntegrable
          (fun β => (Real.cos (α - x)) ^ (2 * m) * (Real.cos (β - y)) ^ (2 * m)) volume 0 (2 * Real.pi) :=
        (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).const_mul _).intervalIntegrable _ _
      have h2 : IntervalIntegrable
          (fun β => ((Real.cos (α - x)) ^ (2 * m) * Real.cos α) * ((Real.cos (β - y)) ^ (2 * m) * Real.cos β))
          volume 0 (2 * Real.pi) :=
        ((((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul
          Real.continuous_cos).const_mul _).intervalIntegrable _ _
      have h3 : IntervalIntegrable
          (fun β => ((Real.cos (α - x)) ^ (2 * m) * Real.sin α) * ((Real.cos (β - y)) ^ (2 * m) * Real.sin β))
          volume 0 (2 * Real.pi) :=
        ((((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul
          Real.continuous_sin).const_mul _).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          integral_cos_pow_mul_cos_eq_zero, integral_cos_pow_mul_sin_eq_zero,
          periodic_integral_shift (cos_pow_two_mul_periodic m) y]
      unfold cosPowNorm
      ring
    rw [hβ]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_sgnCos_mul_cos_pow_eq_zero, zero_mul]

/-- **Exact no-signalling (Bob's marginal):**
`∫₀^{2π} ∫₀^{2π} (-sgnCos(β - y)) · W_m(x, y, α, β) dβ dα = 0` for every `(x, y)`. -/
theorem chain_no_signalling_B (m : ℕ) (x y : ℝ) :
    (∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi),
      (-sgnCos (β - y)) * chainWeight m x y α β) = 0 := by
  have hinner : ∀ α : ℝ,
      (∫ β in (0 : ℝ)..(2 * Real.pi), (-sgnCos (β - y)) * chainWeight m x y α β)
        = (Real.cos (α - x)) ^ (2 * m) * Real.cos α * (absCosPowInt m * Real.cos y)
          + (Real.cos (α - x)) ^ (2 * m) * Real.sin α * (absCosPowInt m * Real.sin y) := by
    intro α
    have hexp : ∀ β : ℝ, (-sgnCos (β - y)) * chainWeight m x y α β
        = (-(Real.cos (α - x)) ^ (2 * m)) * (sgnCos (β - y) * (Real.cos (β - y)) ^ (2 * m))
          + ((Real.cos (α - x)) ^ (2 * m) * Real.cos α) * (sgnCos (β - y) * (Real.cos (β - y)) ^ (2 * m) * Real.cos β)
          + ((Real.cos (α - x)) ^ (2 * m) * Real.sin α) * (sgnCos (β - y) * (Real.cos (β - y)) ^ (2 * m) * Real.sin β) := by
      intro β; unfold chainWeight; rw [Real.cos_sub α β]; ring
    simp_rw [hexp]
    have hshift_int : ∀ g : ℝ → ℝ, Continuous g →
        IntervalIntegrable (fun β => sgnCos (β - y) * g β) volume 0 (2 * Real.pi) := by
      intro g hg
      have hsub : IntervalIntegrable (fun u => sgnCos u * g (u + y)) volume (0 - y) (2 * Real.pi - y) :=
        intervalIntegrable_sgnCos_mul_continuous (hg.comp (continuous_id.add continuous_const)) _ _
      have := hsub.comp_sub_right y
      simpa [sub_add_cancel] using this
    have h1 : IntervalIntegrable
        (fun β => (-(Real.cos (α - x)) ^ (2 * m)) * (sgnCos (β - y) * (Real.cos (β - y)) ^ (2 * m)))
        volume 0 (2 * Real.pi) :=
      (hshift_int _ ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _)).const_mul _
    have h2 : IntervalIntegrable
        (fun β => ((Real.cos (α - x)) ^ (2 * m) * Real.cos α) *
          (sgnCos (β - y) * (Real.cos (β - y)) ^ (2 * m) * Real.cos β)) volume 0 (2 * Real.pi) := by
      have h := hshift_int (fun β => (Real.cos (β - y)) ^ (2 * m) * Real.cos β)
        (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul Real.continuous_cos)
      simpa [mul_assoc] using h.const_mul ((Real.cos (α - x)) ^ (2 * m) * Real.cos α)
    have h3 : IntervalIntegrable
        (fun β => ((Real.cos (α - x)) ^ (2 * m) * Real.sin α) *
          (sgnCos (β - y) * (Real.cos (β - y)) ^ (2 * m) * Real.sin β)) volume 0 (2 * Real.pi) := by
      have h := hshift_int (fun β => (Real.cos (β - y)) ^ (2 * m) * Real.sin β)
        (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul Real.continuous_sin)
      simpa [mul_assoc] using h.const_mul ((Real.cos (α - x)) ^ (2 * m) * Real.sin α)
    rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        integral_sgnCos_mul_cos_pow_eq_zero,
        integral_sgnCos_mul_cos_pow_mul_cos,
        integral_sgnCos_mul_cos_pow_mul_sin]
    ring
  simp_rw [hinner]
  have ha1 : IntervalIntegrable
      (fun α => (Real.cos (α - x)) ^ (2 * m) * Real.cos α * (absCosPowInt m * Real.cos y))
      volume 0 (2 * Real.pi) :=
    ((((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul
      Real.continuous_cos).mul_const _).intervalIntegrable _ _
  have ha2 : IntervalIntegrable
      (fun α => (Real.cos (α - x)) ^ (2 * m) * Real.sin α * (absCosPowInt m * Real.sin y))
      volume 0 (2 * Real.pi) :=
    ((((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul
      Real.continuous_sin).mul_const _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ha1 ha2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      integral_cos_pow_mul_cos_eq_zero, integral_cos_pow_mul_sin_eq_zero]
  ring

/-- Normalized correlator `E_m(x, y)` of the chain. -/
noncomputable def chainCorrelator (m : ℕ) (x y : ℝ) : ℝ :=
  (∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi),
    sgnCos (α - x) * (-sgnCos (β - y)) * chainWeight m x y α β) / (cosPowNorm m) ^ 2

/-- **Exact pure-cosine correlator theorem:**
`E_m(x, y) = c_m² · cos(x - y)` for every `m : ℕ` and all angles `x, y : ℝ`. -/
theorem chain_correlator_eq (m : ℕ) (x y : ℝ) :
    chainCorrelator m x y = (avgAbsCos m) ^ 2 * Real.cos (x - y) := by
  unfold chainCorrelator avgAbsCos
  have hshift_int : ∀ (c : ℝ) (g : ℝ → ℝ), Continuous g →
      IntervalIntegrable (fun t => sgnCos (t - c) * g t) volume 0 (2 * Real.pi) := by
    intro c g hg
    have hsub : IntervalIntegrable (fun u => sgnCos u * g (u + c)) volume (0 - c) (2 * Real.pi - c) :=
      intervalIntegrable_sgnCos_mul_continuous (hg.comp (continuous_id.add continuous_const)) _ _
    have := hsub.comp_sub_right c
    simpa [sub_add_cancel] using this
  have hinner : ∀ α : ℝ,
      (∫ β in (0 : ℝ)..(2 * Real.pi),
        sgnCos (α - x) * (-sgnCos (β - y)) * chainWeight m x y α β)
        = (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * Real.cos α) * (absCosPowInt m * Real.cos y)
          + (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * Real.sin α) * (absCosPowInt m * Real.sin y) := by
    intro α
    have hexp : ∀ β : ℝ,
        sgnCos (α - x) * (-sgnCos (β - y)) * chainWeight m x y α β
          = (-(sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m))) *
              (sgnCos (β - y) * (Real.cos (β - y)) ^ (2 * m))
            + (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * Real.cos α) *
              (sgnCos (β - y) * (Real.cos (β - y)) ^ (2 * m) * Real.cos β)
            + (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * Real.sin α) *
              (sgnCos (β - y) * (Real.cos (β - y)) ^ (2 * m) * Real.sin β) := by
      intro β; unfold chainWeight; rw [Real.cos_sub α β]; ring
    simp_rw [hexp]
    have h1 : IntervalIntegrable
        (fun β => (-(sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m))) *
          (sgnCos (β - y) * (Real.cos (β - y)) ^ (2 * m))) volume 0 (2 * Real.pi) :=
      (hshift_int y _ ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _)).const_mul _
    have h2 : IntervalIntegrable
        (fun β => (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * Real.cos α) *
          (sgnCos (β - y) * (Real.cos (β - y)) ^ (2 * m) * Real.cos β)) volume 0 (2 * Real.pi) := by
      have h := hshift_int y (fun β => (Real.cos (β - y)) ^ (2 * m) * Real.cos β)
        (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul Real.continuous_cos)
      simpa [mul_assoc] using h.const_mul (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * Real.cos α)
    have h3 : IntervalIntegrable
        (fun β => (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * Real.sin α) *
          (sgnCos (β - y) * (Real.cos (β - y)) ^ (2 * m) * Real.sin β)) volume 0 (2 * Real.pi) := by
      have h := hshift_int y (fun β => (Real.cos (β - y)) ^ (2 * m) * Real.sin β)
        (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul Real.continuous_sin)
      simpa [mul_assoc] using h.const_mul (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * Real.sin α)
    rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        integral_sgnCos_mul_cos_pow_eq_zero,
        integral_sgnCos_mul_cos_pow_mul_cos,
        integral_sgnCos_mul_cos_pow_mul_sin]
    ring
  simp_rw [hinner]
  have ha1 : IntervalIntegrable
      (fun α => (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * Real.cos α) *
        (absCosPowInt m * Real.cos y)) volume 0 (2 * Real.pi) := by
    have h := hshift_int x (fun α => (Real.cos (α - x)) ^ (2 * m) * Real.cos α)
      (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul Real.continuous_cos)
    simpa [mul_assoc] using h.mul_const (absCosPowInt m * Real.cos y)
  have ha2 : IntervalIntegrable
      (fun α => (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * Real.sin α) *
        (absCosPowInt m * Real.sin y)) volume 0 (2 * Real.pi) := by
    have h := hshift_int x (fun α => (Real.cos (α - x)) ^ (2 * m) * Real.sin α)
      (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul Real.continuous_sin)
    simpa [mul_assoc] using h.mul_const (absCosPowInt m * Real.sin y)
  rw [intervalIntegral.integral_add ha1 ha2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      integral_sgnCos_mul_cos_pow_mul_cos, integral_sgnCos_mul_cos_pow_mul_sin,
      Real.cos_sub]
  have hden : cosPowNorm m ≠ 0 := ne_of_gt (cosPowNorm_pos m)
  field_simp [hden]

/-- **Exact CHSH value of the chain:** `S_m = 2√2 · c_m²` at the canonical CHSH angles. -/
theorem chain_chsh_eq (m : ℕ) :
    chainCorrelator m 0 (Real.pi / 4) + chainCorrelator m 0 (-(Real.pi / 4))
      + chainCorrelator m (Real.pi / 2) (Real.pi / 4)
      - chainCorrelator m (Real.pi / 2) (-(Real.pi / 4))
      = 2 * Real.sqrt 2 * (avgAbsCos m) ^ 2 := by
  simp_rw [chain_correlator_eq]
  have h1 : (0 : ℝ) - Real.pi / 4 = -(Real.pi / 4) := by ring
  have h2 : (0 : ℝ) - -(Real.pi / 4) = Real.pi / 4 := by ring
  have h3 : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
  have h4 : Real.pi / 2 - -(Real.pi / 4) = Real.pi - Real.pi / 4 := by ring
  rw [h1, h2, h3, h4, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_four]
  ring

/-- At `m = 0` (no device–particle preference), `S_0 = 8√2 / π² < 2`. -/
theorem chain_chsh_zero_lt_two :
    2 * Real.sqrt 2 * (avgAbsCos 0) ^ 2 < 2 := by
  rw [avgAbsCos_zero]
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hsq2 : Real.sqrt 2 < 1.42 := by
    have h : (2 : ℝ) < (1.42 : ℝ) ^ 2 := by norm_num
    calc Real.sqrt 2 < Real.sqrt ((1.42 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h
      _ = 1.42 := Real.sqrt_sq (by norm_num)
  have hpi_pos : (0 : ℝ) < Real.pi ^ 2 := by positivity
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ hpi_pos]
  nlinarith

/-- **Mildest smooth preference beats Bell's limit:**
At `m = 1` (`cos²(α - x)`), `S_1 = 128√2 / (9π²) > 2` (approx. `2.0379`). -/
theorem chain_chsh_one_gt_two :
    2 < 2 * Real.sqrt 2 * (avgAbsCos 1) ^ 2 := by
  rw [avgAbsCos_one]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq2 : (1.414 : ℝ) < Real.sqrt 2 := by
    have h : (1.414 : ℝ) ^ 2 < 2 := by norm_num
    calc (1.414 : ℝ) = Real.sqrt ((1.414 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) h
  have hden : (0 : ℝ) < (3 * Real.pi) ^ 2 := by positivity
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ hden]
  nlinarith

/-! ### 3. Repulsive Haar `U(2)` equivalence (`sin^{2m}`) and undoubled-angle failure -/

/-- Repulsive angle-doubled Haar `U(2)` weights `sin^{2m}(α - x)` equal `cos^{2m}(α - (x + π/2))`,
so shifting both labs' axes by `π/2` preserves `x - y`, flat `Z`, no-signalling, and `S_m = 2√2 c_m²`. -/
theorem sin_pow_shift_equiv (m : ℕ) (α x : ℝ) :
    (Real.sin (α - x)) ^ (2 * m) = (Real.cos (α - (x + Real.pi / 2))) ^ (2 * m) := by
  have h : α - (x + Real.pi / 2) = (α - x) - Real.pi / 2 := by ring
  rw [h, Real.cos_sub_pi_div_two]

private lemma integral_cos_eq_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
  simp

private lemma integral_sin_eq_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 0 := by
  simp

private lemma integral_cos_sq_eq_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 = Real.pi := by
  have h := cosPowNorm_succ 0
  rw [cosPowNorm_zero] at h
  unfold cosPowNorm at h
  simpa using h

private lemma integral_sin_sq_eq_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.sin θ) ^ 2 = Real.pi := by
  have hsc : ∀ θ : ℝ, (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := fun θ => by
    linarith [Real.sin_sq_add_cos_sq θ]
  simp_rw [hsc]
  have hc : IntervalIntegrable (fun θ => (Real.cos θ) ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hc,
      intervalIntegral.integral_const, smul_eq_mul, integral_cos_sq_eq_pi]
  ring

private lemma integral_cos_mul_sin_eq_zero :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin θ = 0 := by
  refine integral_periodic_odd_eq_zero ?_ ?_
  · intro θ; simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro θ; rw [Real.cos_neg, Real.sin_neg]; ring

/-- **Necessity of doubling the angle:**
Using the *undoubled* Haar `U(2)` weight `1 - cos(α - x)` at both labs breaks flat setting
frequencies: `Z(x, y) = 4π² (1 - ¼ cos(x - y))` (40% max-to-min variation). -/
theorem undoubled_chain_nonflat_Z (x y : ℝ) :
    (∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi),
      (1 - Real.cos (α - x)) * (1 - Real.cos (α - β)) * (1 - Real.cos (β - y)))
      = 4 * Real.pi ^ 2 * (1 - (1 / 4 : ℝ) * Real.cos (x - y)) := by
  have hcos_shift : ∀ c : ℝ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ - c)) = 0 := fun c => by
    rw [periodic_integral_shift (fun θ => Real.cos_add_two_pi θ) c, integral_cos_eq_zero]
  have hcos_cos : ∀ c : ℝ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos (θ - c)) * Real.cos θ)
        = -Real.pi * Real.cos c := by
    intro c
    have hexp : ∀ θ : ℝ, (1 - Real.cos (θ - c)) * Real.cos θ
        = Real.cos θ - Real.cos c * (Real.cos θ) ^ 2 - Real.sin c * (Real.cos θ * Real.sin θ) := by
      intro θ; rw [Real.cos_sub]; ring
    simp_rw [hexp]
    have h1 : IntervalIntegrable Real.cos volume 0 (2 * Real.pi) :=
      Real.continuous_cos.intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun θ => Real.cos c * (Real.cos θ) ^ 2) volume 0 (2 * Real.pi) :=
      ((Real.continuous_cos.pow 2).const_mul _).intervalIntegrable _ _
    have h3 : IntervalIntegrable (fun θ => Real.sin c * (Real.cos θ * Real.sin θ)) volume 0 (2 * Real.pi) :=
      ((Real.continuous_cos.mul Real.continuous_sin).const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_eq_zero, integral_cos_sq_eq_pi, integral_cos_mul_sin_eq_zero]
    ring
  have hcos_sin : ∀ c : ℝ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos (θ - c)) * Real.sin θ)
        = -Real.pi * Real.sin c := by
    intro c
    have hexp : ∀ θ : ℝ, (1 - Real.cos (θ - c)) * Real.sin θ
        = Real.sin θ - Real.cos c * (Real.cos θ * Real.sin θ) - Real.sin c * (Real.sin θ) ^ 2 := by
      intro θ; rw [Real.cos_sub]; ring
    simp_rw [hexp]
    have h1 : IntervalIntegrable Real.sin volume 0 (2 * Real.pi) :=
      Real.continuous_sin.intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun θ => Real.cos c * (Real.cos θ * Real.sin θ)) volume 0 (2 * Real.pi) :=
      ((Real.continuous_cos.mul Real.continuous_sin).const_mul _).intervalIntegrable _ _
    have h3 : IntervalIntegrable (fun θ => Real.sin c * (Real.sin θ) ^ 2) volume 0 (2 * Real.pi) :=
      ((Real.continuous_sin.pow 2).const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_sin_eq_zero, integral_cos_mul_sin_eq_zero, integral_sin_sq_eq_pi]
    ring
  have h1c : ∀ c : ℝ, (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos (θ - c))) = 2 * Real.pi := by
    intro c
    have hc : IntervalIntegrable (fun θ => Real.cos (θ - c)) volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const hc,
        intervalIntegral.integral_const, smul_eq_mul, hcos_shift]
    ring
  have hinner : ∀ α : ℝ,
      (∫ β in (0 : ℝ)..(2 * Real.pi),
        (1 - Real.cos (α - x)) * (1 - Real.cos (α - β)) * (1 - Real.cos (β - y)))
        = (1 - Real.cos (α - x)) * (2 * Real.pi)
          + ((1 - Real.cos (α - x)) * Real.cos α) * (Real.pi * Real.cos y)
          + ((1 - Real.cos (α - x)) * Real.sin α) * (Real.pi * Real.sin y) := by
    intro α
    have hexp : ∀ β : ℝ,
        (1 - Real.cos (α - x)) * (1 - Real.cos (α - β)) * (1 - Real.cos (β - y))
          = (1 - Real.cos (α - x)) * (1 - Real.cos (β - y))
            - ((1 - Real.cos (α - x)) * Real.cos α) * ((1 - Real.cos (β - y)) * Real.cos β)
            - ((1 - Real.cos (α - x)) * Real.sin α) * ((1 - Real.cos (β - y)) * Real.sin β) := by
      intro β; rw [Real.cos_sub α β]; ring
    simp_rw [hexp]
    have i1 : IntervalIntegrable (fun β => (1 - Real.cos (α - x)) * (1 - Real.cos (β - y)))
        volume 0 (2 * Real.pi) :=
      ((continuous_const.sub (Real.continuous_cos.comp (continuous_id.sub continuous_const))).const_mul _).intervalIntegrable _ _
    have i2 : IntervalIntegrable
        (fun β => ((1 - Real.cos (α - x)) * Real.cos α) * ((1 - Real.cos (β - y)) * Real.cos β))
        volume 0 (2 * Real.pi) :=
      (((continuous_const.sub (Real.continuous_cos.comp (continuous_id.sub continuous_const))).mul
        Real.continuous_cos).const_mul _).intervalIntegrable _ _
    have i3 : IntervalIntegrable
        (fun β => ((1 - Real.cos (α - x)) * Real.sin α) * ((1 - Real.cos (β - y)) * Real.sin β))
        volume 0 (2 * Real.pi) :=
      (((continuous_const.sub (Real.continuous_cos.comp (continuous_id.sub continuous_const))).mul
        Real.continuous_sin).const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, h1c, hcos_cos, hcos_sin]
    ring
  simp_rw [hinner]
  have j1 : IntervalIntegrable (fun α => (1 - Real.cos (α - x)) * (2 * Real.pi)) volume 0 (2 * Real.pi) :=
    ((continuous_const.sub (Real.continuous_cos.comp (continuous_id.sub continuous_const))).mul_const _).intervalIntegrable _ _
  have j2 : IntervalIntegrable
      (fun α => ((1 - Real.cos (α - x)) * Real.cos α) * (Real.pi * Real.cos y)) volume 0 (2 * Real.pi) :=
    (((continuous_const.sub (Real.continuous_cos.comp (continuous_id.sub continuous_const))).mul
      Real.continuous_cos).mul_const _).intervalIntegrable _ _
  have j3 : IntervalIntegrable
      (fun α => ((1 - Real.cos (α - x)) * Real.sin α) * (Real.pi * Real.sin y)) volume 0 (2 * Real.pi) :=
    (((continuous_const.sub (Real.continuous_cos.comp (continuous_id.sub continuous_const))).mul
      Real.continuous_sin).mul_const _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (j1.add j2) j3, intervalIntegral.integral_add j1 j2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, h1c, hcos_cos, hcos_sin, Real.cos_sub]
  ring

/-! ### 4. 3D spherical chain (`S²` with Krishnapur source `1 - a · b` and weight `(a · x)^{2m}`) -/

/-- On `S²`, `u = a · x` is uniform on `[-1, 1]`, so the 3D axis-alignment average is
`c_m^{(3D)} = (∫_{-1}^1 |u| u^{2m} du) / (∫_{-1}^1 u^{2m} du) = (2m + 1) / (2m + 2)`. -/
theorem sphere_chain_vis (m : ℕ) :
    (∫ u in (-1 : ℝ)..1, |u| * u ^ (2 * m)) / (∫ u in (-1 : ℝ)..1, u ^ (2 * m))
      = (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) := by
  have hden : (∫ u in (-1 : ℝ)..1, u ^ (2 * m)) = 2 / (2 * (m : ℝ) + 1) := by
    rw [integral_pow]
    have hneg : ((-1 : ℝ) ^ (2 * m + 1)) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring
    rw [one_pow, hneg]
    push_cast
    ring
  have hnum : (∫ u in (-1 : ℝ)..1, |u| * u ^ (2 * m)) = 2 / (2 * (m : ℝ) + 2) := by
    have hcont : Continuous (fun u : ℝ => |u| * u ^ (2 * m)) :=
      continuous_abs.mul (continuous_pow _)
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
    have hleft : (∫ u in (-1 : ℝ)..0, |u| * u ^ (2 * m)) = ∫ u in (0 : ℝ)..1, |u| * u ^ (2 * m) := by
      have h := intervalIntegral.integral_comp_neg (fun u : ℝ => |u| * u ^ (2 * m)) (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero] at h
      have heven : ∀ u : ℝ, |-u| * (-u) ^ (2 * m) = |u| * u ^ (2 * m) := fun u => by
        rw [abs_neg, pow_mul, neg_sq, ← pow_mul]
      simp_rw [heven] at h
      exact h.symm
    have hpos : (∫ u in (0 : ℝ)..1, |u| * u ^ (2 * m)) = 1 / (2 * (m : ℝ) + 2) := by
      have hcongr : (∫ u in (0 : ℝ)..1, |u| * u ^ (2 * m)) = ∫ u in (0 : ℝ)..1, u ^ (2 * m + 1) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        rw [abs_of_nonneg hu.1, pow_succ]
        ring
      rw [hcongr, integral_pow, one_pow, zero_pow (by omega : 2 * m + 1 + 1 ≠ 0), sub_zero]
      push_cast
      ring
    rw [hleft, hpos]
    ring
  rw [hnum, hden]
  have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  field_simp [h1, h2]

/-- In 3D (`S²`), `m = 1` (`(a · x)²`) gives `S_1^{(3D)} = 9√2 / 8 < 2` and `m = 2` gives
`S_2^{(3D)} = 25√2 / 18 < 2`, whereas `m = 3` (`(a · x)⁶`) first violates Bell's limit:
`S_3^{(3D)} = 49√2 / 32 > 2`. -/
theorem sphere_chsh_thresholds :
    2 * Real.sqrt 2 * ((3 / 4 : ℝ) ^ 2) < 2 ∧
    2 * Real.sqrt 2 * ((5 / 6 : ℝ) ^ 2) < 2 ∧
    2 < 2 * Real.sqrt 2 * ((7 / 8 : ℝ) ^ 2) := by
  have hsq2_lo : (1.414 : ℝ) < Real.sqrt 2 := by
    calc (1.414 : ℝ) = Real.sqrt ((1.414 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hsq2_hi : Real.sqrt 2 < 1.42 := by
    calc Real.sqrt 2 < Real.sqrt ((1.42 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1.42 := Real.sqrt_sq (by norm_num)
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

end LocalChainModel
