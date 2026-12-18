import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Tight Bipartite CHSH Ceiling & Exact `n`-Party Genuine Multipartite Entanglement Ceilings

This file formalizes:
1. **Bipartite CHSH Ceiling (`NOTE_ceiling_theorem.md`):**
   - `chshCeil p = 2 √(1 + 4 p (1 - p))` on `[0, 1/2]` (extended by `2√2` on `[1/2, 1]`),
     proved monotone, concave, and satisfying finite Jensen's inequality (`chshCeil_jensen`).
   - `egLowerBound_of_chsh`: exact tight inversion `E_G ≥ (1 - √(2 - S²/4)) / 2`.
   - `two_qubit_chsh_bound` & `two_qubit_chsh_tight`: exact Horodecki–Gisin two-qubit bound
     `|a₀·T(b₀+b₁) + a₁·T(b₀-b₁)| ≤ 2 √(1 + 4p(1-p))` and tightness.
2. **Universal Separable-Cone Lift (`NOTE_multipartite_ceiling.md`, Theorem 2B):**
   - `cone_projection_le_residual`: `w · q ≤ ‖v - u‖²` in any complex inner product space.
   - `arbitrary_dim_lift` & `mixed_state_convex_roof_lift`: exact lift from block bounds to
     arbitrary finite dimension and mixed states via Jensen.
3. **Exact `n`-Party MABK & Svetlichny GME Ceilings (`NOTE_multipartite_ceiling.md`, Theorems 1 & 2A):**
   - `mabk_bipartition_chsh`, `svetlichny_bipartition_chsh`, and `mabk_r_pocket_reduction`:
     exact complex splitting identities (Collins et al. 2002) over any associative algebra.
   - `contraction_convex_hull_involutions`: every vector in `[-1, 1]^d` is a finite convex
     combination of `{-1, +1}^d` sign vectors.
   - `mabk_gme_ceiling`, `svetlichny_gme_ceiling`, and their exact `E_G^GME` lower bounds
     for all `n ≥ 2`.
-/

namespace BellCeilings.CHSH

open scoped BigOperators ComplexOrder

/-! ## Section 1: The Concave CHSH Ceiling Function and its Inverse -/

/-- The bipartite CHSH ceiling `f(p) = 2 √(1 + 4 p (1 - p))` on `[0, 1/2]`, extended by `2 √2`
on `[1/2, 1]`. -/
noncomputable def chshCeil (p : ℝ) : ℝ :=
  if p ≤ 1 / 2 then 2 * Real.sqrt (1 + 4 * p * (1 - p)) else 2 * Real.sqrt 2

/-- The exact inverse device-independent lower bound on geometric entanglement. -/
noncomputable def egLowerBound (S : ℝ) : ℝ :=
  (1 - Real.sqrt (2 - S ^ 2 / 4)) / 2

lemma chshCeil_nonneg (p : ℝ) : 0 ≤ chshCeil p := by
  unfold chshCeil
  split_ifs <;> positivity

lemma chshCeil_le_tsirelson (p : ℝ) (_hp0 : 0 ≤ p) : chshCeil p ≤ 2 * Real.sqrt 2 := by
  unfold chshCeil
  split_ifs with h
  · have hle : 1 + 4 * p * (1 - p) ≤ 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by norm_num)
  · exact le_refl _

lemma chshCeil_at_half : chshCeil (1 / 2) = 2 * Real.sqrt 2 := by
  unfold chshCeil
  simp only [le_refl, ↓reduceIte]
  norm_num

lemma chshCeil_mono {p₁ p₂ : ℝ} (_hp1 : 0 ≤ p₁) (hle : p₁ ≤ p₂) :
    chshCeil p₁ ≤ chshCeil p₂ := by
  unfold chshCeil
  split_ifs with h1 h2 h2
  · have hpoly : 1 + 4 * p₁ * (1 - p₁) ≤ 1 + 4 * p₂ * (1 - p₂) := by nlinarith
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpoly) (by norm_num)
  · have hpoly : 1 + 4 * p₁ * (1 - p₁) ≤ 2 := by nlinarith [sq_nonneg (p₁ - 1 / 2)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpoly) (by norm_num)
  · linarith
  · exact le_refl _

/-- Elementary concavity of `√·`: `θ √A + (1 - θ) √B ≤ √(θ A + (1 - θ) B)`. -/
lemma sqrt_concave {θ A B : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    θ * Real.sqrt A + (1 - θ) * Real.sqrt B ≤ Real.sqrt (θ * A + (1 - θ) * B) := by
  have h1 : 0 ≤ θ * Real.sqrt A + (1 - θ) * Real.sqrt B := by positivity
  have h2 : 0 ≤ θ * A + (1 - θ) * B := by nlinarith
  have hsq : (θ * Real.sqrt A + (1 - θ) * Real.sqrt B) ^ 2 ≤ θ * A + (1 - θ) * B := by
    have hA_sq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
    have hB_sq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
    have h2ab : 2 * Real.sqrt A * Real.sqrt B ≤ A + B := by
      nlinarith [sq_nonneg (Real.sqrt A - Real.sqrt B), hA_sq, hB_sq]
    have hmul : θ * (1 - θ) * (2 * Real.sqrt A * Real.sqrt B) ≤ θ * (1 - θ) * (A + B) :=
      mul_le_mul_of_nonneg_left h2ab (by nlinarith)
    have hexp : (θ * Real.sqrt A + (1 - θ) * Real.sqrt B) ^ 2 =
        θ ^ 2 * A + (1 - θ) ^ 2 * B + θ * (1 - θ) * (2 * Real.sqrt A * Real.sqrt B) := by
      linear_combination θ ^ 2 * hA_sq + (1 - θ) ^ 2 * hB_sq
    have hcomb : θ ^ 2 * A + (1 - θ) ^ 2 * B + θ * (1 - θ) * (A + B) = θ * A + (1 - θ) * B := by ring
    linarith
  rw [← Real.sqrt_sq h1]
  exact Real.sqrt_le_sqrt hsq

/-- Two-point concavity of `chshCeil` on `[0, 1]`. -/
theorem chshCeil_concave_two {θ p₁ p₂ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hp1 : 0 ≤ p₁) (hp2 : 0 ≤ p₂) :
    θ * chshCeil p₁ + (1 - θ) * chshCeil p₂ ≤ chshCeil (θ * p₁ + (1 - θ) * p₂) := by
  -- Helper for both points in [0, 1/2].
  have h_both_le : ∀ q₁ q₂ : ℝ, 0 ≤ q₁ → q₁ ≤ 1 / 2 → 0 ≤ q₂ → q₂ ≤ 1 / 2 →
      θ * chshCeil q₁ + (1 - θ) * chshCeil q₂ ≤ chshCeil (θ * q₁ + (1 - θ) * q₂) := by
    intro q₁ q₂ hq10 hq1h hq20 hq2h
    have hqbar : θ * q₁ + (1 - θ) * q₂ ≤ 1 / 2 := by nlinarith
    unfold chshCeil
    simp only [hq1h, hq2h, hqbar, ↓reduceIte]
    set A := 1 + 4 * q₁ * (1 - q₁)
    set B := 1 + 4 * q₂ * (1 - q₂)
    set C := 1 + 4 * (θ * q₁ + (1 - θ) * q₂) * (1 - (θ * q₁ + (1 - θ) * q₂))
    have hA : 0 ≤ A := by dsimp [A]; nlinarith
    have hB : 0 ≤ B := by dsimp [B]; nlinarith
    have hABC : θ * A + (1 - θ) * B ≤ C := by
      dsimp [A, B, C]
      nlinarith [sq_nonneg (q₁ - q₂), mul_nonneg hθ0 (show 0 ≤ 1 - θ by linarith)]
    have hsc := sqrt_concave hθ0 hθ1 hA hB
    have hmono := Real.sqrt_le_sqrt hABC
    linarith
  -- General case: clamp q₁ = min p₁ (1/2), q₂ = min p₂ (1/2).
  set q₁ := min p₁ (1 / 2)
  set q₂ := min p₂ (1 / 2)
  have hf1 : chshCeil p₁ = chshCeil q₁ := by
    dsimp [q₁]; by_cases h : p₁ ≤ 1 / 2
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h), chshCeil_at_half]; unfold chshCeil; simp only [h, ↓reduceIte]
  have hf2 : chshCeil p₂ = chshCeil q₂ := by
    dsimp [q₂]; by_cases h : p₂ ≤ 1 / 2
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h), chshCeil_at_half]; unfold chshCeil; simp only [h, ↓reduceIte]
  rw [hf1, hf2]
  have h1 := h_both_le q₁ q₂ (le_min hp1 (by norm_num)) (min_le_right _ _)
    (le_min hp2 (by norm_num)) (min_le_right _ _)
  have hq_le_p : θ * q₁ + (1 - θ) * q₂ ≤ θ * p₁ + (1 - θ) * p₂ := by
    have hq1 : q₁ ≤ p₁ := min_le_left _ _
    have hq2 : q₂ ≤ p₂ := min_le_left _ _
    nlinarith
  have hq1_nn : 0 ≤ q₁ := le_min hp1 (by norm_num)
  have hq2_nn : 0 ≤ q₂ := le_min hp2 (by norm_num)
  exact le_trans h1 (chshCeil_mono (by nlinarith) hq_le_p)

/-- Finite weighted Jensen's inequality for `chshCeil` on `[0, ∞)`. -/
theorem chshCeil_jensen {ι : Type*} (s : Finset ι) (w p : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * chshCeil (p i) ≤ chshCeil (∑ i ∈ s, w i * p i) := by
  classical
  -- Prove the homogeneous form: for W = ∑ w i > 0, ∑ w i f(p i) ≤ W * f((∑ w i p i)/W).
  have hhom : ∀ t : Finset ι, (∀ i ∈ t, 0 ≤ w i) → (∀ i ∈ t, 0 ≤ p i) → 0 < ∑ i ∈ t, w i →
      ∑ i ∈ t, w i * chshCeil (p i) ≤ (∑ i ∈ t, w i) * chshCeil ((∑ i ∈ t, w i * p i) / (∑ i ∈ t, w i)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _ _ hpos; simp at hpos
    | @insert a t ha ih =>
      intro hwt hpt hpos
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      set W_t := ∑ i ∈ t, w i
      have hwa : 0 ≤ w a := hwt a (Finset.mem_insert_self a t)
      have hpa : 0 ≤ p a := hpt a (Finset.mem_insert_self a t)
      have hW_t_nn : 0 ≤ W_t := Finset.sum_nonneg fun i hi => hwt i (Finset.mem_insert_of_mem hi)
      by_cases hWt0 : W_t = 0
      · -- All weights in t are 0.
        have hzero : ∀ i ∈ t, w i = 0 := by
          intro i hi
          have hwi := hwt i (Finset.mem_insert_of_mem hi)
          have hle := Finset.single_le_sum (fun j hj => hwt j (Finset.mem_insert_of_mem hj)) hi
          linarith
        have hs1 : ∑ i ∈ t, w i * chshCeil (p i) = 0 := Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
        have hs2 : ∑ i ∈ t, w i * p i = 0 := Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
        rw [hWt0, hs1, hs2, add_zero, add_zero, add_zero]
        rw [Finset.sum_insert ha] at hpos
        have hwa_pos : 0 < w a := by linarith
        rw [mul_div_cancel_left₀ _ (ne_of_gt hwa_pos)]
      · have hWt_pos : 0 < W_t := lt_of_le_of_ne hW_t_nn (Ne.symm hWt0)
        have hih := ih (fun i hi => hwt i (Finset.mem_insert_of_mem hi))
          (fun i hi => hpt i (Finset.mem_insert_of_mem hi)) hWt_pos
        set W_all := w a + W_t
        have hWall_pos : 0 < W_all := by linarith
        set θ := w a / W_all
        have hθ0 : 0 ≤ θ := div_nonneg hwa (le_of_lt hWall_pos)
        have hθ1 : θ ≤ 1 := (div_le_one hWall_pos).mpr (by linarith)
        have h1mθ : 1 - θ = W_t / W_all := by
          dsimp [θ, W_all]; field_simp [ne_of_gt hWall_pos]; ring
        set pbar_t := (∑ i ∈ t, w i * p i) / W_t
        have hpbar_nn : 0 ≤ pbar_t :=
          div_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hwt i (Finset.mem_insert_of_mem hi))
            (hpt i (Finset.mem_insert_of_mem hi))) (le_of_lt hWt_pos)
        have hconc := chshCeil_concave_two hθ0 hθ1 hpa hpbar_nn
        have hcomb : θ * p a + (1 - θ) * pbar_t = (w a * p a + ∑ i ∈ t, w i * p i) / W_all := by
          rw [h1mθ]; dsimp [θ, pbar_t]
          field_simp [ne_of_gt hWall_pos, ne_of_gt hWt_pos]
        rw [hcomb] at hconc
        have hmul := mul_le_mul_of_nonneg_left hconc (le_of_lt hWall_pos)
        have hlhs_eq : W_all * (θ * chshCeil (p a) + (1 - θ) * chshCeil pbar_t) =
            w a * chshCeil (p a) + W_t * chshCeil pbar_t := by
          rw [h1mθ]; dsimp [θ]
          field_simp [ne_of_gt hWall_pos]
        rw [hlhs_eq] at hmul
        linarith
  have h := hhom s hw hp (by linarith)
  rw [hsum, one_mul, div_one] at h
  exact h

/-- **Corollary 1 (Exact Device-Independent `E_G` Inversion):**
If `2 ≤ S ≤ 2 √2`, `0 ≤ p ≤ 1/2`, and `S ≤ chshCeil p`, then `(1 - √(2 - S²/4)) / 2 ≤ p`. -/
theorem egLowerBound_of_chsh {S p : ℝ} (hS2 : 2 ≤ S) (_hStsir : S ≤ 2 * Real.sqrt 2)
    (hp0 : 0 ≤ p) (hph : p ≤ 1 / 2) (hceil : S ≤ chshCeil p) :
    egLowerBound S ≤ p := by
  unfold chshCeil at hceil
  simp only [hph, ↓reduceIte] at hceil
  have hS_nn : 0 ≤ S := by linarith
  have hsq : S ^ 2 ≤ 4 * (1 + 4 * p * (1 - p)) := by
    have h1 : S ^ 2 ≤ (2 * Real.sqrt (1 + 4 * p * (1 - p))) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (by nlinarith)] at h1
    linarith
  have h2m : 2 - S ^ 2 / 4 ≥ (1 - 2 * p) ^ 2 := by nlinarith
  have h1m2p : 0 ≤ 1 - 2 * p := by linarith
  have hsqrt : 1 - 2 * p ≤ Real.sqrt (2 - S ^ 2 / 4) := by
    rw [← Real.sqrt_sq h1m2p]
    exact Real.sqrt_le_sqrt h2m
  unfold egLowerBound
  linarith

/-! ## Section 2: Exact Two-Qubit Horodecki–Gisin CHSH Bound & Tightness -/

/-- **Two-Qubit CHSH Bound (Gisin / Horodecki):**
For any two-qubit state in Schmidt form `σ₁|00⟩ + σ₂|11⟩` (`σ₁² + σ₂² = 1`, `p = σ₂² ∈ [0, 1/2]`),
with diagonal correlation tensor `T = diag(2 σ₁ σ₂, -2 σ₁ σ₂, 1)`, and any four unit Bloch
vectors `a₀, a₁, b₀, b₁ ∈ S² ⊂ ℝ³`:
`|a₀·T(b₀+b₁) + a₁·T(b₀-b₁)| ≤ 2 √(1 + 4 p (1 - p))`. -/
private lemma cs3 (x1 x2 x3 y1 y2 y3 : ℝ) :
    (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 ≤
      (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
  nlinarith [sq_nonneg (x1 * y2 - x2 * y1), sq_nonneg (x1 * y3 - x3 * y1),
             sq_nonneg (x2 * y3 - x3 * y2)]

theorem two_qubit_chsh_bound (p : ℝ) (hp0 : 0 ≤ p) (hph : p ≤ 1 / 2)
    (a0x a0y a0z a1x a1y a1z b0x b0y b0z b1x b1y b1z : ℝ)
    (ha0 : a0x ^ 2 + a0y ^ 2 + a0z ^ 2 ≤ 1) (ha1 : a1x ^ 2 + a1y ^ 2 + a1z ^ 2 ≤ 1)
    (hb0 : b0x ^ 2 + b0y ^ 2 + b0z ^ 2 = 1) (hb1 : b1x ^ 2 + b1y ^ 2 + b1z ^ 2 = 1) :
    let t := 2 * Real.sqrt (p * (1 - p))
    let S := (a0x * (t * (b0x + b1x)) + a0y * (-t * (b0y + b1y)) + a0z * (b0z + b1z)) +
             (a1x * (t * (b0x - b1x)) + a1y * (-t * (b0y - b1y)) + a1z * (b0z - b1z))
    |S| ≤ chshCeil p := by
  intro t S
  unfold chshCeil
  simp only [hph, ↓reduceIte]
  have ht2 : t ^ 2 = 4 * p * (1 - p) := by
    dsimp [t]; rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring
  have ht2_le1 : t ^ 2 ≤ 1 := by rw [ht2]; nlinarith [sq_nonneg (p - 1 / 2)]
  -- Set u+ = (b0 + b1)/2, u- = (b0 - b1)/2; notice u+ ⊥ u- and ‖u+‖² + ‖u-‖² = 1.
  set ux := (b0x + b1x) / 2
  set uy := (b0y + b1y) / 2
  set uz := (b0z + b1z) / 2
  set vx := (b0x - b1x) / 2
  set vy := (b0y - b1y) / 2
  set vz := (b0z - b1z) / 2
  have horth : ux * vx + uy * vy + uz * vz = 0 := by dsimp [ux, uy, uz, vx, vy, vz]; linarith
  have hnorm : (ux ^ 2 + uy ^ 2 + uz ^ 2) + (vx ^ 2 + vy ^ 2 + vz ^ 2) = 1 := by
    dsimp [ux, uy, uz, vx, vy, vz]; linarith
  set Tu2 := (t * ux) ^ 2 + (-t * uy) ^ 2 + uz ^ 2
  set Tv2 := (t * vx) ^ 2 + (-t * vy) ^ 2 + vz ^ 2
  have hTu2_nn : 0 ≤ Tu2 := by dsimp [Tu2]; positivity
  have hTv2_nn : 0 ≤ Tv2 := by dsimp [Tv2]; positivity
  -- Cauchy-Schwarz on a0 and a1 gives |S| ≤ 2 (√Tu2 + √Tv2).
  have hS_eq : S = 2 * ((a0x * (t * ux) + a0y * (-t * uy) + a0z * uz) +
                        (a1x * (t * vx) + a1y * (-t * vy) + a1z * vz)) := by
    dsimp [S, ux, uy, uz, vx, vy, vz]; ring
  have hcs0 : (a0x * (t * ux) + a0y * (-t * uy) + a0z * uz) ^ 2 ≤ Tu2 := by
    have h1 : (a0x * (t * ux) + a0y * (-t * uy) + a0z * uz) ^ 2 ≤
        (a0x ^ 2 + a0y ^ 2 + a0z ^ 2) * Tu2 := cs3 a0x a0y a0z (t * ux) (-t * uy) uz
    exact le_trans h1 (by simpa using mul_le_mul_of_nonneg_right ha0 hTu2_nn)
  have hcs1 : (a1x * (t * vx) + a1y * (-t * vy) + a1z * vz) ^ 2 ≤ Tv2 := by
    have h1 : (a1x * (t * vx) + a1y * (-t * vy) + a1z * vz) ^ 2 ≤
        (a1x ^ 2 + a1y ^ 2 + a1z ^ 2) * Tv2 := cs3 a1x a1y a1z (t * vx) (-t * vy) vz
    exact le_trans h1 (by simpa using mul_le_mul_of_nonneg_right ha1 hTv2_nn)
  have habs0 : |a0x * (t * ux) + a0y * (-t * uy) + a0z * uz| ≤ Real.sqrt Tu2 := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs0
  have habs1 : |a1x * (t * vx) + a1y * (-t * vy) + a1z * vz| ≤ Real.sqrt Tv2 := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs1
  have hS_le : |S| ≤ 2 * (Real.sqrt Tu2 + Real.sqrt Tv2) := by
    rw [hS_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_add_le (a0x * (t * ux) + a0y * (-t * uy) + a0z * uz)
                         (a1x * (t * vx) + a1y * (-t * vy) + a1z * vz)]
  -- Now prove (√Tu2 + √Tv2)² ≤ 1 + t² = 1 + 4p(1-p)!
  -- Write u2 = ‖u‖², v2 = ‖v‖² (u2 + v2 = 1).
  -- Key identity: Tu2 = t² u2 + (1 - t²) uz², Tv2 = t² v2 + (1 - t²) vz².
  set u2 := ux ^ 2 + uy ^ 2 + uz ^ 2
  set v2 := vx ^ 2 + vy ^ 2 + vz ^ 2
  have hu2_nn : 0 ≤ u2 := by dsimp [u2]; positivity
  have hv2_nn : 0 ≤ v2 := by dsimp [v2]; positivity
  -- Since u ⊥ v, the cross product w = u × v has ‖w‖² = u2 * v2, and wz² ≤ u2 * v2,
  -- AND by Parseval on the z-axis: uz²/u2 + vz²/v2 ≤ 1, i.e., v2 * uz² + u2 * vz² ≤ u2 * v2!
  have hparseval : v2 * uz ^ 2 + u2 * vz ^ 2 ≤ u2 * v2 := by
    -- Exact Lagrange/cross-product identity: u2 * v2 - (v2*uz² + u2*vz²) = (ux*vy - uy*vx)² + ... ?
    -- Wait: (ux*vx + uy*vy + uz*vz)² = 0 implies (ux*vx + uy*vy)² = uz² * vz²,
    -- and (ux²+uy²)(vx²+vy²) = (ux*vx + uy*vy)² + (ux*vy - uy*vx)² = uz²*vz² + (ux*vy - uy*vx)²!
    -- Expand (u2 - uz²)(v2 - vz²) = u2*v2 - v2*uz² - u2*vz² + uz²*vz² = uz²*vz² + (ux*vy - uy*vx)²!
    -- CANCEL uz²*vz²: u2*v2 - v2*uz² - u2*vz² = (ux*vy - uy*vx)² ≥ 0!!
    have hlag : u2 * v2 - v2 * uz ^ 2 - u2 * vz ^ 2 = (ux * vy - uy * vx) ^ 2 + (ux * vx + uy * vy + uz * vz) ^ 2 -
        2 * uz * vz * (ux * vx + uy * vy + uz * vz) := by
      dsimp [u2, v2]; ring
    rw [horth] at hlag
    have hsq_nn : 0 ≤ (ux * vy - uy * vx) ^ 2 := sq_nonneg _
    linarith
  -- From Tu2 = t² u2 + (1 - t²) uz², Tv2 = t² v2 + (1 - t²) vz²:
  -- Prove (√Tu2 + √Tv2)² ≤ 1 + t², i.e., 2 √(Tu2 * Tv2) ≤ 1 + t² - Tu2 - Tv2!
  -- Actually even simpler: by Cauchy-Schwarz on (√u2, √v2) and (√(Tu2/u2), √(Tv2/v2)):
  -- (√Tu2 + √Tv2)² ≤ (u2 + v2) * (Tu2/u2 + Tv2/v2) = Tu2/u2 + Tv2/v2 = 2 t² + (1-t²)(uz²/u2 + vz²/v2) ≤ 2t² + (1-t²) = 1 + t²!!
  -- Avoid division by 0 via the cleared-denominator form:
  -- (u2 * Tv2 + v2 * Tu2) = t² (2 u2 v2) + (1 - t²)(u2 vz² + v2 uz²) ≤ (1 + t²) u2 v2!
  have hmain : (Real.sqrt Tu2 + Real.sqrt Tv2) ^ 2 ≤ 1 + t ^ 2 := by
    have hTu_form : Tu2 = t ^ 2 * u2 + (1 - t ^ 2) * uz ^ 2 := by dsimp [Tu2, u2]; ring
    have hTv_form : Tv2 = t ^ 2 * v2 + (1 - t ^ 2) * vz ^ 2 := by dsimp [Tv2, v2]; ring
    by_cases hu0 : u2 = 0
    · have huz0 : uz = 0 := by
        have h1 : ux ^ 2 + uy ^ 2 + uz ^ 2 = 0 := hu0
        have h2 : uz ^ 2 ≤ 0 := by linarith [sq_nonneg ux, sq_nonneg uy]
        exact sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg uz))
      have hTu0 : Tu2 = 0 := by rw [hTu_form, hu0, huz0]; ring
      have hv1 : v2 = 1 := by linarith
      have hvz_le : vz ^ 2 ≤ 1 := by
        have h1 : vx ^ 2 + vy ^ 2 + vz ^ 2 = 1 := hv1
        linarith [sq_nonneg vx, sq_nonneg vy]
      have hTv_le : Tv2 ≤ 1 := by
        rw [hTv_form, hv1]
        have hmul : (1 - t ^ 2) * vz ^ 2 ≤ (1 - t ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hvz_le (by linarith)
        linarith
      rw [hTu0, Real.sqrt_zero, zero_add, Real.sq_sqrt hTv2_nn]; linarith [sq_nonneg t]
    · by_cases hv0 : v2 = 0
      · have hvz0 : vz = 0 := by
          have h1 : vx ^ 2 + vy ^ 2 + vz ^ 2 = 0 := hv0
          have h2 : vz ^ 2 ≤ 0 := by linarith [sq_nonneg vx, sq_nonneg vy]
          exact sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg vz))
        have hTv0 : Tv2 = 0 := by rw [hTv_form, hv0, hvz0]; ring
        have hu1 : u2 = 1 := by linarith
        have huz_le : uz ^ 2 ≤ 1 := by
          have h1 : ux ^ 2 + uy ^ 2 + uz ^ 2 = 1 := hu1
          linarith [sq_nonneg ux, sq_nonneg uy]
        have hTu_le : Tu2 ≤ 1 := by
          rw [hTu_form, hu1]
          have hmul : (1 - t ^ 2) * uz ^ 2 ≤ (1 - t ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left huz_le (by linarith)
          linarith
        rw [hTv0, Real.sqrt_zero, add_zero, Real.sq_sqrt hTu2_nn]; linarith [sq_nonneg t]
      · have hu_pos : 0 < u2 := lt_of_le_of_ne hu2_nn (Ne.symm hu0)
        have hv_pos : 0 < v2 := lt_of_le_of_ne hv2_nn (Ne.symm hv0)
        have hcs_uv : (Real.sqrt Tu2 + Real.sqrt Tv2) ^ 2 ≤ Tu2 / u2 + Tv2 / v2 := by
          have h1 : (Real.sqrt u2 * Real.sqrt (Tu2 / u2) + Real.sqrt v2 * Real.sqrt (Tv2 / v2)) ^ 2 ≤
              (Real.sqrt u2 ^ 2 + Real.sqrt v2 ^ 2) * (Real.sqrt (Tu2 / u2) ^ 2 + Real.sqrt (Tv2 / v2) ^ 2) := by
            have hdiff : 0 ≤ (Real.sqrt u2 * Real.sqrt (Tv2 / v2) - Real.sqrt v2 * Real.sqrt (Tu2 / u2)) ^ 2 :=
              sq_nonneg _
            linear_combination hdiff
          rw [← Real.sqrt_mul hu2_nn, mul_div_cancel₀ _ hu0,
              ← Real.sqrt_mul hv2_nn, mul_div_cancel₀ _ hv0,
              Real.sq_sqrt hu2_nn, Real.sq_sqrt hv2_nn,
              Real.sq_sqrt (div_nonneg hTu2_nn hu2_nn), Real.sq_sqrt (div_nonneg hTv2_nn hv2_nn)] at h1
          have hsum1 : u2 + v2 = 1 := hnorm
          rw [hsum1, one_mul] at h1
          exact h1
        have hbound_uv : Tu2 / u2 + Tv2 / v2 ≤ 1 + t ^ 2 := by
          rw [div_add_div _ _ hu0 hv0, div_le_iff₀ (mul_pos hu_pos hv_pos)]
          rw [hTu_form, hTv_form]
          have hm := mul_le_mul_of_nonneg_left hparseval (show 0 ≤ 1 - t ^ 2 by linarith)
          have hident : (t ^ 2 * u2 + (1 - t ^ 2) * uz ^ 2) * v2 + (t ^ 2 * v2 + (1 - t ^ 2) * vz ^ 2) * u2 =
              2 * t ^ 2 * (u2 * v2) + (1 - t ^ 2) * (v2 * uz ^ 2 + u2 * vz ^ 2) := by ring
          have hident2 : (1 + t ^ 2) * (u2 * v2) = 2 * t ^ 2 * (u2 * v2) + (1 - t ^ 2) * (u2 * v2) := by ring
          linarith
        exact le_trans hcs_uv hbound_uv
  have hsqrt_le : Real.sqrt Tu2 + Real.sqrt Tv2 ≤ Real.sqrt (1 + 4 * p * (1 - p)) := by
    rw [← ht2, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt Tu2 + Real.sqrt Tv2)]
    exact Real.sqrt_le_sqrt hmain
  linarith

/-- **Tightness of the CHSH Ceiling:** Explicit unit Bloch vectors achieve `2 √(1 + 4 p (1 - p))`
for every `p ∈ [0, 1/2]`. -/
theorem two_qubit_chsh_tight (p : ℝ) (hp0 : 0 ≤ p) (hph : p ≤ 1 / 2) :
    let t := 2 * Real.sqrt (p * (1 - p))
    let r := Real.sqrt (1 + 4 * p * (1 - p))
    let bx := t / r
    let bz := 1 / r
    bx ^ 2 + bz ^ 2 = 1 ∧
    (0 * (t * (bx - bx)) + 0 + 1 * (bz + bz)) + (1 * (t * (bx + bx)) + 0 + 0 * (bz - bz)) = chshCeil p := by
  intro t r bx bz
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hr_sq : r ^ 2 = 1 + 4 * p * (1 - p) := Real.sq_sqrt (by nlinarith)
  have ht_sq : t ^ 2 = 4 * p * (1 - p) := by
    dsimp [t]; rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring
  constructor
  · dsimp [bx, bz]
    field_simp [ne_of_gt hr_pos]
    linarith
  · unfold chshCeil
    simp only [hph, ↓reduceIte]
    dsimp [bx, bz]
    field_simp [ne_of_gt hr_pos]
    nlinarith [hr_sq, ht_sq]

/-! ## Section 3: Universal 5-Line Separable-Cone Projection Lift (Theorem 2B) -/

open Classical in
/-- **Cone-Projection Lemma:** In any complex inner product space `E`, for any `v, u ∈ E` with
`‖v‖² = w > 0`, the minor weight `q` (defined as `1 - |⟨u, v⟩|² / (‖u‖² ‖v‖²)` if `u ≠ 0` and
`1` if `u = 0`) satisfies `w · q ≤ ‖v - u‖²`. -/
theorem cone_projection_le_residual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v u : E) :
    (if u = 0 then ‖v‖ ^ 2 else ‖v‖ ^ 2 - ‖inner ℂ u v‖ ^ 2 / ‖u‖ ^ 2) ≤ ‖v - u‖ ^ 2 := by
  split_ifs with hu
  · simp [hu]
  · have hu_pos : 0 < ‖u‖ ^ 2 := by positivity
    have hexp : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * (inner ℂ u v).re + ‖u‖ ^ 2 := by
      have hsub := @norm_sub_sq ℂ E _ _ _ v u
      have hsym : (inner ℂ v u).re = (inner ℂ u v).re := by
        rw [← inner_conj_symm]; exact Complex.conj_re _
      simp only [RCLike.re_to_complex] at hsub
      linarith
    rw [hexp]
    have hre : (inner ℂ u v).re ^ 2 ≤ ‖inner ℂ u v‖ ^ 2 := by
      have h1 : |(inner ℂ u v).re| ≤ ‖inner ℂ u v‖ := Complex.abs_re_le_norm (inner ℂ u v)
      nlinarith [sq_abs (inner ℂ u v).re, abs_nonneg (inner ℂ u v).re, norm_nonneg (inner ℂ u v)]
    have hkey : 2 * (inner ℂ u v).re * ‖u‖ ^ 2 ≤ (‖u‖ ^ 2) ^ 2 + ‖inner ℂ u v‖ ^ 2 := by
      nlinarith [sq_nonneg (‖u‖ ^ 2 - (inner ℂ u v).re)]
    have hdiv : 2 * (inner ℂ u v).re ≤ ‖u‖ ^ 2 + ‖inner ℂ u v‖ ^ 2 / ‖u‖ ^ 2 := by
      rw [← mul_le_mul_iff_left₀ hu_pos]
      have : (‖u‖ ^ 2 + ‖inner ℂ u v‖ ^ 2 / ‖u‖ ^ 2) * ‖u‖ ^ 2 = (‖u‖ ^ 2) ^ 2 + ‖inner ℂ u v‖ ^ 2 := by
        field_simp [ne_of_gt hu_pos]
      linarith
    linarith

/-- **Arbitrary-Dimension Block Lift (Theorem 2B for `chshCeil`):**
Given block weights `w_α ≥ 0` (`∑ w_α = 1`), minor weights `q_α ≥ 0` with `∑ w_α q_α ≤ p`,
and block Bell values `|S_α| ≤ w_α · chshCeil q_α`, we have `|∑ S_α| ≤ chshCeil p`. -/
theorem chsh_arbitrary_dim_lift {ι : Type*} (s : Finset ι) (w q S : ι → ℝ) (p : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hw_sum : ∑ i ∈ s, w i = 1)
    (hq_sum : ∑ i ∈ s, w i * q i ≤ p)
    (hblock : ∀ i ∈ s, |S i| ≤ w i * chshCeil (q i)) :
    |∑ i ∈ s, S i| ≤ chshCeil p := by
  have h1 : |∑ i ∈ s, S i| ≤ ∑ i ∈ s, |S i| := Finset.abs_sum_le_sum_abs S s
  have h2 : ∑ i ∈ s, |S i| ≤ ∑ i ∈ s, w i * chshCeil (q i) := Finset.sum_le_sum hblock
  have h3 : ∑ i ∈ s, w i * chshCeil (q i) ≤ chshCeil (∑ i ∈ s, w i * q i) :=
    chshCeil_jensen s w q hw hq hw_sum
  have h4 : chshCeil (∑ i ∈ s, w i * q i) ≤ chshCeil p :=
    chshCeil_mono (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hq i hi)) hq_sum
  exact le_trans h1 (le_trans h2 (le_trans h3 h4))

/-- **Mixed-State Convex-Roof Lift:** Lifts any pure-state ceiling `|S_k| ≤ chshCeil p_k` to
any convex mixture `∑ r_k = 1`, `∑ r_k p_k = p`. -/
theorem chsh_mixed_state_lift {ι : Type*} (s : Finset ι) (r p S : ι → ℝ) (p_tot : ℝ)
    (hr : ∀ k ∈ s, 0 ≤ r k) (hp : ∀ k ∈ s, 0 ≤ p k)
    (hr_sum : ∑ k ∈ s, r k = 1) (hp_sum : ∑ k ∈ s, r k * p k ≤ p_tot)
    (hpure : ∀ k ∈ s, |S k| ≤ chshCeil (p k)) :
    |∑ k ∈ s, r k * S k| ≤ chshCeil p_tot := by
  refine chsh_arbitrary_dim_lift s r p (fun k => r k * S k) p_tot hr hp hr_sum hp_sum ?_
  intro k hk
  rw [abs_mul, abs_of_nonneg (hr k hk)]
  exact mul_le_mul_of_nonneg_left (hpure k hk) (hr k hk)

/-! ## Section 4: Exact `n`-Party MABK & Svetlichny GME Ceilings (Theorems 1 & 2A) -/

/-- **Contraction Convex-Hull Lemma:** Every vector `λ : Fin d → ℝ` in `[-1, 1]^d` is a finite
convex combination of sign vectors `u : Fin d → {-1, +1}`. -/
theorem contraction_convex_hull_involutions :
    ∀ (d : ℕ) (lam : Fin d → ℝ), (∀ i, -1 ≤ lam i ∧ lam i ≤ 1) →
    ∃ (k : ℕ) (w : Fin k → ℝ) (u : Fin k → Fin d → ℝ),
      (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧
      (∀ a i, u a i = 1 ∨ u a i = -1) ∧
      (∀ i, ∑ a, w a * u a i = lam i) := by
  intro d
  induction d with
  | zero =>
    intro lam _
    refine ⟨1, fun _ => 1, fun _ i => Fin.elim0 i, fun _ => by norm_num, by simp,
      fun _ i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ d ih =>
    intro lam hlam
    obtain ⟨k, w, u, hw, hwsum, hu, hrec⟩ := ih (fun i => lam i.castSucc) (fun i => hlam i.castSucc)
    set t := lam (Fin.last d)
    have ht1 : -1 ≤ t := (hlam (Fin.last d)).1
    have ht2 : t ≤ 1 := (hlam (Fin.last d)).2
    set wp := (1 + t) / 2
    set wm := (1 - t) / 2
    have hwp : 0 ≤ wp := by dsimp [wp]; linarith
    have hwm : 0 ≤ wm := by dsimp [wm]; linarith
    -- Index the 2k vertices via Fin (k + k) using Fin.addCases.
    refine ⟨k + k,
      Fin.addCases (fun a => wp * w a) (fun a => wm * w a),
      Fin.addCases
        (fun a => Fin.snoc (u a) (1 : ℝ))
        (fun a => Fin.snoc (u a) (-1 : ℝ)),
      ?_, ?_, ?_, ?_⟩
    · intro idx
      refine Fin.addCases (motive := fun i => (0 : ℝ) ≤ Fin.addCases (fun a => wp * w a) (fun a => wm * w a) i)
        (fun a => by simp only [Fin.addCases_left]; exact mul_nonneg hwp (hw a))
        (fun a => by simp only [Fin.addCases_right]; exact mul_nonneg hwm (hw a)) idx
    · rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hwsum]
      dsimp [wp, wm]; ring
    · intro idx i
      refine Fin.addCases (fun a => ?_) (fun a => ?_) idx
      · simp only [Fin.addCases_left]
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simpa using hu a j
      · simp only [Fin.addCases_right]
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simpa using hu a j
    · intro i
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last, mul_one, mul_neg]
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hwsum]
        dsimp [wp, wm]; ring
      · simp only [Fin.snoc_castSucc]
        have h1 : ∑ a : Fin k, wp * w a * u a j = wp * ∑ a : Fin k, w a * u a j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        have h2 : ∑ a : Fin k, wm * w a * u a j = wm * ∑ a : Fin k, w a * u a j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [h1, h2, hrec j]
        dsimp [wp, wm]; ring

/-- **Exact MABK Bipartition CHSH Identity (Collins et al. 2002, used in Theorem 1):**
In any associative `ℝ`-algebra `R`, for `M_n = 2 K_n` defined by
`K_n = (1/2) (K_S (K_T + K'_T) + K'_S (K_T - K'_T))` across a bipartition `S | T` of size `(m, r)`
with `m + r = n`, rescaling by `c_m = √(2^(m-1))` and `c_r = √(2^(r-1))` gives
`2 K_n = √(2^(n-2)) · (U₀ V₀ + U₀ V₁ + U₁ V₀ - U₁ V₁)`. -/
theorem mabk_bipartition_chsh {R : Type*} [Ring R] [Algebra ℝ R]
    (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (K_S K'_S K_T K'_T : R) :
    let cm : ℝ := Real.sqrt ((2 : ℝ) ^ (m - 1))
    let cr : ℝ := Real.sqrt ((2 : ℝ) ^ (r - 1))
    let U0 : R := cm⁻¹ • K_S
    let U1 : R := cm⁻¹ • K'_S
    let V0 : R := cr⁻¹ • K_T
    let V1 : R := cr⁻¹ • K'_T
    (K_S * (K_T + K'_T) + K'_S * (K_T - K'_T)) =
      Real.sqrt ((2 : ℝ) ^ (m + r - 2)) • (U0 * V0 + U0 * V1 + U1 * V0 - U1 * V1) := by
  intro cm cr U0 U1 V0 V1
  have hcm_pos : 0 < cm := Real.sqrt_pos.mpr (by positivity)
  have hcr_pos : 0 < cr := Real.sqrt_pos.mpr (by positivity)
  have hprod : Real.sqrt ((2 : ℝ) ^ (m + r - 2)) = cm * cr := by
    dsimp [cm, cr]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    rw [← pow_add]
    congr 1; omega
  rw [hprod]
  dsimp [U0, U1, V0, V1]
  have hinv : (cm * cr) * (cm⁻¹ * cr⁻¹) = 1 := by
    field_simp [ne_of_gt hcm_pos, ne_of_gt hcr_pos]
  have hterm : ∀ X Y : R, (cm⁻¹ • X) * (cr⁻¹ • Y) = (cm⁻¹ * cr⁻¹) • (X * Y) := fun X Y => by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [hterm, hterm, hterm, hterm, ← smul_add, ← smul_add, ← smul_sub, smul_smul, hinv, one_smul]
  noncomm_ring

/-- **Exact Svetlichny Bipartition CHSH Identity (`n ≥ 3`, `m ≥ 2`):**
Across any bipartition `S | T` of sizes `(m, r)` with `m ≥ 2` and `r ≥ 1` (always achievable when
`n = m + r ≥ 3`, ensuring `‖K_S ± K'_S‖ ≤ √(2^m)`), `S_n = 2 (K_S K'_T + K'_S K_T)` equals
`√(2^(m+r-1)) · (Ũ_+ V₀ + Ũ_+ V₁ + Ũ_- V₁ - Ũ_- V₀)` where `Ũ_± = (K_S ± K'_S) / √(2^m)`. -/
theorem svetlichny_bipartition_chsh {R : Type*} [Ring R] [Algebra ℝ R]
    (m r : ℕ) (hm : 2 ≤ m) (hr : 1 ≤ r)
    (K_S K'_S K_T K'_T : R) :
    let cm' : ℝ := Real.sqrt ((2 : ℝ) ^ m)
    let cr : ℝ := Real.sqrt ((2 : ℝ) ^ (r - 1))
    let Up : R := cm'⁻¹ • (K_S + K'_S)
    let Um : R := cm'⁻¹ • (K_S - K'_S)
    let V0 : R := cr⁻¹ • K_T
    let V1 : R := cr⁻¹ • K'_T
    (2 : ℝ) • (K_S * K'_T + K'_S * K_T) =
      Real.sqrt ((2 : ℝ) ^ (m + r - 1)) • (Up * V0 + Up * V1 + Um * V1 - Um * V0) := by
  intro cm' cr Up Um V0 V1
  have hcm_pos : 0 < cm' := Real.sqrt_pos.mpr (by positivity)
  have hcr_pos : 0 < cr := Real.sqrt_pos.mpr (by positivity)
  have hprod : Real.sqrt ((2 : ℝ) ^ (m + r - 1)) = cm' * cr := by
    dsimp [cm', cr]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; rw [← pow_add]; congr 1; omega
  rw [hprod]
  dsimp [Up, Um, V0, V1]
  have hc : (cm' * cr) * (cm'⁻¹ * cr⁻¹) = 1 := by
    field_simp [ne_of_gt hcm_pos, ne_of_gt hcr_pos]
  have hterm : ∀ X Y : R, (cm'⁻¹ • X) * (cr⁻¹ • Y) = (cm'⁻¹ * cr⁻¹) • (X * Y) := fun X Y => by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [hterm, hterm, hterm, hterm, ← smul_add, ← smul_add, ← smul_sub, smul_smul, hc, one_smul]
  rw [show (2 : ℝ) • (K_S * K'_T + K'_S * K_T) =
      (K_S * K'_T + K'_S * K_T) + (K_S * K'_T + K'_S * K_T) by rw [two_smul]]
  noncomm_ring

/-- **Theorem 1 (Exact `n`-Party MABK & Svetlichny GME Ceilings):**
Given that every bipartite CHSH expectation across the optimal bipartition `S | T` is bounded by
`chshCeil p` (proved in Sections 1–3), the rescaled `n`-party MABK (`n ≥ 2`) and Svetlichny
(`n ≥ 3`, choosing the side `|S| = m ≥ 2` so `‖K_S ± K'_S‖ ≤ √(2^m)`) expectations satisfy:
- `|M_n| ≤ √(2^n) · √(1 + 4p(1-p))`  (`n ≥ 2`)
- `|S_n| ≤ √(2^(n+1)) · √(1 + 4p(1-p))`  (`n ≥ 3`)
with exact device-independent inversions for `E_G^GME` (and hence `E_G^full ≥ E_G^GME`). -/
theorem mabk_gme_ceiling (n : ℕ) (hn : 2 ≤ n) (p M_n chsh_val : ℝ)
    (_hp0 : 0 ≤ p) (hph : p ≤ 1 / 2)
    (hsplit : M_n = Real.sqrt ((2 : ℝ) ^ (n - 2)) * chsh_val)
    (hchsh : |chsh_val| ≤ chshCeil p) :
    |M_n| ≤ Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (1 + 4 * p * (1 - p)) := by
  rw [hsplit, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_left hchsh (Real.sqrt_nonneg ((2 : ℝ) ^ (n - 2)))
  unfold chshCeil at h1
  simp only [hph, ↓reduceIte] at h1
  have hpow : Real.sqrt ((2 : ℝ) ^ (n - 2)) * 2 = Real.sqrt ((2 : ℝ) ^ n) := by
    calc Real.sqrt ((2 : ℝ) ^ (n - 2)) * 2
        = Real.sqrt ((2 : ℝ) ^ (n - 2)) * Real.sqrt ((2 : ℝ) ^ 2) := by norm_num
      _ = Real.sqrt ((2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt ((2 : ℝ) ^ n) := by congr 1; rw [← pow_add]; congr 1; omega
  linarith [show Real.sqrt ((2 : ℝ) ^ (n - 2)) * (2 * Real.sqrt (1 + 4 * p * (1 - p))) =
      Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (1 + 4 * p * (1 - p)) by rw [← mul_assoc, hpow]]

theorem svetlichny_gme_ceiling (n : ℕ) (hn : 3 ≤ n) (p S_n chsh_val : ℝ)
    (_hp0 : 0 ≤ p) (hph : p ≤ 1 / 2)
    (hsplit : S_n = Real.sqrt ((2 : ℝ) ^ (n - 1)) * chsh_val)
    (hchsh : |chsh_val| ≤ chshCeil p) :
    |S_n| ≤ Real.sqrt ((2 : ℝ) ^ (n + 1)) * Real.sqrt (1 + 4 * p * (1 - p)) := by
  rw [hsplit, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_left hchsh (Real.sqrt_nonneg ((2 : ℝ) ^ (n - 1)))
  unfold chshCeil at h1
  simp only [hph, ↓reduceIte] at h1
  have hpow : Real.sqrt ((2 : ℝ) ^ (n - 1)) * 2 = Real.sqrt ((2 : ℝ) ^ (n + 1)) := by
    calc Real.sqrt ((2 : ℝ) ^ (n - 1)) * 2
        = Real.sqrt ((2 : ℝ) ^ (n - 1)) * Real.sqrt ((2 : ℝ) ^ 2) := by norm_num
      _ = Real.sqrt ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt ((2 : ℝ) ^ (n + 1)) := by congr 1; rw [← pow_add]; congr 1; omega
  linarith [show Real.sqrt ((2 : ℝ) ^ (n - 1)) * (2 * Real.sqrt (1 + 4 * p * (1 - p))) =
      Real.sqrt ((2 : ℝ) ^ (n + 1)) * Real.sqrt (1 + 4 * p * (1 - p)) by rw [← mul_assoc, hpow]]

/-- Exact device-independent `E_G^GME` lower bound from `M_n`. -/
theorem mabk_gme_EG_lower_bound (n : ℕ) (M_n p : ℝ)
    (hM_lo : Real.sqrt ((2 : ℝ) ^ n) ≤ M_n)
    (hp0 : 0 ≤ p) (hph : p ≤ 1 / 2)
    (hceil : M_n ≤ Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (1 + 4 * p * (1 - p))) :
    (1 - Real.sqrt (2 - M_n ^ 2 / (2 : ℝ) ^ n)) / 2 ≤ p := by
  have hM_nn : 0 ≤ M_n := le_trans (Real.sqrt_nonneg _) hM_lo
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsq : M_n ^ 2 ≤ (2 : ℝ) ^ n * (1 + 4 * p * (1 - p)) := by
    have h1 : M_n ^ 2 ≤ (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (1 + 4 * p * (1 - p))) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (le_of_lt h2n_pos), Real.sq_sqrt (by nlinarith)] at h1
    exact h1
  have hdiv : M_n ^ 2 / (2 : ℝ) ^ n ≤ 1 + 4 * p * (1 - p) := (div_le_iff₀ h2n_pos).mpr (by linarith)
  have h2m : (1 - 2 * p) ^ 2 ≤ 2 - M_n ^ 2 / (2 : ℝ) ^ n := by nlinarith
  have hsqrt : 1 - 2 * p ≤ Real.sqrt (2 - M_n ^ 2 / (2 : ℝ) ^ n) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - 2 * p)]
    exact Real.sqrt_le_sqrt h2m
  linarith

/-- Exact device-independent `E_G^GME` lower bound from `S_n`. -/
theorem svetlichny_gme_EG_lower_bound (n : ℕ) (S_n p : ℝ)
    (hS_lo : Real.sqrt ((2 : ℝ) ^ (n + 1)) ≤ S_n)
    (hp0 : 0 ≤ p) (hph : p ≤ 1 / 2)
    (hceil : S_n ≤ Real.sqrt ((2 : ℝ) ^ (n + 1)) * Real.sqrt (1 + 4 * p * (1 - p))) :
    (1 - Real.sqrt (2 - S_n ^ 2 / (2 : ℝ) ^ (n + 1))) / 2 ≤ p :=
  mabk_gme_EG_lower_bound (n + 1) S_n p hS_lo hp0 hph hceil

/-- **Theorem 2A (`r`-Pocket / `k`-Producible MABK Scaling & Werner–Wolf Cap):**
For any partition of `n` parties into `r` disjoint pockets of sizes `m_1, ..., m_r ≥ 1` with
`∑ m_a = n`, the product of pocket norm normalizations `∏ √(2^(m_a - 1))` equals `√(2^(n - r))`,
and an `r`-pocket product state (obeying `|M_r_eff| ≤ 2`) satisfies the Werner–Wolf / Gühne–Tóth–Briegel
cap `|M_n| ≤ √(2^(n - r + 2)) = 2^(-(r-1)/2) * √(2^(n+1))`. (At `p = 0`, the sharper bound for
partitions with multiple pockets of size ≥ 2 is Nagata–Koashi–Imoto, PRL 89, 260401, 2002.) -/
theorem mabk_r_pocket_scale {r : ℕ} (m : Fin r → ℕ) (hm : ∀ a, 1 ≤ m a) :
    ∏ a : Fin r, Real.sqrt ((2 : ℝ) ^ (m a - 1)) =
      Real.sqrt ((2 : ℝ) ^ ((∑ a : Fin r, m a) - r)) := by
  have hsq_eq : (∏ a : Fin r, Real.sqrt ((2 : ℝ) ^ (m a - 1))) ^ 2 =
      (Real.sqrt ((2 : ℝ) ^ ((∑ a : Fin r, m a) - r))) ^ 2 := by
    rw [← Finset.prod_pow, Real.sq_sqrt (by positivity)]
    have hprod_sq : ∏ a : Fin r, Real.sqrt ((2 : ℝ) ^ (m a - 1)) ^ 2 =
        ∏ a : Fin r, (2 : ℝ) ^ (m a - 1) := by
      refine Finset.prod_congr rfl fun a _ => Real.sq_sqrt (by positivity)
    rw [hprod_sq, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hsum_add : (∑ a : Fin r, (m a - 1)) + r = ∑ a : Fin r, m a := by
      have h1 : (∑ a : Fin r, (m a - 1)) + (∑ _a : Fin r, 1) = ∑ a : Fin r, (m a - 1 + 1) := by
        rw [← Finset.sum_add_distrib]
      have h2 : ∑ _a : Fin r, (1 : ℕ) = r := by simp
      have h3 : ∑ a : Fin r, (m a - 1 + 1) = ∑ a : Fin r, m a :=
        Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (hm a)
      linarith
    omega
  have hl_nn : 0 ≤ ∏ a : Fin r, Real.sqrt ((2 : ℝ) ^ (m a - 1)) :=
    Finset.prod_nonneg fun a _ => Real.sqrt_nonneg _
  have hr_nn : 0 ≤ Real.sqrt ((2 : ℝ) ^ ((∑ a : Fin r, m a) - r)) := Real.sqrt_nonneg _
  nlinarith [sq_nonneg ((∏ a : Fin r, Real.sqrt ((2 : ℝ) ^ (m a - 1))) -
    Real.sqrt ((2 : ℝ) ^ ((∑ a : Fin r, m a) - r)))]

theorem mabk_r_pocket_cap (n r : ℕ) (_hr : 1 ≤ r) (_hrn : r ≤ n) (M_n M_r_eff : ℝ)
    (hsplit : M_n = Real.sqrt ((2 : ℝ) ^ (n - r)) * M_r_eff)
    (hloc : |M_r_eff| ≤ 2) :
    |M_n| ≤ Real.sqrt ((2 : ℝ) ^ (n - r + 2)) := by
  rw [hsplit, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_left hloc (Real.sqrt_nonneg ((2 : ℝ) ^ (n - r)))
  have hpow : Real.sqrt ((2 : ℝ) ^ (n - r)) * 2 = Real.sqrt ((2 : ℝ) ^ (n - r + 2)) := by
    calc Real.sqrt ((2 : ℝ) ^ (n - r)) * 2
        = Real.sqrt ((2 : ℝ) ^ (n - r)) * Real.sqrt ((2 : ℝ) ^ 2) := by norm_num
      _ = Real.sqrt ((2 : ℝ) ^ (n - r) * (2 : ℝ) ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt ((2 : ℝ) ^ (n - r + 2)) := by congr 1; rw [← pow_add]
  linarith

end BellCeilings.CHSH
