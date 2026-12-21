/-
Copyright (c) 2026. Released under the MIT license.

# Three-party positivity cones: slice-PSD collapse and 1-vs-2 cut reflection positivity

For three-party positive all-at-once laws with flat setting-triple frequencies `Z(x, y, z) = Z > 0`
on `{0, 1}³`, `PairwiseTriangleNoGo.lean` proved that both symmetric 3-way completely positive
couplings (`3W-CP`) and lab-symmetric pairwise reflection-positive triangles (`PW-Sym-RP`) stay
pinned at the classical local limits `|M₃| ≤ 2` and `|S₃| ≤ 4`. This module completes the
three-party positivity ladder:

1. **Strong bisector reflection positivity (`3W-SlicePSD`) collapses to local (`|M₃| ≤ 2, |S₃| ≤ 4`):**
   If a symmetric 3-way coupling tensor `T : σ → σ → σ → ℝ` has every fixed-outcome slice
   `(u, v) ↦ T u v w` positive semidefinite (even without requiring entrywise `T ≥ 0`), flat
   setting frequencies `Z(x, y, z) = Z > 0` force `F₀ - F₁` into the kernel of every lab-weight
   slice `T(M_{x,a}, ·, ·)`, and the exact 4-term cubic sum-of-squares identity proves
   * `slice_psd_mermin_le_two`: `|M₃| ≤ 2`,
   * `slice_psd_svetlichny_le_four`: `|S₃| ≤ 4`.

2. **1-vs-2 cut reflection positivity (`3W-CutDNN`) gives exactly the quantum Mermin and Svetlichny
   ceilings (`|M₃| ≤ 4`, `|S₃| ≤ 4√2`) from flatness alone:**
   If the 3-way coupling tensor `T(u; v, w)` is the off-diagonal block of a symmetric, entrywise
   non-negative, positive semidefinite extended crossing kernel `K` on `σ₁ ⊕ σ₂` with flat
   self-normalisers `Z^{(1,1)} = 1` and `Z^{(2,2)} = 1` (requiring no `F₀ = F₁` assumption):
   * `cut_rp_mermin_le_four` / `cut_rp_product_mermin_le_four`: `|M₃| ≤ 4`,
   * `cut_rp_svetlichny_le_four_sqrt2` / `cut_rp_product_svetlichny_le_four_sqrt2`: `|S₃| ≤ 4√2`,
   * `cut_rp_pair_sym_svetlichny_le_four`: imposing the symmetric pair condition
     `⟨h₀₁, h₁₀⟩ = ⟨h₀₀, h₁₁⟩` on the 2-party block collapses the Svetlichny ceiling from `4√2`
     straight down to `4` (note: the quantum `4√2` optimum violates this condition, having
     `+1 ≠ -1` because `C₀` and `C₁` do not commute with each other even though `B` and `C` commute).
-/
import Mathlib
import BellCeilings.ReflectionPositivity
import BellCeilings.MinBoundaryDim

namespace CorrelationBudget

open Real Finset

-- ============================================================================
-- Part 1: Strong bisector reflection positivity (3W-SlicePSD) => |M₃| ≤ 2, |S₃| ≤ 4
-- ============================================================================

section SlicePSDNoGo

variable {σ : Type*} [Fintype σ]

/-- Trilinear contraction of a 3-way coupling tensor `T` with three boundary weights `f, g, h`. -/
def triApply (T : σ → σ → σ → ℝ) (f g h : σ → ℝ) : ℝ :=
  ∑ u, ∑ v, ∑ w, f u * g v * h w * T u v w

lemma triApply_add_left (T : σ → σ → σ → ℝ) (f₁ f₂ g h : σ → ℝ) :
    triApply T (f₁ + f₂) g h = triApply T f₁ g h + triApply T f₂ g h := by
  simp only [triApply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma triApply_sub_left (T : σ → σ → σ → ℝ) (f₁ f₂ g h : σ → ℝ) :
    triApply T (f₁ - f₂) g h = triApply T f₁ g h - triApply T f₂ g h := by
  simp only [triApply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma triApply_smul_left (T : σ → σ → σ → ℝ) (c : ℝ) (f g h : σ → ℝ) :
    triApply T (c • f) g h = c * triApply T f g h := by
  simp only [triApply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => by ring

lemma triApply_add_mid (T : σ → σ → σ → ℝ) (f g₁ g₂ h : σ → ℝ) :
    triApply T f (g₁ + g₂) h = triApply T f g₁ h + triApply T f g₂ h := by
  simp only [triApply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma triApply_sub_mid (T : σ → σ → σ → ℝ) (f g₁ g₂ h : σ → ℝ) :
    triApply T f (g₁ - g₂) h = triApply T f g₁ h - triApply T f g₂ h := by
  simp only [triApply, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma triApply_smul_mid (T : σ → σ → σ → ℝ) (c : ℝ) (f g h : σ → ℝ) :
    triApply T f (c • g) h = c * triApply T f g h := by
  simp only [triApply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => by ring

lemma triApply_add_right (T : σ → σ → σ → ℝ) (f g h₁ h₂ : σ → ℝ) :
    triApply T f g (h₁ + h₂) = triApply T f g h₁ + triApply T f g h₂ := by
  simp only [triApply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma triApply_sub_right (T : σ → σ → σ → ℝ) (f g h₁ h₂ : σ → ℝ) :
    triApply T f g (h₁ - h₂) = triApply T f g h₁ - triApply T f g h₂ := by
  simp only [triApply, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma triApply_smul_right (T : σ → σ → σ → ℝ) (c : ℝ) (f g h : σ → ℝ) :
    triApply T f g (c • h) = c * triApply T f g h := by
  simp only [triApply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => by ring

lemma triApply_neg_left (T : σ → σ → σ → ℝ) (f g h : σ → ℝ) :
    triApply T (-f) g h = -triApply T f g h := by
  simp only [triApply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma triApply_neg_mid (T : σ → σ → σ → ℝ) (f g h : σ → ℝ) :
    triApply T f (-g) h = -triApply T f g h := by
  simp only [triApply, Pi.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]

lemma triApply_neg_right (T : σ → σ → σ → ℝ) (f g h : σ → ℝ) :
    triApply T f g (-h) = -triApply T f g h := by
  simp only [triApply, Pi.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]

lemma triApply_symm12 (T : σ → σ → σ → ℝ) (h12 : ∀ u v w, T u v w = T v u w) (f g h : σ → ℝ) :
    triApply T f g h = triApply T g f h := by
  unfold triApply
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun w _ => by rw [h12 u v w]; ring

lemma triApply_symm23 (T : σ → σ → σ → ℝ) (h23 : ∀ u v w, T u v w = T u w v) (f g h : σ → ℝ) :
    triApply T f g h = triApply T f h g := by
  unfold triApply
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => by rw [h23 u v w]; ring

lemma triApply_symm13 (T : σ → σ → σ → ℝ) (h12 : ∀ u v w, T u v w = T v u w)
    (h23 : ∀ u v w, T u v w = T u w v) (f g h : σ → ℝ) :
    triApply T f g h = triApply T h g f := by
  rw [triApply_symm12 T h12, triApply_symm23 T h23, triApply_symm12 T h12]

/-- The 2-party slice kernel induced by weighting the third coordinate of `T` by `a : σ → ℝ`. -/
def sliceKernel (T : σ → σ → σ → ℝ) (a : σ → ℝ) (u v : σ) : ℝ :=
  ∑ w, a w * T u v w

lemma crossForm_sliceKernel (T : σ → σ → σ → ℝ) (a f g : σ → ℝ) :
    crossForm (sliceKernel T a) f g = triApply T f g a := by
  simp only [crossForm, sliceKernel, triApply]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => by ring

lemma sliceKernel_symm (T : σ → σ → σ → ℝ) (h12 : ∀ u v w, T u v w = T v u w)
    (a : σ → ℝ) (u v : σ) : sliceKernel T a u v = sliceKernel T a v u := by
  simp only [sliceKernel]
  exact Finset.sum_congr rfl fun w _ => by rw [h12 u v w]

lemma crossForm_sliceKernel_nonneg (T : σ → σ → σ → ℝ)
    (hslice : ∀ w (h : σ → ℝ), 0 ≤ ∑ u, ∑ v, h u * h v * T u v w)
    {a : σ → ℝ} (ha : ∀ w, 0 ≤ a w) (h : σ → ℝ) :
    0 ≤ crossForm (sliceKernel T a) h h := by
  rw [crossForm_sliceKernel]
  have heq : triApply T h h a = ∑ w, a w * (∑ u, ∑ v, h u * h v * T u v w) := by
    unfold triApply
    calc ∑ u, ∑ v, ∑ w, h u * h v * a w * T u v w
        = ∑ u, ∑ w, ∑ v, h u * h v * a w * T u v w :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ w, ∑ u, ∑ v, h u * h v * a w * T u v w := Finset.sum_comm
      _ = ∑ w, a w * ∑ u, ∑ v, h u * h v * T u v w := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
  rw [heq]
  exact Finset.sum_nonneg fun w _ => mul_nonneg (ha w) (hslice w h)

/-- Exact 4-term cubic sum-of-squares identity for any symmetric trilinear form `triApply T`:
`8 * (2 T(F,F,F) - T(G₀,G₀,G₀) + 3 T(G₀,G₁,G₁)) = 3 T(F+G₁, v₁, v₁) + 3 T(F-G₁, v₂, v₂) + 2 T(F, F+G₀, F+G₀) + 8 T(F-G₀, F+G₀, F+G₀)`
where `v₁ = F - G₀ - 2 • G₁` and `v₂ = F - G₀ + 2 • G₁`. -/
theorem triApply_mermin_sos_identity (T : σ → σ → σ → ℝ)
    (h12 : ∀ u v w, T u v w = T v u w) (h23 : ∀ u v w, T u v w = T u w v)
    (F G₀ G₁ : σ → ℝ) :
    8 * (2 * triApply T F F F - triApply T G₀ G₀ G₀ + 3 * triApply T G₀ G₁ G₁) =
      3 * triApply T (F + G₁) (F - G₀ - (2 : ℝ) • G₁) (F - G₀ - (2 : ℝ) • G₁) +
      3 * triApply T (F - G₁) (F - G₀ + (2 : ℝ) • G₁) (F - G₀ + (2 : ℝ) • G₁) +
      2 * triApply T F (F + G₀) (F + G₀) +
      8 * triApply T (F - G₀) (F + G₀) (F + G₀) := by
  have sym_G0FF : triApply T G₀ F F = triApply T F F G₀ := triApply_symm13 T h12 h23 G₀ F F
  have sym_FG0F : triApply T F G₀ F = triApply T F F G₀ := triApply_symm23 T h23 F G₀ F
  have sym_G0FG0 : triApply T G₀ F G₀ = triApply T F G₀ G₀ := triApply_symm12 T h12 G₀ F G₀
  have sym_G0G0F : triApply T G₀ G₀ F = triApply T F G₀ G₀ := triApply_symm13 T h12 h23 G₀ G₀ F
  have sym_G1FF : triApply T G₁ F F = triApply T F F G₁ := triApply_symm13 T h12 h23 G₁ F F
  have sym_FG1F : triApply T F G₁ F = triApply T F F G₁ := triApply_symm23 T h23 F G₁ F
  have sym_G1FG1 : triApply T G₁ F G₁ = triApply T F G₁ G₁ := triApply_symm12 T h12 G₁ F G₁
  have sym_G1G1F : triApply T G₁ G₁ F = triApply T F G₁ G₁ := triApply_symm13 T h12 h23 G₁ G₁ F
  have sym_G1G0F : triApply T G₁ G₀ F = triApply T F G₀ G₁ := triApply_symm13 T h12 h23 G₁ G₀ F
  have sym_G1FG0 : triApply T G₁ F G₀ = triApply T F G₀ G₁ := by
    rw [triApply_symm12 T h12, triApply_symm23 T h23]
  have sym_FG1G0 : triApply T F G₁ G₀ = triApply T F G₀ G₁ := triApply_symm23 T h23 F G₁ G₀
  have sym_G0G1F : triApply T G₀ G₁ F = triApply T F G₀ G₁ := by
    rw [triApply_symm23 T h23, triApply_symm12 T h12]
  have sym_G1G0G0 : triApply T G₁ G₀ G₀ = triApply T G₀ G₀ G₁ := triApply_symm13 T h12 h23 G₁ G₀ G₀
  have sym_G0G1G0 : triApply T G₀ G₁ G₀ = triApply T G₀ G₀ G₁ := triApply_symm23 T h23 G₀ G₁ G₀
  have sym_G1G0G1 : triApply T G₁ G₀ G₁ = triApply T G₀ G₁ G₁ := triApply_symm12 T h12 G₁ G₀ G₁
  have sym_G1G1G0 : triApply T G₁ G₁ G₀ = triApply T G₀ G₁ G₁ := triApply_symm13 T h12 h23 G₁ G₁ G₀
  simp only [triApply_add_left, triApply_sub_left, triApply_smul_left,
    triApply_add_mid, triApply_sub_mid, triApply_smul_mid,
    triApply_add_right, triApply_sub_right, triApply_smul_right,
    sym_G0FF, sym_FG0F, sym_G0FG0, sym_G0G0F, sym_G1FF, sym_FG1F, sym_G1FG1, sym_G1G1F,
    sym_G1G0F, sym_G1FG0, sym_FG1G0, sym_G0G1F, sym_G1G0G0, sym_G0G1G0, sym_G1G0G1, sym_G1G1G0]
  ring

/-- Core upper bound for symmetric `3W-SlicePSD` with flat setting frequencies:
`T(G₀, G₀, G₀) - 3 T(G₀, G₁, G₁) ≤ 2 Z`. -/
lemma slice_psd_mermin_upper (T : σ → σ → σ → ℝ)
    (h12 : ∀ u v w, T u v w = T v u w) (h23 : ∀ u v w, T u v w = T u w v)
    (hslice : ∀ w (h : σ → ℝ), 0 ≤ ∑ u, ∑ v, h u * h v * T u v w)
    (M_pos M_neg : Fin 2 → σ → ℝ)
    (hMp : ∀ x u, 0 ≤ M_pos x u) (hMn : ∀ x u, 0 ≤ M_neg x u)
    (Z : ℝ) (hflat : ∀ x y z, triApply T (M_pos x + M_neg x) (M_pos y + M_neg y) (M_pos z + M_neg z) = Z) :
    triApply T (M_pos 0 - M_neg 0) (M_pos 0 - M_neg 0) (M_pos 0 - M_neg 0)
      - 3 * triApply T (M_pos 0 - M_neg 0) (M_pos 1 - M_neg 1) (M_pos 1 - M_neg 1) ≤ 2 * Z := by
  let F : Fin 2 → σ → ℝ := fun x => M_pos x + M_neg x
  let G : Fin 2 → σ → ℝ := fun x => M_pos x - M_neg x
  let S : σ → ℝ := F 0 - F 1
  have hF_nn : ∀ x u, 0 ≤ F x u := fun x u => add_nonneg (hMp x u) (hMn x u)
  -- Flatness gives T(F₀ + F₁, S, S) = Z₀₀₀ - Z₀₀₁ - Z₀₁₁ + Z₁₁₁ = 0
  have hsum_zero : triApply T (F 0 + F 1) S S = 0 := by
    have hsym000 : triApply T (F 0) (F 0) (F 0) = Z := hflat 0 0 0
    have hsym111 : triApply T (F 1) (F 1) (F 1) = Z := hflat 1 1 1
    have hsym100 : triApply T (F 1) (F 0) (F 0) = Z := hflat 1 0 0
    have hsym010 : triApply T (F 0) (F 1) (F 0) = Z := hflat 0 1 0
    have hsym001 : triApply T (F 0) (F 0) (F 1) = Z := hflat 0 0 1
    have hsym110 : triApply T (F 1) (F 1) (F 0) = Z := hflat 1 1 0
    have hsym101 : triApply T (F 1) (F 0) (F 1) = Z := hflat 1 0 1
    have hsym011 : triApply T (F 0) (F 1) (F 1) = Z := hflat 0 1 1
    simp only [S, triApply_add_left, triApply_sub_mid, triApply_sub_right,
      hsym000, hsym111, hsym100, hsym010, hsym001, hsym110, hsym101, hsym011]
    ring
  have hpsd_tri : ∀ {a : σ → ℝ}, (∀ u, 0 ≤ a u) → ∀ h, 0 ≤ triApply T a h h := fun ha h => by
    rw [triApply_symm13 T h12 h23, ← crossForm_sliceKernel]
    exact crossForm_sliceKernel_nonneg T hslice ha h
  have hsplit_sum : triApply T (F 0 + F 1) S S =
      triApply T (M_pos 0) S S + triApply T (M_neg 0) S S +
      triApply T (M_pos 1) S S + triApply T (M_neg 1) S S := by
    simp only [F, triApply_add_left]; ring
  have hmp1_0 : triApply T (M_pos 1) S S = 0 := by
    linarith [hpsd_tri (hMp 0) S, hpsd_tri (hMn 0) S, hpsd_tri (hMp 1) S, hpsd_tri (hMn 1) S]
  have hmn1_0 : triApply T (M_neg 1) S S = 0 := by
    linarith [hpsd_tri (hMp 0) S, hpsd_tri (hMn 0) S, hpsd_tri (hMp 1) S, hpsd_tri (hMn 1) S]
  -- By Cauchy-Schwarz on the PSD slices M_pos 1 and M_neg 1, S is orthogonal to every vector h
  have hMp1_orth : ∀ h, triApply T (M_pos 1) S h = 0 := fun h => by
    rw [triApply_symm13 T h12 h23, triApply_symm12 T h12, ← crossForm_sliceKernel]
    have h0 : crossForm (sliceKernel T (M_pos 1)) S S = 0 := by
      rw [crossForm_sliceKernel, ← triApply_symm13 T h12 h23]; exact hmp1_0
    exact crossForm_eq_zero_of_self_eq_zero (sliceKernel T (M_pos 1))
      (sliceKernel_symm T h12 _) (crossForm_sliceKernel_nonneg T hslice (hMp 1)) h0 h
  have hMn1_orth : ∀ h, triApply T (M_neg 1) S h = 0 := fun h => by
    rw [triApply_symm13 T h12 h23, triApply_symm12 T h12, ← crossForm_sliceKernel]
    have h0 : crossForm (sliceKernel T (M_neg 1)) S S = 0 := by
      rw [crossForm_sliceKernel, ← triApply_symm13 T h12 h23]; exact hmn1_0
    exact crossForm_eq_zero_of_self_eq_zero (sliceKernel T (M_neg 1))
      (sliceKernel_symm T h12 _) (crossForm_sliceKernel_nonneg T hslice (hMn 1)) h0 h
  have hF1_eq_F0_slice : ∀ (a : σ → ℝ), (a = M_pos 1 ∨ a = M_neg 1) → ∀ u v,
      triApply T a (F 0 - u) (F 0 - v) = triApply T a (F 1 - u) (F 1 - v) := by
    intro a ha u v
    have horth : ∀ h, triApply T a S h = 0 := by
      rcases ha with rfl | rfl; exact hMp1_orth; exact hMn1_orth
    have h1 : F 0 - u = (F 1 - u) + S := by ext i; simp only [S, Pi.add_apply, Pi.sub_apply]; ring
    have h2 : F 0 - v = (F 1 - v) + S := by ext i; simp only [S, Pi.add_apply, Pi.sub_apply]; ring
    rw [h1, h2]
    simp only [triApply_add_mid, triApply_add_right]
    have e1 : triApply T a (F 1 - u) S = 0 := by rw [triApply_symm23 T h23]; exact horth _
    have e2 : triApply T a S (F 1 - v) = 0 := horth _
    have e3 : triApply T a S S = 0 := horth S
    linarith
  -- Now apply the exact 4-term SOS identity with F₀, G₀, G₁!
  -- Wait: F₀ + G₁ and F₀ - G₁ are replaced via F₀ = F₁ + S on the first argument too!
  -- Specifically, triApply T (F₀ ± G₁) v v = triApply T (F₁ ± G₁) v v + triApply T S v v!
  -- And what is triApply T S v v? Let us check: S is orthogonal on M_pos 0, M_neg 0, M_pos 1, M_neg 1!
  have hmp0_0 : triApply T (M_pos 0) S S = 0 := by
    linarith [hpsd_tri (hMp 0) S, hpsd_tri (hMn 0) S, hpsd_tri (hMp 1) S, hpsd_tri (hMn 1) S]
  have hmn0_0 : triApply T (M_neg 0) S S = 0 := by
    linarith [hpsd_tri (hMp 0) S, hpsd_tri (hMn 0) S, hpsd_tri (hMp 1) S, hpsd_tri (hMn 1) S]
  have hMp0_orth : ∀ h, triApply T (M_pos 0) S h = 0 := fun h => by
    rw [triApply_symm13 T h12 h23, triApply_symm12 T h12, ← crossForm_sliceKernel]
    have h0 : crossForm (sliceKernel T (M_pos 0)) S S = 0 := by
      rw [crossForm_sliceKernel, ← triApply_symm13 T h12 h23]; exact hmp0_0
    exact crossForm_eq_zero_of_self_eq_zero (sliceKernel T (M_pos 0))
      (sliceKernel_symm T h12 _) (crossForm_sliceKernel_nonneg T hslice (hMp 0)) h0 h
  have hMn0_orth : ∀ h, triApply T (M_neg 0) S h = 0 := fun h => by
    rw [triApply_symm13 T h12 h23, triApply_symm12 T h12, ← crossForm_sliceKernel]
    have h0 : crossForm (sliceKernel T (M_neg 0)) S S = 0 := by
      rw [crossForm_sliceKernel, ← triApply_symm13 T h12 h23]; exact hmn0_0
    exact crossForm_eq_zero_of_self_eq_zero (sliceKernel T (M_neg 0))
      (sliceKernel_symm T h12 _) (crossForm_sliceKernel_nonneg T hslice (hMn 0)) h0 h
  -- Therefore triApply T S v w = 0 whenever v ∈ span{M_pos 0, M_neg 0, M_pos 1, M_neg 1}!
  have hS_F0 : ∀ h, triApply T S (F 0) h = 0 := fun h => by
    rw [triApply_symm12 T h12]; simp only [F, triApply_add_left, hMp0_orth h, hMn0_orth h, add_zero]
  have hS_G0 : ∀ h, triApply T S (G 0) h = 0 := fun h => by
    rw [triApply_symm12 T h12]; simp only [G, triApply_sub_left, hMp0_orth h, hMn0_orth h, sub_zero]
  have hS_G1 : ∀ h, triApply T S (G 1) h = 0 := fun h => by
    rw [triApply_symm12 T h12]; simp only [G, triApply_sub_left, hMp1_orth h, hMn1_orth h, sub_zero]
  have hS_v : ∀ (c : ℝ) (h : σ → ℝ), triApply T S (F 0 - G 0 + c • G 1) h = 0 := fun c h => by
    simp only [triApply_add_mid, triApply_sub_mid, triApply_smul_mid, hS_F0 h, hS_G0 h, hS_G1 h]; ring
  -- Non-negativity of all four SOS terms
  have ht1 : 0 ≤ triApply T (F 0 + G 1) (F 0 - G 0 - (2 : ℝ) • G 1) (F 0 - G 0 - (2 : ℝ) • G 1) := by
    have h1 : F 0 + G 1 = (2 : ℝ) • M_pos 1 + S := by
      ext i; simp only [F, G, S, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, triApply_add_left, triApply_smul_left]
    have hv_eq : F 0 - G 0 - (2 : ℝ) • G 1 = F 0 - G 0 + (-2 : ℝ) • G 1 := by
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hS0 : triApply T S (F 0 - G 0 - (2 : ℝ) • G 1) (F 0 - G 0 - (2 : ℝ) • G 1) = 0 := by
      rw [hv_eq]; exact hS_v (-2) _
    rw [hS0, add_zero]
    exact mul_nonneg (by norm_num) (hpsd_tri (hMp 1) _)
  have ht2 : 0 ≤ triApply T (F 0 - G 1) (F 0 - G 0 + (2 : ℝ) • G 1) (F 0 - G 0 + (2 : ℝ) • G 1) := by
    have h1 : F 0 - G 1 = (2 : ℝ) • M_neg 1 + S := by
      ext i; simp only [F, G, S, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, triApply_add_left, triApply_smul_left, hS_v 2 _, add_zero]
    exact mul_nonneg (by norm_num) (hpsd_tri (hMn 1) _)
  have ht3 : 0 ≤ triApply T (F 0) (F 0 + G 0) (F 0 + G 0) := hpsd_tri (hF_nn 0) _
  have ht4 : 0 ≤ triApply T (F 0 - G 0) (F 0 + G 0) (F 0 + G 0) := by
    have h1 : F 0 - G 0 = (2 : ℝ) • M_neg 0 := by
      ext i; simp only [F, G, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, triApply_smul_left]
    exact mul_nonneg (by norm_num) (hpsd_tri (hMn 0) _)
  have hsos := triApply_mermin_sos_identity T h12 h23 (F 0) (G 0) (G 1)
  have hZ0 : triApply T (F 0) (F 0) (F 0) = Z := hflat 0 0 0
  linarith

/-- **Strong bisector reflection positivity (`3W-SlicePSD`) Mermin no-go (`|M₃| ≤ 2`):**
For any symmetric 3-way coupling tensor `T` whose slices `(u, v) ↦ T u v w` are PSD (even without
requiring entrywise `T ≥ 0`) and any identical non-negative lab weights with flat setting-triple
frequencies `Z > 0`, the Mermin value obeys `|M₃| ≤ 2`. -/
theorem slice_psd_mermin_le_two (T : σ → σ → σ → ℝ)
    (h12 : ∀ u v w, T u v w = T v u w) (h23 : ∀ u v w, T u v w = T u w v)
    (hslice : ∀ w (h : σ → ℝ), 0 ≤ ∑ u, ∑ v, h u * h v * T u v w)
    (M_pos M_neg : Fin 2 → σ → ℝ)
    (hMp : ∀ x u, 0 ≤ M_pos x u) (hMn : ∀ x u, 0 ≤ M_neg x u)
    (Z : ℝ) (hZ : 0 < Z)
    (hflat : ∀ x y z, triApply T (M_pos x + M_neg x) (M_pos y + M_neg y) (M_pos z + M_neg z) = Z) :
    |(triApply T (M_pos 0 - M_neg 0) (M_pos 0 - M_neg 0) (M_pos 0 - M_neg 0)
      - 3 * triApply T (M_pos 0 - M_neg 0) (M_pos 1 - M_neg 1) (M_pos 1 - M_neg 1)) / Z| ≤ 2 := by
  have hup := slice_psd_mermin_upper T h12 h23 hslice M_pos M_neg hMp hMn Z hflat
  -- Swap M_pos 0 ↔ M_neg 0 to negate G₀ while keeping F₀ and G₁ unchanged!
  let Mp' : Fin 2 → σ → ℝ := fun x => if x = 0 then M_neg 0 else M_pos 1
  let Mn' : Fin 2 → σ → ℝ := fun x => if x = 0 then M_pos 0 else M_neg 1
  have hMp' : ∀ x u, 0 ≤ Mp' x u := fun x u => by fin_cases x <;> simp [Mp', hMp, hMn]
  have hMn' : ∀ x u, 0 ≤ Mn' x u := fun x u => by fin_cases x <;> simp [Mn', hMp, hMn]
  have hF' : ∀ x, Mp' x + Mn' x = M_pos x + M_neg x := fun x => by
    fin_cases x <;> (ext u; simp [Mp', Mn', add_comm])
  have hflat' : ∀ x y z, triApply T (Mp' x + Mn' x) (Mp' y + Mn' y) (Mp' z + Mn' z) = Z :=
    fun x y z => by rw [hF' x, hF' y, hF' z]; exact hflat x y z
  have hlo := slice_psd_mermin_upper T h12 h23 hslice Mp' Mn' hMp' hMn' Z hflat'
  have hG0' : Mp' 0 - Mn' 0 = -(M_pos 0 - M_neg 0) := by
    ext u; simp [Mp', Mn']
  have hG1' : Mp' 1 - Mn' 1 = M_pos 1 - M_neg 1 := by
    ext u; simp [Mp', Mn']
  rw [hG0', hG1', triApply_neg_left, triApply_neg_mid, triApply_neg_right, neg_neg,
    triApply_neg_left] at hlo
  rw [abs_le, div_le_iff₀ hZ, le_div_iff₀ hZ]
  constructor <;> linarith

/-- **Strong bisector reflection positivity (`3W-SlicePSD`) Svetlichny no-go (`|S₃| ≤ 4`):**
Under the same hypotheses, the symmetric Svetlichny value obeys `|S₃| ≤ 4`. -/
theorem slice_psd_svetlichny_le_four (T : σ → σ → σ → ℝ)
    (h12 : ∀ u v w, T u v w = T v u w) (h23 : ∀ u v w, T u v w = T u w v)
    (hslice : ∀ w (h : σ → ℝ), 0 ≤ ∑ u, ∑ v, h u * h v * T u v w)
    (M_pos M_neg : Fin 2 → σ → ℝ)
    (hMp : ∀ x u, 0 ≤ M_pos x u) (hMn : ∀ x u, 0 ≤ M_neg x u)
    (Z : ℝ) (hZ : 0 < Z)
    (hflat : ∀ x y z, triApply T (M_pos x + M_neg x) (M_pos y + M_neg y) (M_pos z + M_neg z) = Z) :
    |(triApply T (M_pos 0 - M_neg 0) (M_pos 0 - M_neg 0) (M_pos 0 - M_neg 0)
      + 3 * triApply T (M_pos 0 - M_neg 0) (M_pos 0 - M_neg 0) (M_pos 1 - M_neg 1)
      - 3 * triApply T (M_pos 0 - M_neg 0) (M_pos 1 - M_neg 1) (M_pos 1 - M_neg 1)
      - triApply T (M_pos 1 - M_neg 1) (M_pos 1 - M_neg 1) (M_pos 1 - M_neg 1)) / Z| ≤ 4 := by
  have hm1 := slice_psd_mermin_le_two T h12 h23 hslice M_pos M_neg hMp hMn Z hZ hflat
  -- Swap settings 0 ↔ 1 (and negate the new setting 0 by swapping its pos/neg!)
  let Mp' : Fin 2 → σ → ℝ := fun x => if x = 0 then M_neg 1 else M_pos 0
  let Mn' : Fin 2 → σ → ℝ := fun x => if x = 0 then M_pos 1 else M_neg 0
  have hMp' : ∀ x u, 0 ≤ Mp' x u := fun x u => by fin_cases x <;> simp [Mp', hMp, hMn]
  have hMn' : ∀ x u, 0 ≤ Mn' x u := fun x u => by fin_cases x <;> simp [Mn', hMp, hMn]
  have hflat' : ∀ x y z, triApply T (Mp' x + Mn' x) (Mp' y + Mn' y) (Mp' z + Mn' z) = Z := by
    intro x y z
    have hF' : ∀ a, Mp' a + Mn' a = M_pos (1 - a) + M_neg (1 - a) := fun a => by
      fin_cases a <;> (ext u; simp [Mp', Mn', add_comm])
    rw [hF' x, hF' y, hF' z]; exact hflat (1 - x) (1 - y) (1 - z)
  have hm2 := slice_psd_mermin_le_two T h12 h23 hslice Mp' Mn' hMp' hMn' Z hZ hflat'
  have hG0' : Mp' 0 - Mn' 0 = -(M_pos 1 - M_neg 1) := by ext u; simp [Mp', Mn']
  have hG1' : Mp' 1 - Mn' 1 = M_pos 0 - M_neg 0 := by ext u; simp [Mp', Mn']
  rw [hG0', hG1', triApply_neg_left, triApply_neg_mid, triApply_neg_right, neg_neg,
    triApply_neg_left] at hm2
  have hsym : triApply T (M_pos 1 - M_neg 1) (M_pos 0 - M_neg 0) (M_pos 0 - M_neg 0) =
      triApply T (M_pos 0 - M_neg 0) (M_pos 0 - M_neg 0) (M_pos 1 - M_neg 1) :=
    triApply_symm13 T h12 h23 _ _ _
  rw [hsym] at hm2
  rw [abs_le, div_le_iff₀ hZ, le_div_iff₀ hZ] at hm1 hm2 ⊢
  constructor <;> linarith

end SlicePSDNoGo

-- ============================================================================
-- Part 2: 1-vs-2 cut reflection positivity (3W-CutDNN) => |M₃| ≤ 4, |S₃| ≤ 4√2
-- ============================================================================

section CutReflectionPositivity

variable {τ : Type*} [Fintype τ]

/-- **Abstract 1-vs-2 cut reflection-positive Mermin ceiling (`|M₃| ≤ 4`):**
For any symmetric PSD bilinear form `crossForm K` and unit-bounded vectors `g₀, g₁` (single-party
differences) and `h₀₀, h₀₁, h₁₀, h₁₁` (two-party product differences), the Mermin combination
obeys `|M₃| ≤ 4`. -/
theorem cut_rp_mermin_le_four (K : τ → τ → ℝ) (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ v : τ → ℝ, 0 ≤ crossForm K v v)
    (g₀ g₁ h₀₀ h₀₁ h₁₀ h₁₁ : τ → ℝ)
    (hg₀ : crossForm K g₀ g₀ ≤ 1) (hg₁ : crossForm K g₁ g₁ ≤ 1)
    (hh₀₀ : crossForm K h₀₀ h₀₀ ≤ 1) (hh₀₁ : crossForm K h₀₁ h₀₁ ≤ 1)
    (hh₁₀ : crossForm K h₁₀ h₁₀ ≤ 1) (hh₁₁ : crossForm K h₁₁ h₁₁ ≤ 1) :
    |crossForm K g₀ h₀₀ - crossForm K g₀ h₁₁ - crossForm K g₁ h₀₁ - crossForm K g₁ h₁₀| ≤ 4 := by
  have hcs : ∀ u v, crossForm K u u ≤ 1 → crossForm K v v ≤ 1 → |crossForm K u v| ≤ 1 := by
    intro u v hu hv
    have h1 := crossForm_cauchy_schwarz K hsym hpsd u v
    have hu0 : 0 ≤ crossForm K u u := hpsd u
    have hv0 : 0 ≤ crossForm K v v := hpsd v
    have hsq : (crossForm K u v) ^ 2 ≤ 1 := h1.trans (by nlinarith)
    rw [abs_le]; constructor <;> nlinarith
  have e00 := hcs g₀ h₀₀ hg₀ hh₀₀
  have e11 := hcs g₀ h₁₁ hg₀ hh₁₁
  have e01 := hcs g₁ h₀₁ hg₁ hh₀₁
  have e10 := hcs g₁ h₁₀ hg₁ hh₁₀
  rw [abs_le] at e00 e11 e01 e10 ⊢
  constructor <;> linarith

/-- Exact parallelogram identity for the two Svetlichny composite vectors
`H₀ = h₀₀ + h₀₁ + h₁₀ - h₁₁` and `H₁ = h₀₀ - h₀₁ - h₁₀ - h₁₁`. -/
lemma svetlichny_parallelogram (K : τ → τ → ℝ) (hsym : ∀ i j, K i j = K j i)
    (h₀₀ h₀₁ h₁₀ h₁₁ : τ → ℝ) :
    crossForm K (h₀₀ + h₀₁ + h₁₀ - h₁₁) (h₀₀ + h₀₁ + h₁₀ - h₁₁) +
    crossForm K (h₀₀ - h₀₁ - h₁₀ - h₁₁) (h₀₀ - h₀₁ - h₁₀ - h₁₁) =
      2 * crossForm K (h₀₀ - h₁₁) (h₀₀ - h₁₁) + 2 * crossForm K (h₀₁ + h₁₀) (h₀₁ + h₁₀) := by
  simp only [crossForm_add_left, crossForm_add_right, crossForm_sub_left, crossForm_sub_right]
  rw [crossForm_symm K hsym h₀₁ h₀₀, crossForm_symm K hsym h₁₀ h₀₀,
    crossForm_symm K hsym h₁₁ h₀₀, crossForm_symm K hsym h₁₀ h₀₁,
    crossForm_symm K hsym h₁₁ h₀₁, crossForm_symm K hsym h₁₁ h₁₀]
  ring

/-- **Abstract 1-vs-2 cut reflection-positive Svetlichny ceiling (`|S₃| ≤ 4√2`):**
For any symmetric PSD bilinear form `crossForm K` and unit-bounded vectors `g₀, g₁` and
`h₀₀, h₀₁, h₁₀, h₁₁`, the Svetlichny combination obeys `|S₃| ≤ 4√2` (tight: attained by an
explicit rank-3 real `DNN₂₀` kernel). -/
theorem cut_rp_svetlichny_le_four_sqrt2 (K : τ → τ → ℝ) (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ v : τ → ℝ, 0 ≤ crossForm K v v)
    (g₀ g₁ h₀₀ h₀₁ h₁₀ h₁₁ : τ → ℝ)
    (hg₀ : crossForm K g₀ g₀ ≤ 1) (hg₁ : crossForm K g₁ g₁ ≤ 1)
    (hh₀₀ : crossForm K h₀₀ h₀₀ ≤ 1) (hh₀₁ : crossForm K h₀₁ h₀₁ ≤ 1)
    (hh₁₀ : crossForm K h₁₀ h₁₀ ≤ 1) (hh₁₁ : crossForm K h₁₁ h₁₁ ≤ 1) :
    |crossForm K g₀ h₀₀ + crossForm K g₀ h₀₁ + crossForm K g₀ h₁₀ - crossForm K g₀ h₁₁
      + crossForm K g₁ h₀₀ - crossForm K g₁ h₀₁ - crossForm K g₁ h₁₀ - crossForm K g₁ h₁₁| ≤ 4 * √2 := by
  set H₀ := h₀₀ + h₀₁ + h₁₀ - h₁₁
  set H₁ := h₀₀ - h₀₁ - h₁₀ - h₁₁
  have hH_bound : crossForm K H₀ H₀ + crossForm K H₁ H₁ ≤ 16 := by
    rw [svetlichny_parallelogram K hsym h₀₀ h₀₁ h₁₀ h₁₁]
    have ha : crossForm K (h₀₀ - h₁₁) (h₀₀ - h₁₁) ≤ 4 := by
      have hp := hpsd (h₀₀ + h₁₁)
      simp only [crossForm_add_left, crossForm_add_right, crossForm_sub_left, crossForm_sub_right] at hp ⊢
      rw [crossForm_symm K hsym h₁₁ h₀₀] at hp ⊢
      linarith
    have hb : crossForm K (h₀₁ + h₁₀) (h₀₁ + h₁₀) ≤ 4 := by
      have hp := hpsd (h₀₁ - h₁₀)
      simp only [crossForm_add_left, crossForm_add_right, crossForm_sub_left, crossForm_sub_right] at hp ⊢
      rw [crossForm_symm K hsym h₁₀ h₀₁] at hp ⊢
      linarith
    linarith
  have hS_eq : crossForm K g₀ H₀ + crossForm K g₁ H₁ =
      crossForm K g₀ h₀₀ + crossForm K g₀ h₀₁ + crossForm K g₀ h₁₀ - crossForm K g₀ h₁₁
      + crossForm K g₁ h₀₀ - crossForm K g₁ h₀₁ - crossForm K g₁ h₁₀ - crossForm K g₁ h₁₁ := by
    simp only [H₀, H₁, crossForm_add_right, crossForm_sub_right]; ring
  set c := 2 * √2
  have hc2 : c * c = 8 := by
    have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    simp only [c]; nlinarith
  have hc_pos : 0 < c := by positivity
  have hup : crossForm K g₀ H₀ + crossForm K g₁ H₁ ≤ 4 * √2 := by
    have s0 := hpsd (c • g₀ - H₀)
    have s1 := hpsd (c • g₁ - H₁)
    simp only [crossForm_sub_left, crossForm_sub_right, crossForm_smul_left, crossForm_smul_right] at s0 s1
    rw [crossForm_symm K hsym H₀ g₀] at s0
    rw [crossForm_symm K hsym H₁ g₁] at s1
    have e0 : c * (c * crossForm K g₀ g₀) = 8 * crossForm K g₀ g₀ := by rw [← mul_assoc, hc2]
    have e1 : c * (c * crossForm K g₁ g₁) = 8 * crossForm K g₁ g₁ := by rw [← mul_assoc, hc2]
    have hkey : 2 * c * (crossForm K g₀ H₀ + crossForm K g₁ H₁) ≤ 32 := by linarith
    have h4 : 2 * c * (4 * √2) = 32 := by simp only [c]; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith
  have hlo : -(4 * √2) ≤ crossForm K g₀ H₀ + crossForm K g₁ H₁ := by
    have s0 := hpsd (c • g₀ + H₀)
    have s1 := hpsd (c • g₁ + H₁)
    simp only [crossForm_add_left, crossForm_add_right, crossForm_smul_left, crossForm_smul_right] at s0 s1
    rw [crossForm_symm K hsym H₀ g₀] at s0
    rw [crossForm_symm K hsym H₁ g₁] at s1
    have e0 : c * (c * crossForm K g₀ g₀) = 8 * crossForm K g₀ g₀ := by rw [← mul_assoc, hc2]
    have e1 : c * (c * crossForm K g₁ g₁) = 8 * crossForm K g₁ g₁ := by rw [← mul_assoc, hc2]
    have hkey : -(32 : ℝ) ≤ 2 * c * (crossForm K g₀ H₀ + crossForm K g₁ H₁) := by linarith
    have h4 : 2 * c * (4 * √2) = 32 := by simp only [c]; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith
  rw [← hS_eq, abs_le]; exact ⟨hlo, hup⟩

/-- **Symmetric pair condition collapse (`|S₃| ≤ 4`):**
Adding the symmetric pair condition `⟨h₀₁, h₁₀⟩ = ⟨h₀₀, h₁₁⟩` on the 2-party block
collapses the `3W-CutDNN` Svetlichny ceiling from `4√2` straight down to `4`.
Note: this is **not** inter-lab commutation of `B` and `C` — at the quantum `4√2` optimum
on GHZ, `⟨h₀₁, h₁₀⟩ = +1` while `⟨h₀₀, h₁₁⟩ = -1`, because `C₀` and `C₁` do not commute
with each other even though `B` and `C` commute across labs. -/
theorem cut_rp_pair_sym_svetlichny_le_four (K : τ → τ → ℝ) (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ v : τ → ℝ, 0 ≤ crossForm K v v)
    (g₀ g₁ h₀₀ h₀₁ h₁₀ h₁₁ : τ → ℝ)
    (hg₀ : crossForm K g₀ g₀ ≤ 1) (hg₁ : crossForm K g₁ g₁ ≤ 1)
    (hh₀₀ : crossForm K h₀₀ h₀₀ ≤ 1) (hh₀₁ : crossForm K h₀₁ h₀₁ ≤ 1)
    (hh₁₀ : crossForm K h₁₀ h₁₀ ≤ 1) (hh₁₁ : crossForm K h₁₁ h₁₁ ≤ 1)
    (hpair : crossForm K h₀₁ h₁₀ = crossForm K h₀₀ h₁₁) :
    |crossForm K g₀ h₀₀ + crossForm K g₀ h₀₁ + crossForm K g₀ h₁₀ - crossForm K g₀ h₁₁
      + crossForm K g₁ h₀₀ - crossForm K g₁ h₀₁ - crossForm K g₁ h₁₀ - crossForm K g₁ h₁₁| ≤ 4 := by
  set H₀ := h₀₀ + h₀₁ + h₁₀ - h₁₁
  set H₁ := h₀₀ - h₀₁ - h₁₀ - h₁₁
  have hH_bound : crossForm K H₀ H₀ + crossForm K H₁ H₁ ≤ 8 := by
    rw [svetlichny_parallelogram K hsym h₀₀ h₀₁ h₁₀ h₁₁]
    simp only [crossForm_add_left, crossForm_add_right, crossForm_sub_left, crossForm_sub_right]
    rw [crossForm_symm K hsym h₁₁ h₀₀, crossForm_symm K hsym h₁₀ h₀₁, hpair]
    linarith
  have hS_eq : crossForm K g₀ H₀ + crossForm K g₁ H₁ =
      crossForm K g₀ h₀₀ + crossForm K g₀ h₀₁ + crossForm K g₀ h₁₀ - crossForm K g₀ h₁₁
      + crossForm K g₁ h₀₀ - crossForm K g₁ h₀₁ - crossForm K g₁ h₁₀ - crossForm K g₁ h₁₁ := by
    simp only [H₀, H₁, crossForm_add_right, crossForm_sub_right]; ring
  have hup : crossForm K g₀ H₀ + crossForm K g₁ H₁ ≤ 4 := by
    have s0 := hpsd ((2 : ℝ) • g₀ - H₀)
    have s1 := hpsd ((2 : ℝ) • g₁ - H₁)
    simp only [crossForm_sub_left, crossForm_sub_right, crossForm_smul_left, crossForm_smul_right] at s0 s1
    rw [crossForm_symm K hsym H₀ g₀] at s0
    rw [crossForm_symm K hsym H₁ g₁] at s1
    linarith
  have hlo : -4 ≤ crossForm K g₀ H₀ + crossForm K g₁ H₁ := by
    have s0 := hpsd ((2 : ℝ) • g₀ + H₀)
    have s1 := hpsd ((2 : ℝ) • g₁ + H₁)
    simp only [crossForm_add_left, crossForm_add_right, crossForm_smul_left, crossForm_smul_right] at s0 s1
    rw [crossForm_symm K hsym H₀ g₀] at s0
    rw [crossForm_symm K hsym H₁ g₁] at s1
    linarith
  rw [← hS_eq, abs_le]; exact ⟨hlo, hup⟩

end CutReflectionPositivity

-- ============================================================================
-- Part 3: End-to-end physical 3-party 1-vs-2 cut reflection-positive law
-- ============================================================================

section PhysicalCutRP

variable {σ : Type*} [Fintype σ]

/-- Embed a single-lab weight `f : σ → ℝ` on the left side of the 1-vs-2 cut `σ ⊕ (σ × σ)`. -/
def embedOne (f : σ → ℝ) : σ ⊕ (σ × σ) → ℝ
  | Sum.inl u => f u
  | Sum.inr _ => 0

/-- Embed a product two-lab weight `(v, w) ↦ f v * g w` on the right side of the cut `σ ⊕ (σ × σ)`. -/
def embedTwo (f g : σ → ℝ) : σ ⊕ (σ × σ) → ℝ
  | Sum.inl _ => 0
  | Sum.inr p => f p.1 * g p.2

/-- Physical 3-party `3W-CutDNN` correlator `E(x, y, z)` across the `A | BC` cut. -/
def cutCorrelator (K : (σ ⊕ (σ × σ)) → (σ ⊕ (σ × σ)) → ℝ)
    (M_pos M_neg : Fin 2 → σ → ℝ) (x y z : Fin 2) : ℝ :=
  crossForm K (embedOne (M_pos x - M_neg x)) (embedTwo (M_pos y - M_neg y) (M_pos z - M_neg z))

omit [Fintype σ] in
lemma embedOne_abs_le (M_pos M_neg : Fin 2 → σ → ℝ)
    (hMp : ∀ x u, 0 ≤ M_pos x u) (hMn : ∀ x u, 0 ≤ M_neg x u) (x : Fin 2) (s : σ ⊕ (σ × σ)) :
    |embedOne (M_pos x - M_neg x) s| ≤ embedOne (M_pos x + M_neg x) s := by
  cases s with
  | inl u =>
    simp only [embedOne, Pi.sub_apply, Pi.add_apply]
    rw [abs_le]; constructor <;> linarith [hMp x u, hMn x u]
  | inr p => simp [embedOne]

omit [Fintype σ] in
lemma embedTwo_abs_le (M_pos M_neg : Fin 2 → σ → ℝ)
    (hMp : ∀ x u, 0 ≤ M_pos x u) (hMn : ∀ x u, 0 ≤ M_neg x u) (y z : Fin 2) (s : σ ⊕ (σ × σ)) :
    |embedTwo (M_pos y - M_neg y) (M_pos z - M_neg z) s| ≤
      embedTwo (M_pos y + M_neg y) (M_pos z + M_neg z) s := by
  cases s with
  | inl u => simp [embedTwo]
  | inr p =>
    simp only [embedTwo, Pi.sub_apply, Pi.add_apply, abs_mul]
    have hy : |M_pos y p.1 - M_neg y p.1| ≤ M_pos y p.1 + M_neg y p.1 := by
      rw [abs_le]; constructor <;> linarith [hMp y p.1, hMn y p.1]
    have hz : |M_pos z p.2 - M_neg z p.2| ≤ M_pos z p.2 + M_neg z p.2 := by
      rw [abs_le]; constructor <;> linarith [hMp z p.2, hMn z p.2]
    exact mul_le_mul hy hz (abs_nonneg _) (add_nonneg (hMp y p.1) (hMn y p.1))

/-- **End-to-end physical `3W-CutDNN` Mermin ceiling (`|M₃| ≤ 4`):**
For any symmetric, entrywise non-negative, PSD extended 1-vs-2 crossing kernel `K` on `σ ⊕ (σ × σ)`,
any non-negative lab weights `M_pos, M_neg`, and flat self-normalisers `Z^{(1,1)} = 1`,
`Z^{(2,2)} = 1`, the Mermin value obeys `|M₃| ≤ 4`. -/
theorem cut_rp_product_mermin_le_four (K : (σ ⊕ (σ × σ)) → (σ ⊕ (σ × σ)) → ℝ)
    (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ v, 0 ≤ crossForm K v v)
    (hnn : ∀ i j, 0 ≤ K i j)
    (M_pos M_neg : Fin 2 → σ → ℝ)
    (hMp : ∀ x u, 0 ≤ M_pos x u) (hMn : ∀ x u, 0 ≤ M_neg x u)
    (hZ1 : ∀ x, crossForm K (embedOne (M_pos x + M_neg x)) (embedOne (M_pos x + M_neg x)) = 1)
    (hZ2 : ∀ y z, crossForm K (embedTwo (M_pos y + M_neg y) (M_pos z + M_neg z))
        (embedTwo (M_pos y + M_neg y) (M_pos z + M_neg z)) = 1) :
    |cutCorrelator K M_pos M_neg 0 0 0 - cutCorrelator K M_pos M_neg 0 1 1
      - cutCorrelator K M_pos M_neg 1 0 1 - cutCorrelator K M_pos M_neg 1 1 0| ≤ 4 := by
  have hg : ∀ x, crossForm K (embedOne (M_pos x - M_neg x)) (embedOne (M_pos x - M_neg x)) ≤ 1 :=
    fun x => (crossForm_le_of_abs_le K hnn _ _ (embedOne_abs_le M_pos M_neg hMp hMn x)).trans (hZ1 x).le
  have hh : ∀ y z, crossForm K (embedTwo (M_pos y - M_neg y) (M_pos z - M_neg z))
      (embedTwo (M_pos y - M_neg y) (M_pos z - M_neg z)) ≤ 1 :=
    fun y z => (crossForm_le_of_abs_le K hnn _ _ (embedTwo_abs_le M_pos M_neg hMp hMn y z)).trans (hZ2 y z).le
  exact cut_rp_mermin_le_four K hsym hpsd _ _ _ _ _ _
    (hg 0) (hg 1) (hh 0 0) (hh 0 1) (hh 1 0) (hh 1 1)

/-- **End-to-end physical `3W-CutDNN` Svetlichny ceiling (`|S₃| ≤ 4√2`):**
Under the same 1-vs-2 cut reflection-positivity hypotheses (requiring no `F₀ = F₁` assumption),
the Svetlichny value obeys `|S₃| ≤ 4√2`. -/
theorem cut_rp_product_svetlichny_le_four_sqrt2 (K : (σ ⊕ (σ × σ)) → (σ ⊕ (σ × σ)) → ℝ)
    (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ v, 0 ≤ crossForm K v v)
    (hnn : ∀ i j, 0 ≤ K i j)
    (M_pos M_neg : Fin 2 → σ → ℝ)
    (hMp : ∀ x u, 0 ≤ M_pos x u) (hMn : ∀ x u, 0 ≤ M_neg x u)
    (hZ1 : ∀ x, crossForm K (embedOne (M_pos x + M_neg x)) (embedOne (M_pos x + M_neg x)) = 1)
    (hZ2 : ∀ y z, crossForm K (embedTwo (M_pos y + M_neg y) (M_pos z + M_neg z))
        (embedTwo (M_pos y + M_neg y) (M_pos z + M_neg z)) = 1) :
    |cutCorrelator K M_pos M_neg 0 0 0 + cutCorrelator K M_pos M_neg 0 0 1
      + cutCorrelator K M_pos M_neg 0 1 0 - cutCorrelator K M_pos M_neg 0 1 1
      + cutCorrelator K M_pos M_neg 1 0 0 - cutCorrelator K M_pos M_neg 1 0 1
      - cutCorrelator K M_pos M_neg 1 1 0 - cutCorrelator K M_pos M_neg 1 1 1| ≤ 4 * √2 := by
  have hg : ∀ x, crossForm K (embedOne (M_pos x - M_neg x)) (embedOne (M_pos x - M_neg x)) ≤ 1 :=
    fun x => (crossForm_le_of_abs_le K hnn _ _ (embedOne_abs_le M_pos M_neg hMp hMn x)).trans (hZ1 x).le
  have hh : ∀ y z, crossForm K (embedTwo (M_pos y - M_neg y) (M_pos z - M_neg z))
      (embedTwo (M_pos y - M_neg y) (M_pos z - M_neg z)) ≤ 1 :=
    fun y z => (crossForm_le_of_abs_le K hnn _ _ (embedTwo_abs_le M_pos M_neg hMp hMn y z)).trans (hZ2 y z).le
  exact cut_rp_svetlichny_le_four_sqrt2 K hsym hpsd _ _ _ _ _ _
    (hg 0) (hg 1) (hh 0 0) (hh 0 1) (hh 1 0) (hh 1 1)

end PhysicalCutRP

end CorrelationBudget
