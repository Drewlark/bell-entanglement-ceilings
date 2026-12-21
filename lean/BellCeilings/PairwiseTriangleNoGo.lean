/-
Copyright (c) 2026. Released under the MIT license.

# Pairwise Reflection-Positive Triangle No-Go for 3-Party Mermin and Svetlichny Inequalities

For two parties (CHSH), replacing a completely positive crossing kernel `K` by a reflection-positive
(symmetric, positive semidefinite, not completely positive) kernel jumps the flat-frequency ceiling
from Bell's limit `2` to Tsirelson's bound `2√2` (`ReflectionPositivity.lean`).

For three parties coupled **pairwise** around a triangle with identical lab readings, the same
reflection-positive crossing stays pinned to the classical local limits `|M₃| ≤ 2` (Mermin) and
`|S₃| ≤ 4` (Svetlichny):

* `mermin_trace_sos_identity`: exact non-commutative matrix trace identity with integer coefficients:
  `8 * (2 tr(F³) - tr(G₀³) + 3 tr(G₀ G₁²)) = 3 tr((F+G₁)(F-G₀-2G₁)²) + 3 tr((F-G₁)(F-G₀+2G₁)²) + 2 tr(F(F+G₀)²) + 8 tr((F-G₀)(F+G₀)²)`.
* `posSemidef_eq_of_flat_cubic_trace`: if `F₀, F₁` are symmetric PSD matrices with equal cubic
  traces `tr(F_x F_y F_z) = Z`, then `tr((F₀ + F₁)(F₀ - F₁)²) = 0` forces `F₀ = F₁`.
* `psd_flat_triangle_mermin_le_two`, `psd_flat_triangle_svetlichny_le_four`: for any symmetric
  matrix triangle `W(i, j, k) = tr(Aᵢ Aⱼ Aₖ)` with PSD setting sums `Fₓ = Aₓ,+ + Aₓ,- ⪰ 0` and
  `-Fₓ ⪯ Gₓ ⪯ Fₓ`, flat setting frequencies force `|M₃| ≤ 2` and `|S₃| ≤ 4`.
* `pairwise_rp_triangle_mermin_le_two`, `pairwise_rp_triangle_svetlichny_le_four`: **end-to-end**
  from any finite boundary space `σ`, any symmetric PSD crossing kernel `K : Matrix σ σ ℝ` (even
  not completely positive, such as the rank-3 rotor `1 + cos Δ`), and any non-negative lab weights
  `M_pos, M_neg`: flat frequencies on `triForm K Fₓ Fᵧ F_z = ∑ u v w, Fₓ u Fᵧ v F_z w K u v K v w K w u`
  force `|M₃| ≤ 2` and `|S₃| ≤ 4`.
* `three_way_cp_cubic_identity`, `three_way_cp_mermin_le_two`, `three_way_cp_svetlichny_le_four`:
  for symmetric 3-way completely positive laws `W = ∑ r, (M t_r)⊗³`, exact cubic identity
  `∑ r, (f₀ r + f₁ r) (f₀ r - f₁ r)² = Z₀₀₀ - Z₀₀₁ - Z₀₁₁ + Z₁₁₁` (giving both the near-flat `ΔZ`
  bound and the flat-`Z` local ceilings `|M₃| ≤ 2`, `|S₃| ≤ 4`).
-/
import Mathlib

namespace CorrelationBudget

open Matrix Finset

section PairwiseTriangleNoGo

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- Real symmetric matrix helper: `A.IsHermitian` means `Aᵀ = A`. -/
lemma transpose_eq_of_isHermitian {A : Matrix n n ℝ} (hA : A.IsHermitian) : Aᵀ = A := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA

omit [DecidableEq n] in
/-- For any real matrix `B`, `(Bᵀ * B).trace = ∑ i, ∑ j, (B j i)^2`. -/
lemma trace_transpose_mul_self (B : Matrix n n ℝ) :
    (Bᵀ * B).trace = ∑ i, ∑ j, (B j i) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

omit [DecidableEq n] in
/-- If `Bᵀ * B` has trace zero, then `B = 0`. -/
lemma eq_zero_of_trace_transpose_mul_self_eq_zero {B : Matrix n n ℝ}
    (h : (Bᵀ * B).trace = 0) : B = 0 := by
  rw [trace_transpose_mul_self] at h
  have h1 : ∀ i ∈ (Finset.univ : Finset n), ∑ j, (B j i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg (B j i)).mp h
  ext j i
  have h2 : ∀ k ∈ (Finset.univ : Finset n), (B k i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (B k i)).mp (h1 i (Finset.mem_univ i))
  exact sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j))

/-- Spectral square root `U * diag(√λ) * Uᵀ` of a real symmetric PSD matrix `P`. -/
noncomputable def psdSqrt {P : Matrix n n ℝ} (hP : P.PosSemidef) : Matrix n n ℝ :=
  hP.isHermitian.eigenvectorUnitary.1 *
    Matrix.diagonal (fun i => Real.sqrt (hP.isHermitian.eigenvalues i)) *
    star hP.isHermitian.eigenvectorUnitary.1

lemma psdSqrt_transpose {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    (psdSqrt hP)ᵀ = psdSqrt hP := by
  unfold psdSqrt
  set U : Matrix n n ℝ := hP.isHermitian.eigenvectorUnitary.1
  have hstar : star U = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  rw [hstar, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

lemma psdSqrt_conjTranspose {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    (psdSqrt hP)ᴴ = psdSqrt hP := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact psdSqrt_transpose hP

lemma psdSqrt_mul_self {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    psdSqrt hP * psdSqrt hP = P := by
  unfold psdSqrt
  set U : Matrix n n ℝ := hP.isHermitian.eigenvectorUnitary.1
  have hUU : star U * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hP.isHermitian.eigenvectorUnitary.2
  have hdiag : Matrix.diagonal (fun i => Real.sqrt (hP.isHermitian.eigenvalues i)) *
      Matrix.diagonal (fun i => Real.sqrt (hP.isHermitian.eigenvalues i)) =
      Matrix.diagonal hP.isHermitian.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    exact Real.mul_self_sqrt (hP.eigenvalues_nonneg i)
  have hspec : U * Matrix.diagonal hP.isHermitian.eigenvalues * star U = P := by
    have h := hP.isHermitian.spectral_theorem
    simpa [U, RCLike.ofReal_real_eq_id, Function.comp_id] using h.symm
  calc (U * Matrix.diagonal (fun i => Real.sqrt (hP.isHermitian.eigenvalues i)) * star U) *
        (U * Matrix.diagonal (fun i => Real.sqrt (hP.isHermitian.eigenvalues i)) * star U)
      = U * Matrix.diagonal (fun i => Real.sqrt (hP.isHermitian.eigenvalues i)) *
          (star U * U) * Matrix.diagonal (fun i => Real.sqrt (hP.isHermitian.eigenvalues i)) *
          star U := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => Real.sqrt (hP.isHermitian.eigenvalues i)) *
          Matrix.diagonal (fun i => Real.sqrt (hP.isHermitian.eigenvalues i))) * star U := by
          rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal hP.isHermitian.eigenvalues * star U := by rw [hdiag]
    _ = P := hspec

/-- For any symmetric PSD matrix `P` and symmetric matrix `S`, `(P * S * S).trace ≥ 0`. -/
lemma trace_posSemidef_mul_sq_nonneg {P S : Matrix n n ℝ}
    (hP : P.PosSemidef) (hS : Sᵀ = S) : 0 ≤ (P * S * S).trace := by
  let R := psdSqrt hP
  have hR_sym : Rᵀ = R := psdSqrt_transpose hP
  have hRR : R * R = P := psdSqrt_mul_self hP
  have hcyc : (P * S * S).trace = ((R * S)ᵀ * (R * S)).trace := by
    calc (P * S * S).trace
        = ((R * R) * S * S).trace := by rw [hRR]
      _ = (R * (R * S * S)).trace := by simp only [Matrix.mul_assoc]
      _ = ((R * S * S) * R).trace := Matrix.trace_mul_comm _ _
      _ = ((R * S) * (S * R)).trace := by simp only [Matrix.mul_assoc]
      _ = ((S * R) * (R * S)).trace := Matrix.trace_mul_comm _ _
      _ = ((R * S)ᵀ * (R * S)).trace := by rw [Matrix.transpose_mul, hS, hR_sym]
  rw [hcyc, trace_transpose_mul_self]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

/-- If `P` is symmetric PSD, `S` is symmetric, and `(P * S * S).trace = 0`, then `P * S = 0`. -/
lemma posSemidef_mul_eq_zero_of_trace_mul_sq_eq_zero {P S : Matrix n n ℝ}
    (hP : P.PosSemidef) (hS : Sᵀ = S) (h0 : (P * S * S).trace = 0) : P * S = 0 := by
  let R := psdSqrt hP
  have hR_sym : Rᵀ = R := psdSqrt_transpose hP
  have hRR : R * R = P := psdSqrt_mul_self hP
  have hcyc : (P * S * S).trace = ((R * S)ᵀ * (R * S)).trace := by
    calc (P * S * S).trace
        = ((R * R) * S * S).trace := by rw [hRR]
      _ = (R * (R * S * S)).trace := by simp only [Matrix.mul_assoc]
      _ = ((R * S * S) * R).trace := Matrix.trace_mul_comm _ _
      _ = ((R * S) * (S * R)).trace := by simp only [Matrix.mul_assoc]
      _ = ((S * R) * (R * S)).trace := Matrix.trace_mul_comm _ _
      _ = ((R * S)ᵀ * (R * S)).trace := by rw [Matrix.transpose_mul, hS, hR_sym]
  rw [hcyc] at h0
  have hRS : R * S = 0 := eq_zero_of_trace_transpose_mul_self_eq_zero h0
  calc P * S = (R * R) * S := by rw [hRR]
    _ = R * (R * S) := Matrix.mul_assoc _ _ _
    _ = R * 0 := by rw [hRS]
    _ = 0 := Matrix.mul_zero _

omit [DecidableEq n] in
/-- Exact non-commutative cubic trace identity for any two matrices `F₀, F₁`:
`tr((F₀ + F₁)(F₀ - F₁)²) = tr(F₀³) - tr(F₀² F₁) - tr(F₀ F₁²) + tr(F₁³)`. -/
lemma cubic_flat_trace_identity (F₀ F₁ : Matrix n n ℝ) :
    ((F₀ + F₁) * (F₀ - F₁) * (F₀ - F₁)).trace =
      (F₀ * F₀ * F₀).trace - (F₀ * F₀ * F₁).trace - (F₀ * F₁ * F₁).trace + (F₁ * F₁ * F₁).trace := by
  have c1 : (F₀ * F₁ * F₀).trace = (F₀ * F₀ * F₁).trace := Matrix.trace_mul_cycle F₀ F₁ F₀
  have c2 : (F₁ * F₀ * F₀).trace = (F₀ * F₀ * F₁).trace := (Matrix.trace_mul_cycle F₀ F₀ F₁).symm
  have c3 : (F₁ * F₀ * F₁).trace = (F₀ * F₁ * F₁).trace := (Matrix.trace_mul_cycle F₀ F₁ F₁).symm
  have c4 : (F₁ * F₁ * F₀).trace = (F₀ * F₁ * F₁).trace := Matrix.trace_mul_cycle F₁ F₁ F₀
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub]
  linarith

/-- **Flatness rigidity for PSD matrices:** if `F₀, F₁` are symmetric PSD and their four cubic
traces `tr(F_x F_y F_z)` are equal, then `F₀ = F₁`. -/
theorem posSemidef_eq_of_flat_cubic_trace {F₀ F₁ : Matrix n n ℝ}
    (h0 : F₀.PosSemidef) (h1 : F₁.PosSemidef) (Z : ℝ)
    (h000 : (F₀ * F₀ * F₀).trace = Z) (h001 : (F₀ * F₀ * F₁).trace = Z)
    (h011 : (F₀ * F₁ * F₁).trace = Z) (h111 : (F₁ * F₁ * F₁).trace = Z) :
    F₀ = F₁ := by
  set S := F₀ - F₁
  have hF0_sym : F₀ᵀ = F₀ := transpose_eq_of_isHermitian h0.isHermitian
  have hF1_sym : F₁ᵀ = F₁ := transpose_eq_of_isHermitian h1.isHermitian
  have hS_sym : Sᵀ = S := by simp [S, hF0_sym, hF1_sym]
  have hsum : ((F₀ + F₁) * S * S).trace = 0 := by
    rw [cubic_flat_trace_identity F₀ F₁, h000, h001, h011, h111]; ring
  have hsplit : ((F₀ + F₁) * S * S).trace = (F₀ * S * S).trace + (F₁ * S * S).trace := by
    simp only [Matrix.add_mul, Matrix.trace_add]
  have hn0 : 0 ≤ (F₀ * S * S).trace := trace_posSemidef_mul_sq_nonneg h0 hS_sym
  have hn1 : 0 ≤ (F₁ * S * S).trace := trace_posSemidef_mul_sq_nonneg h1 hS_sym
  have hz0 : (F₀ * S * S).trace = 0 := by linarith
  have hz1 : (F₁ * S * S).trace = 0 := by linarith
  have hF0S : F₀ * S = 0 := posSemidef_mul_eq_zero_of_trace_mul_sq_eq_zero h0 hS_sym hz0
  have hF1S : F₁ * S = 0 := posSemidef_mul_eq_zero_of_trace_mul_sq_eq_zero h1 hS_sym hz1
  have hSS : Sᵀ * S = 0 := by
    rw [hS_sym]
    calc S * S = (F₀ - F₁) * S := rfl
      _ = F₀ * S - F₁ * S := Matrix.sub_mul _ _ _
      _ = 0 - 0 := by rw [hF0S, hF1S]
      _ = 0 := sub_self _
  have hS0 : S = 0 := eq_zero_of_trace_transpose_mul_self_eq_zero (by rw [hSS, Matrix.trace_zero])
  exact sub_eq_zero.mp hS0

omit [DecidableEq n] in
/-- **Exact non-commutative Mermin sum-of-squares trace identity** (valid for arbitrary matrices
`F, G₀, G₁`, using only cyclicity of trace):
`8 * (2 tr(F³) - tr(G₀³) + 3 tr(G₀ G₁²)) = 3 tr((F+G₁)(F-G₀-2G₁)²) + 3 tr((F-G₁)(F-G₀+2G₁)²) + 2 tr(F(F+G₀)²) + 8 tr((F-G₀)(F+G₀)²)`. -/
theorem mermin_trace_sos_identity (F G₀ G₁ : Matrix n n ℝ) :
    8 * (2 * (F * F * F).trace - (G₀ * G₀ * G₀).trace + 3 * (G₀ * G₁ * G₁).trace) =
      3 * ((F + G₁) * (F - G₀ - (2 : ℝ) • G₁) * (F - G₀ - (2 : ℝ) • G₁)).trace +
      3 * ((F - G₁) * (F - G₀ + (2 : ℝ) • G₁) * (F - G₀ + (2 : ℝ) • G₁)).trace +
      2 * (F * (F + G₀) * (F + G₀)).trace +
      8 * ((F - G₀) * (F + G₀) * (F + G₀)).trace := by
  have c_FG0F : (F * G₀ * F).trace = (F * F * G₀).trace := Matrix.trace_mul_cycle F G₀ F
  have c_G0FF : (G₀ * F * F).trace = (F * F * G₀).trace := (Matrix.trace_mul_cycle F F G₀).symm
  have c_G0FG0 : (G₀ * F * G₀).trace = (F * G₀ * G₀).trace := (Matrix.trace_mul_cycle F G₀ G₀).symm
  have c_G0G0F : (G₀ * G₀ * F).trace = (F * G₀ * G₀).trace := Matrix.trace_mul_cycle G₀ G₀ F
  have c_G1FG1 : (G₁ * F * G₁).trace = (F * G₁ * G₁).trace := (Matrix.trace_mul_cycle F G₁ G₁).symm
  have c_G1G1F : (G₁ * G₁ * F).trace = (F * G₁ * G₁).trace := Matrix.trace_mul_cycle G₁ G₁ F
  have c_G1G0G1 : (G₁ * G₀ * G₁).trace = (G₀ * G₁ * G₁).trace := (Matrix.trace_mul_cycle G₀ G₁ G₁).symm
  have c_G1G1G0 : (G₁ * G₁ * G₀).trace = (G₀ * G₁ * G₁).trace := Matrix.trace_mul_cycle G₁ G₁ G₀
  have c_FG1F : (F * G₁ * F).trace = (F * F * G₁).trace := Matrix.trace_mul_cycle F G₁ F
  have c_G1FF : (G₁ * F * F).trace = (F * F * G₁).trace := (Matrix.trace_mul_cycle F F G₁).symm
  have c_G0G1G0 : (G₀ * G₁ * G₀).trace = (G₀ * G₀ * G₁).trace := Matrix.trace_mul_cycle G₀ G₁ G₀
  have c_G1G0G0 : (G₁ * G₀ * G₀).trace = (G₀ * G₀ * G₁).trace := (Matrix.trace_mul_cycle G₀ G₀ G₁).symm
  have c_G0FG1 : (G₀ * F * G₁).trace = (G₁ * G₀ * F).trace := Matrix.trace_mul_cycle G₀ F G₁
  have c_FG1G0 : (F * G₁ * G₀).trace = (G₀ * F * G₁).trace := Matrix.trace_mul_cycle F G₁ G₀
  have c_G1FG0 : (G₁ * F * G₀).trace = (G₀ * G₁ * F).trace := Matrix.trace_mul_cycle G₁ F G₀
  have c_FG0G1 : (F * G₀ * G₁).trace = (G₁ * F * G₀).trace := Matrix.trace_mul_cycle F G₀ G₁
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul]
  linarith

/-- **One-sided Mermin bound for symmetric PSD trace models:**
if `F ⪰ 0` and `-F ⪯ G₀, G₁ ⪯ F`, then `tr(G₀³) - 3 tr(G₀ G₁²) ≤ 2 tr(F³)`. -/
theorem psd_triangle_mermin_upper {F G₀ G₁ : Matrix n n ℝ}
    (hF : F.PosSemidef)
    (hG₀p : (F + G₀).PosSemidef) (hG₀m : (F - G₀).PosSemidef)
    (hG₁p : (F + G₁).PosSemidef) (hG₁m : (F - G₁).PosSemidef) :
    (G₀ * G₀ * G₀).trace - 3 * (G₀ * G₁ * G₁).trace ≤ 2 * (F * F * F).trace := by
  have hF_sym : Fᵀ = F := transpose_eq_of_isHermitian hF.isHermitian
  have hG0_sym : G₀ᵀ = G₀ := by
    have h := transpose_eq_of_isHermitian hG₀p.isHermitian
    rw [Matrix.transpose_add, hF_sym] at h
    exact add_left_cancel h
  have hG1_sym : G₁ᵀ = G₁ := by
    have h := transpose_eq_of_isHermitian hG₁p.isHermitian
    rw [Matrix.transpose_add, hF_sym] at h
    exact add_left_cancel h
  have hS1 : (F - G₀ - (2 : ℝ) • G₁)ᵀ = F - G₀ - (2 : ℝ) • G₁ := by
    simp [Matrix.transpose_sub, Matrix.transpose_smul, hF_sym, hG0_sym, hG1_sym]
  have hS2 : (F - G₀ + (2 : ℝ) • G₁)ᵀ = F - G₀ + (2 : ℝ) • G₁ := by
    simp [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul, hF_sym, hG0_sym, hG1_sym]
  have hS3 : (F + G₀)ᵀ = F + G₀ := by simp [hF_sym, hG0_sym]
  have t1 := trace_posSemidef_mul_sq_nonneg hG₁p hS1
  have t2 := trace_posSemidef_mul_sq_nonneg hG₁m hS2
  have t3 := trace_posSemidef_mul_sq_nonneg hF hS3
  have t4 := trace_posSemidef_mul_sq_nonneg hG₀m hS3
  have hid := mermin_trace_sos_identity F G₀ G₁
  linarith

/-- **Absolute Mermin bound (`|M₃| ≤ 2`):**
if `F ⪰ 0` and `-F ⪯ G₀, G₁ ⪯ F`, then `|tr(G₀³) - 3 tr(G₀ G₁²)| ≤ 2 tr(F³)`. -/
theorem psd_triangle_mermin_le_two {F G₀ G₁ : Matrix n n ℝ}
    (hF : F.PosSemidef)
    (hG₀p : (F + G₀).PosSemidef) (hG₀m : (F - G₀).PosSemidef)
    (hG₁p : (F + G₁).PosSemidef) (hG₁m : (F - G₁).PosSemidef) :
    |(G₀ * G₀ * G₀).trace - 3 * (G₀ * G₁ * G₁).trace| ≤ 2 * (F * F * F).trace := by
  rw [abs_le]
  constructor
  · have hneg := psd_triangle_mermin_upper hF
      (by simpa [sub_eq_add_neg] using hG₀m)
      (by simpa [sub_neg_eq_add] using hG₀p)
      hG₁p hG₁m
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.trace_neg] at hneg
    linarith
  · exact psd_triangle_mermin_upper hF hG₀p hG₀m hG₁p hG₁m

/-- **Absolute Svetlichny bound (`|S₃| ≤ 4`):**
if `F ⪰ 0` and `-F ⪯ G₀, G₁ ⪯ F`, then
`|tr(G₀³) + 3 tr(G₀² G₁) - 3 tr(G₀ G₁²) - tr(G₁³)| ≤ 4 tr(F³)`. -/
theorem psd_triangle_svetlichny_le_four {F G₀ G₁ : Matrix n n ℝ}
    (hF : F.PosSemidef)
    (hG₀p : (F + G₀).PosSemidef) (hG₀m : (F - G₀).PosSemidef)
    (hG₁p : (F + G₁).PosSemidef) (hG₁m : (F - G₁).PosSemidef) :
    |(G₀ * G₀ * G₀).trace + 3 * (G₀ * G₀ * G₁).trace
      - 3 * (G₀ * G₁ * G₁).trace - (G₁ * G₁ * G₁).trace| ≤ 4 * (F * F * F).trace := by
  have h1 := psd_triangle_mermin_le_two hF hG₀p hG₀m hG₁p hG₁m
  have h2 := psd_triangle_mermin_le_two hF hG₁p hG₁m hG₀p hG₀m
  have hcyc : (G₁ * G₀ * G₀).trace = (G₀ * G₀ * G₁).trace := (Matrix.trace_mul_cycle G₀ G₀ G₁).symm
  rw [hcyc] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- **Flat-frequency Mermin ceiling for lab-symmetric PSD matrix triangles:**
if `F₀, F₁ ⪰ 0`, `-Fₓ ⪯ Gₓ ⪯ Fₓ`, and all cubic traces `tr(F_x F_y F_z)` equal `Z > 0`,
then `|(tr(G₀³) - 3 tr(G₀ G₁²)) / Z| ≤ 2`. -/
theorem psd_flat_triangle_mermin_le_two {F₀ F₁ G₀ G₁ : Matrix n n ℝ} {Z : ℝ} (hZ : 0 < Z)
    (hF₀ : F₀.PosSemidef) (hF₁ : F₁.PosSemidef)
    (hG₀p : (F₀ + G₀).PosSemidef) (hG₀m : (F₀ - G₀).PosSemidef)
    (hG₁p : (F₁ + G₁).PosSemidef) (hG₁m : (F₁ - G₁).PosSemidef)
    (h000 : (F₀ * F₀ * F₀).trace = Z) (h001 : (F₀ * F₀ * F₁).trace = Z)
    (h011 : (F₀ * F₁ * F₁).trace = Z) (h111 : (F₁ * F₁ * F₁).trace = Z) :
    |((G₀ * G₀ * G₀).trace - 3 * (G₀ * G₁ * G₁).trace) / Z| ≤ 2 := by
  have hEq : F₀ = F₁ := posSemidef_eq_of_flat_cubic_trace hF₀ hF₁ Z h000 h001 h011 h111
  subst hEq
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  have h := psd_triangle_mermin_le_two hF₀ hG₀p hG₀m hG₁p hG₁m
  linarith

/-- **Flat-frequency Svetlichny ceiling for lab-symmetric PSD matrix triangles (`|S₃| ≤ 4`).** -/
theorem psd_flat_triangle_svetlichny_le_four {F₀ F₁ G₀ G₁ : Matrix n n ℝ} {Z : ℝ} (hZ : 0 < Z)
    (hF₀ : F₀.PosSemidef) (hF₁ : F₁.PosSemidef)
    (hG₀p : (F₀ + G₀).PosSemidef) (hG₀m : (F₀ - G₀).PosSemidef)
    (hG₁p : (F₁ + G₁).PosSemidef) (hG₁m : (F₁ - G₁).PosSemidef)
    (h000 : (F₀ * F₀ * F₀).trace = Z) (h001 : (F₀ * F₀ * F₁).trace = Z)
    (h011 : (F₀ * F₁ * F₁).trace = Z) (h111 : (F₁ * F₁ * F₁).trace = Z) :
    |((G₀ * G₀ * G₀).trace + 3 * (G₀ * G₀ * G₁).trace
      - 3 * (G₀ * G₁ * G₁).trace - (G₁ * G₁ * G₁).trace) / Z| ≤ 4 := by
  have hEq : F₀ = F₁ := posSemidef_eq_of_flat_cubic_trace hF₀ hF₁ Z h000 h001 h011 h111
  subst hEq
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  have h := psd_triangle_svetlichny_le_four hF₀ hG₀p hG₀m hG₁p hG₁m
  linarith

-- ============================================================================
-- End-to-end physical pairwise reflection-positive triangle law
-- ============================================================================

/-- Pairwise triangle contraction for three boundary weights `f, g, h` coupled by `K`:
`triForm K f g h = ∑ u v w, f u * g v * h w * K u v * K v w * K w u`. -/
def triForm (K : Matrix n n ℝ) (f g h : n → ℝ) : ℝ :=
  ∑ u, ∑ v, ∑ w, f u * g v * h w * K u v * K v w * K w u

/-- Matrix representation: `triForm K f g h = tr((diag(f) * K) * (diag(g) * K) * (diag(h) * K))`. -/
lemma triForm_eq_trace_diag (K : Matrix n n ℝ) (f g h : n → ℝ) :
    triForm K f g h =
      ((Matrix.diagonal f * K) * (Matrix.diagonal g * K) * (Matrix.diagonal h * K)).trace := by
  simp only [triForm, Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun u _ => ?_
  calc ∑ v, ∑ w, f u * g v * h w * K u v * K v w * K w u
      = ∑ w, ∑ v, (f u * K u v) * (g v * K v w) * (h w * K w u) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => by ring
    _ = ∑ w, (∑ v, (Matrix.diagonal f * K) u v * (Matrix.diagonal g * K) v w) *
          (Matrix.diagonal h * K) w u := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [Matrix.diagonal_mul]
    _ = (((Matrix.diagonal f * K) * (Matrix.diagonal g * K)) * (Matrix.diagonal h * K)) u u := by
          simp only [← Matrix.mul_apply]

/-- Conjugation by `psdSqrt hK`: `triForm K f g h = tr(X_f * X_g * X_h)` where
`X_f = psdSqrt hK * diag(f) * psdSqrt hK`. -/
lemma triForm_eq_trace_sqrt {K : Matrix n n ℝ} (hK : K.PosSemidef) (f g h : n → ℝ) :
    triForm K f g h =
      ((psdSqrt hK * Matrix.diagonal f * psdSqrt hK) *
       (psdSqrt hK * Matrix.diagonal g * psdSqrt hK) *
       (psdSqrt hK * Matrix.diagonal h * psdSqrt hK)).trace := by
  rw [triForm_eq_trace_diag]
  let R := psdSqrt hK
  have hRR : R * R = K := psdSqrt_mul_self hK
  calc ((Matrix.diagonal f * K) * (Matrix.diagonal g * K) * (Matrix.diagonal h * K)).trace
      = ((Matrix.diagonal f * (R * R)) * (Matrix.diagonal g * (R * R)) *
          (Matrix.diagonal h * (R * R))).trace := by rw [hRR]
    _ = ((Matrix.diagonal f * R * R * Matrix.diagonal g * R * R * Matrix.diagonal h * R) * R).trace := by
          simp only [Matrix.mul_assoc]
    _ = (R * (Matrix.diagonal f * R * R * Matrix.diagonal g * R * R * Matrix.diagonal h * R)).trace := by
          rw [Matrix.trace_mul_comm]
    _ = ((R * Matrix.diagonal f * R) * (R * Matrix.diagonal g * R) * (R * Matrix.diagonal h * R)).trace := by
          simp only [Matrix.mul_assoc]

/-- If `K` is PSD and `f ≥ 0` entrywise, then `psdSqrt hK * diag(f) * psdSqrt hK` is PSD. -/
lemma sqrt_diagonal_sqrt_posSemidef {K : Matrix n n ℝ} (hK : K.PosSemidef)
    {f : n → ℝ} (hf : ∀ u, 0 ≤ f u) :
    (psdSqrt hK * Matrix.diagonal f * psdSqrt hK).PosSemidef := by
  have hdiag : (Matrix.diagonal f).PosSemidef := Matrix.PosSemidef.diagonal hf
  have hR_sym : (psdSqrt hK)ᴴ = psdSqrt hK := psdSqrt_conjTranspose hK
  have hconj := hdiag.mul_mul_conjTranspose_same (psdSqrt hK)
  rw [hR_sym] at hconj
  exact hconj

/-- **End-to-end Pairwise Reflection-Positive Triangle No-Go (Mermin `|M₃| ≤ 2`):**
For ANY finite boundary space `n`, ANY symmetric PSD pairwise coupling `K : Matrix n n ℝ` (even
not completely positive, such as the rank-3 rotor `1 + cos Δ`), and ANY non-negative identical lab
weights `M_pos, M_neg : Fin 2 → n → ℝ`, flat setting-triple weights `triForm K F_x F_y F_z = Z > 0`
force the Mermin value to obey `|M₃| ≤ 2`. -/
theorem pairwise_rp_triangle_mermin_le_two (K : Matrix n n ℝ) (hK : K.PosSemidef)
    (M_pos M_neg : Fin 2 → n → ℝ)
    (hMp : ∀ x u, 0 ≤ M_pos x u) (hMn : ∀ x u, 0 ≤ M_neg x u)
    (Z : ℝ) (hZ : 0 < Z)
    (hflat : ∀ x y z, triForm K (M_pos x + M_neg x) (M_pos y + M_neg y) (M_pos z + M_neg z) = Z) :
    |(triForm K (M_pos 0 - M_neg 0) (M_pos 0 - M_neg 0) (M_pos 0 - M_neg 0)
      - 3 * triForm K (M_pos 0 - M_neg 0) (M_pos 1 - M_neg 1) (M_pos 1 - M_neg 1)) / Z| ≤ 2 := by
  let R := psdSqrt hK
  let Xp : Fin 2 → Matrix n n ℝ := fun x => R * Matrix.diagonal (M_pos x) * R
  let Xn : Fin 2 → Matrix n n ℝ := fun x => R * Matrix.diagonal (M_neg x) * R
  let F : Fin 2 → Matrix n n ℝ := fun x => Xp x + Xn x
  let G : Fin 2 → Matrix n n ℝ := fun x => Xp x - Xn x
  have hF_eq : ∀ x, F x = R * Matrix.diagonal (M_pos x + M_neg x) * R := fun x => by
    dsimp only [F, Xp, Xn]
    rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    rfl
  have hG_eq : ∀ x, G x = R * Matrix.diagonal (M_pos x - M_neg x) * R := fun x => by
    dsimp only [G, Xp, Xn]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    rfl
  have hXp : ∀ x, (Xp x).PosSemidef := fun x => sqrt_diagonal_sqrt_posSemidef hK (hMp x)
  have hXn : ∀ x, (Xn x).PosSemidef := fun x => sqrt_diagonal_sqrt_posSemidef hK (hMn x)
  have hF_psd : ∀ x, (F x).PosSemidef := fun x => (hXp x).add (hXn x)
  have hFGp : ∀ x, (F x + G x).PosSemidef := fun x => by
    have heq : F x + G x = (2 : ℝ) • Xp x := by simp only [F, G, two_smul]; abel
    rw [heq]; exact (hXp x).smul (by norm_num)
  have hFGm : ∀ x, (F x - G x).PosSemidef := fun x => by
    have heq : F x - G x = (2 : ℝ) • Xn x := by simp only [F, G, two_smul]; abel
    rw [heq]; exact (hXn x).smul (by norm_num)
  have htrF : ∀ x y z, (F x * F y * F z).trace = Z := fun x y z => by
    rw [hF_eq x, hF_eq y, hF_eq z, ← triForm_eq_trace_sqrt hK, hflat x y z]
  have htrG : ∀ x y z, triForm K (M_pos x - M_neg x) (M_pos y - M_neg y) (M_pos z - M_neg z) =
      (G x * G y * G z).trace := fun x y z => by
    rw [triForm_eq_trace_sqrt hK, ← hG_eq x, ← hG_eq y, ← hG_eq z]
  rw [htrG 0 0 0, htrG 0 1 1]
  exact psd_flat_triangle_mermin_le_two hZ (hF_psd 0) (hF_psd 1) (hFGp 0) (hFGm 0) (hFGp 1) (hFGm 1)
    (htrF 0 0 0) (htrF 0 0 1) (htrF 0 1 1) (htrF 1 1 1)

/-- **End-to-end Pairwise Reflection-Positive Triangle No-Go (Svetlichny `|S₃| ≤ 4`):**
Under the same hypotheses, the symmetric Svetlichny value obeys `|S₃| ≤ 4`. -/
theorem pairwise_rp_triangle_svetlichny_le_four (K : Matrix n n ℝ) (hK : K.PosSemidef)
    (M_pos M_neg : Fin 2 → n → ℝ)
    (hMp : ∀ x u, 0 ≤ M_pos x u) (hMn : ∀ x u, 0 ≤ M_neg x u)
    (Z : ℝ) (hZ : 0 < Z)
    (hflat : ∀ x y z, triForm K (M_pos x + M_neg x) (M_pos y + M_neg y) (M_pos z + M_neg z) = Z) :
    |(triForm K (M_pos 0 - M_neg 0) (M_pos 0 - M_neg 0) (M_pos 0 - M_neg 0)
      + 3 * triForm K (M_pos 0 - M_neg 0) (M_pos 0 - M_neg 0) (M_pos 1 - M_neg 1)
      - 3 * triForm K (M_pos 0 - M_neg 0) (M_pos 1 - M_neg 1) (M_pos 1 - M_neg 1)
      - triForm K (M_pos 1 - M_neg 1) (M_pos 1 - M_neg 1) (M_pos 1 - M_neg 1)) / Z| ≤ 4 := by
  let R := psdSqrt hK
  let Xp : Fin 2 → Matrix n n ℝ := fun x => R * Matrix.diagonal (M_pos x) * R
  let Xn : Fin 2 → Matrix n n ℝ := fun x => R * Matrix.diagonal (M_neg x) * R
  let F : Fin 2 → Matrix n n ℝ := fun x => Xp x + Xn x
  let G : Fin 2 → Matrix n n ℝ := fun x => Xp x - Xn x
  have hF_eq : ∀ x, F x = R * Matrix.diagonal (M_pos x + M_neg x) * R := fun x => by
    dsimp only [F, Xp, Xn]
    rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    rfl
  have hG_eq : ∀ x, G x = R * Matrix.diagonal (M_pos x - M_neg x) * R := fun x => by
    dsimp only [G, Xp, Xn]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    rfl
  have hXp : ∀ x, (Xp x).PosSemidef := fun x => sqrt_diagonal_sqrt_posSemidef hK (hMp x)
  have hXn : ∀ x, (Xn x).PosSemidef := fun x => sqrt_diagonal_sqrt_posSemidef hK (hMn x)
  have hF_psd : ∀ x, (F x).PosSemidef := fun x => (hXp x).add (hXn x)
  have hFGp : ∀ x, (F x + G x).PosSemidef := fun x => by
    have heq : F x + G x = (2 : ℝ) • Xp x := by simp only [F, G, two_smul]; abel
    rw [heq]; exact (hXp x).smul (by norm_num)
  have hFGm : ∀ x, (F x - G x).PosSemidef := fun x => by
    have heq : F x - G x = (2 : ℝ) • Xn x := by simp only [F, G, two_smul]; abel
    rw [heq]; exact (hXn x).smul (by norm_num)
  have htrF : ∀ x y z, (F x * F y * F z).trace = Z := fun x y z => by
    rw [hF_eq x, hF_eq y, hF_eq z, ← triForm_eq_trace_sqrt hK, hflat x y z]
  have htrG : ∀ x y z, triForm K (M_pos x - M_neg x) (M_pos y - M_neg y) (M_pos z - M_neg z) =
      (G x * G y * G z).trace := fun x y z => by
    rw [triForm_eq_trace_sqrt hK, ← hG_eq x, ← hG_eq y, ← hG_eq z]
  rw [htrG 0 0 0, htrG 0 0 1, htrG 0 1 1, htrG 1 1 1]
  exact psd_flat_triangle_svetlichny_le_four hZ (hF_psd 0) (hF_psd 1) (hFGp 0) (hFGm 0) (hFGp 1) (hFGm 1)
    (htrF 0 0 0) (htrF 0 0 1) (htrF 0 1 1) (htrF 1 1 1)

-- ============================================================================
-- Symmetric 3-way completely positive (3W-CP) laws
-- ============================================================================

/-- Exact cubic identity for symmetric 3-way completely positive laws `Z(x,y,z) = ∑ r, f_x r f_y r f_z r`:
`∑ r, (f₀ r + f₁ r) * (f₀ r - f₁ r)^2 = Z₀₀₀ - Z₀₀₁ - Z₀₁₁ + Z₁₁₁`.
In particular, if `Z(x, y, z) ∈ [1 - ΔZ, 1]` on `{0, 1}³`, the left-hand side is at most `2 ΔZ`. -/
theorem three_way_cp_cubic_identity {ι : Type*} [Fintype ι] (f₀ f₁ : ι → ℝ) :
    ∑ r, (f₀ r + f₁ r) * (f₀ r - f₁ r) ^ 2 =
      (∑ r, f₀ r * f₀ r * f₀ r) - (∑ r, f₀ r * f₀ r * f₁ r)
      - (∑ r, f₀ r * f₁ r * f₁ r) + (∑ r, f₁ r * f₁ r * f₁ r) := by
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- **Symmetric 3-way CP Mermin ceiling (`|M₃| ≤ 2`):**
for `W = ∑ r, (M t_r)⊗³` (`0 ≤ f₀, f₁`, `|g₀| ≤ f₀`, `|g₁| ≤ f₁`) with flat `Z > 0`, `|M₃| ≤ 2`. -/
theorem three_way_cp_mermin_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f₀ f₁ g₀ g₁ : ι → ℝ) (Z : ℝ) (hZ : 0 < Z)
    (hf₀ : ∀ r, 0 ≤ f₀ r) (hf₁ : ∀ r, 0 ≤ f₁ r)
    (hg₀ : ∀ r, |g₀ r| ≤ f₀ r) (hg₁ : ∀ r, |g₁ r| ≤ f₁ r)
    (h000 : ∑ r, f₀ r * f₀ r * f₀ r = Z) (h001 : ∑ r, f₀ r * f₀ r * f₁ r = Z)
    (h011 : ∑ r, f₀ r * f₁ r * f₁ r = Z) (h111 : ∑ r, f₁ r * f₁ r * f₁ r = Z) :
    |((∑ r, g₀ r * g₀ r * g₀ r) - 3 * (∑ r, g₀ r * g₁ r * g₁ r)) / Z| ≤ 2 := by
  have hsum : ∑ r, (f₀ r + f₁ r) * (f₀ r - f₁ r) ^ 2 = 0 := by
    rw [three_way_cp_cubic_identity, h000, h001, h011, h111]; ring
  have hterm : ∀ r ∈ (Finset.univ : Finset ι), (f₀ r + f₁ r) * (f₀ r - f₁ r) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      mul_nonneg (add_nonneg (hf₀ r) (hf₁ r)) (sq_nonneg _)).mp hsum
  have hf_eq : ∀ r, f₀ r = f₁ r := fun r => by
    have h := hterm r (Finset.mem_univ r)
    rcases mul_eq_zero.mp h with hadd | hsq
    · linarith [hf₀ r, hf₁ r]
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hpt : ∀ r, |g₀ r * g₀ r * g₀ r - 3 * (g₀ r * g₁ r * g₁ r)| ≤ 2 * (f₀ r * f₀ r * f₀ r) := fun r => by
    have h0 := abs_le.mp (hg₀ r)
    have h1 := abs_le.mp (hg₁ r)
    rw [← hf_eq r] at h1
    have hf := hf₀ r
    have h0p : 0 ≤ f₀ r + g₀ r := by linarith
    have h0m : 0 ≤ f₀ r - g₀ r := by linarith
    have h1p : 0 ≤ f₀ r + g₁ r := by linarith
    have h1m : 0 ≤ f₀ r - g₁ r := by linarith
    rw [abs_le]
    constructor <;> nlinarith [
      mul_nonneg h0m (sq_nonneg (f₀ r + g₀ r)),
      mul_nonneg h0p (sq_nonneg (f₀ r - g₀ r)),
      mul_nonneg hf (sq_nonneg (f₀ r + g₀ r)),
      mul_nonneg hf (sq_nonneg (f₀ r - g₀ r)),
      mul_nonneg h1p (sq_nonneg (f₀ r - g₀ r - 2 * g₁ r)),
      mul_nonneg h1m (sq_nonneg (f₀ r - g₀ r + 2 * g₁ r)),
      mul_nonneg h1p (sq_nonneg (f₀ r + g₀ r - 2 * g₁ r)),
      mul_nonneg h1m (sq_nonneg (f₀ r + g₀ r + 2 * g₁ r))]
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  calc |(∑ r, g₀ r * g₀ r * g₀ r) - 3 * (∑ r, g₀ r * g₁ r * g₁ r)|
      = |∑ r, (g₀ r * g₀ r * g₀ r - 3 * (g₀ r * g₁ r * g₁ r))| := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ ≤ ∑ r, |g₀ r * g₀ r * g₀ r - 3 * (g₀ r * g₁ r * g₁ r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r, 2 * (f₀ r * f₀ r * f₀ r) := Finset.sum_le_sum fun r _ => hpt r
    _ = 2 * Z := by rw [← Finset.mul_sum, h000]

/-- **Symmetric 3-way CP Svetlichny ceiling (`|S₃| ≤ 4`).** -/
theorem three_way_cp_svetlichny_le_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f₀ f₁ g₀ g₁ : ι → ℝ) (Z : ℝ) (hZ : 0 < Z)
    (hf₀ : ∀ r, 0 ≤ f₀ r) (hf₁ : ∀ r, 0 ≤ f₁ r)
    (hg₀ : ∀ r, |g₀ r| ≤ f₀ r) (hg₁ : ∀ r, |g₁ r| ≤ f₁ r)
    (h000 : ∑ r, f₀ r * f₀ r * f₀ r = Z) (h001 : ∑ r, f₀ r * f₀ r * f₁ r = Z)
    (h011 : ∑ r, f₀ r * f₁ r * f₁ r = Z) (h111 : ∑ r, f₁ r * f₁ r * f₁ r = Z) :
    |((∑ r, g₀ r * g₀ r * g₀ r) + 3 * (∑ r, g₀ r * g₀ r * g₁ r)
      - 3 * (∑ r, g₀ r * g₁ r * g₁ r) - (∑ r, g₁ r * g₁ r * g₁ r)) / Z| ≤ 4 := by
  have h1 := three_way_cp_mermin_le_two f₀ f₁ g₀ g₁ Z hZ hf₀ hf₁ hg₀ hg₁ h000 h001 h011 h111
  have h2 := three_way_cp_mermin_le_two f₁ f₀ g₁ g₀ Z hZ hf₁ hf₀ hg₁ hg₀ h111
    (by convert h011 using 2 with r; ring)
    (by convert h001 using 2 with r; ring) h000
  have hcomm : ∑ r, g₁ r * g₀ r * g₀ r = ∑ r, g₀ r * g₀ r * g₁ r :=
    Finset.sum_congr rfl fun r _ => by ring
  rw [hcomm] at h2
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ] at h1 h2 ⊢
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

end PairwiseTriangleNoGo

end CorrelationBudget
