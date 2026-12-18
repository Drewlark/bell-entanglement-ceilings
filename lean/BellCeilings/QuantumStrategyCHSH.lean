import Mathlib.Analysis.Matrix.PosDef
import BellCeilings.CHSHCeiling
import BellCeilings.JordanLemma
import BellCeilings.TwoQubitSchmidt

/-!
# Arbitrary-Dimension Quantum Strategy CHSH Ceiling & Matrix-Level Multipartite GME Ceilings

This file completes the end-to-end finite-dimensional formalization of the bipartite CHSH ceiling
and multipartite GME ceilings (combining `JordanLemma`, `TwoQubitSchmidt`, and `CHSHCeiling`):

1. **Block-Diagonal Jordan Reduction (`arbitrary_dim_involution_chsh_bound`):**
   For any finite dimensions `dA, dB`, any normalized state `ψ : Matrix (Fin dA) (Fin dB) ℂ`,
   any Hermitian involutions `A₀, A₁ ∈ M_{dA}(ℂ)` and `B₀, B₁ ∈ M_{dB}(ℂ)`, and any unit product
   state `u ⊗ v` with `‖⟨u ⊗ v, ψ⟩‖² ≥ 1 - p` (`0 ≤ p`):
   `|chshExpect ψ A₀ A₁ B₀ B₁| ≤ chshCeil p`.
   Zero Bloch-vector, Schmidt-form, or block-diagonal hypotheses!

2. **Hermitian Contraction Convex Hull (`hermitian_contraction_convex_hull`,
   `arbitrary_dim_contraction_chsh_bound`):**
   Every Hermitian matrix with eigenvalues in `[-1, 1]` is a finite convex combination of Hermitian
   involutions (via `Matrix.IsHermitian.spectral_theorem` + `contraction_convex_hull_involutions`).
   By multilinearity, `|chshExpect ψ A₀ A₁ B₀ B₁| ≤ chshCeil p` holds for ALL Hermitian contractions.

3. **General POVM Quantum Strategies (`QuantumStrategy`, `quantum_strategy_chsh_ceiling`,
   `quantum_strategy_EG_lower_bound`):**
   Defines finite-dimensional two-setting, two-outcome POVM quantum strategies with Born-rule
   probabilities (matching the `EntangledGames.lean` convention), reduces `A_x = E_{x,0} - E_{x,1}`
   to Hermitian contractions, and proves the tight CHSH ceiling and `E_G` lower bound for all
   finite-dimensional POVM strategies.

4. **Matrix-Level Multipartite GME Ceilings (`mabk_matrix_gme_ceiling`,
   `svetlichny_matrix_gme_ceiling`):**
   Removes the `hchsh` hypothesis from Theorem 1 by directly applying
   `arbitrary_dim_contraction_chsh_bound` to the bipartitioned MABK/Svetlichny contractions.
-/

namespace BellCeilings.Strategy

open scoped BigOperators Matrix ComplexConjugate InnerProductSpace ComplexOrder
open BellCeilings.CHSH BellCeilings.Jordan BellCeilings.TwoQubit

/-! ## Section 1: Expectation Values and Frobenius Inner Product on `Matrix (Fin dA) (Fin dB) ℂ` -/

/-- Bipartite expectation value `Re ⟨ψ | A ⊗ B | ψ⟩ = Re Tr(ψᴴ A ψ Bᵀ)`. -/
noncomputable def bipExpect {dA dB : ℕ} (ψ : Matrix (Fin dA) (Fin dB) ℂ)
    (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ) : ℝ :=
  (Matrix.trace (ψᴴ * A * ψ * Bᵀ)).re

/-- Bipartite CHSH expectation value `⟨A₀ B₀⟩ + ⟨A₀ B₁⟩ + ⟨A₁ B₀⟩ - ⟨A₁ B₁⟩`. -/
noncomputable def chshExpect {dA dB : ℕ} (ψ : Matrix (Fin dA) (Fin dB) ℂ)
    (A₀ A₁ : Matrix (Fin dA) (Fin dA) ℂ) (B₀ B₁ : Matrix (Fin dB) (Fin dB) ℂ) : ℝ :=
  bipExpect ψ A₀ B₀ + bipExpect ψ A₀ B₁ + bipExpect ψ A₁ B₀ - bipExpect ψ A₁ B₁

/-- Frobenius norm squared `‖ξ‖_F² = ∑ i j, ‖ξ i j‖²`. -/
noncomputable def frobSq {dA dB : ℕ} (ξ : Matrix (Fin dA) (Fin dB) ℂ) : ℝ :=
  ∑ i : Fin dA, ∑ j : Fin dB, ‖ξ i j‖ ^ 2

/-- Flatten a matrix `ξ : Matrix (Fin dA) (Fin dB) ℂ` to `EuclideanSpace ℂ (Fin dA × Fin dB)`. -/
noncomputable def toVec {dA dB : ℕ} (ξ : Matrix (Fin dA) (Fin dB) ℂ) :
    EuclideanSpace ℂ (Fin dA × Fin dB) :=
  WithLp.toLp 2 (fun p : Fin dA × Fin dB => ξ p.1 p.2)

private lemma star_mul_self_re' (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma frobSq_nonneg {dA dB : ℕ} (ξ : Matrix (Fin dA) (Fin dB) ℂ) : 0 ≤ frobSq ξ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobSq_eq_trace {dA dB : ℕ} (ξ : Matrix (Fin dA) (Fin dB) ℂ) :
    frobSq ξ = (Matrix.trace (ξᴴ * ξ)).re := by
  rw [frobSq, Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    star_mul_self_re']

lemma norm_toVec_sq {dA dB : ℕ} (ξ : Matrix (Fin dA) (Fin dB) ℂ) :
    ‖toVec ξ‖ ^ 2 = frobSq ξ := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [toVec, WithLp.ofLp_toLp]
  rw [Fintype.sum_prod_type]
  rfl

lemma inner_toVec {dA dB : ℕ} (ξ η : Matrix (Fin dA) (Fin dB) ℂ) :
    inner ℂ (toVec ξ) (toVec η) = ∑ i : Fin dA, ∑ j : Fin dB, star (ξ i j) * η i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [toVec, WithLp.ofLp_toLp, Pi.star_apply, mul_comm]

lemma toVec_sub {dA dB : ℕ} (ξ η : Matrix (Fin dA) (Fin dB) ℂ) :
    toVec (ξ - η) = toVec ξ - toVec η := by
  ext ⟨i, j⟩; rfl

private lemma toEuclideanLin_sq_eq_id {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hAsq : A * A = 1) :
    Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin A = LinearMap.id := by
  ext v i
  change (A *ᵥ (A *ᵥ v.ofLp)) i = v.ofLp i
  rw [Matrix.mulVec_mulVec, hAsq, Matrix.one_mulVec]

private lemma trace_iso_inner {dA dB m n : ℕ}
    (E : Matrix (Fin dA) (Fin m) ℂ) (F : Matrix (Fin dB) (Fin n) ℂ)
    (X Y : Matrix (Fin m) (Fin n) ℂ)
    (hE : Eᴴ * E = 1) (hF : Fᴴ * F = 1) :
    Matrix.trace ((E * X * Fᵀ)ᴴ * (E * Y * Fᵀ)) = Matrix.trace (Xᴴ * Y) := by
  have hFh : (Fᵀ)ᴴ = (Fᴴ)ᵀ := by ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hFFt : Fᵀ * (Fᴴ)ᵀ = 1 := by rw [← Matrix.transpose_mul, hF, Matrix.transpose_one]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hFh]
  have h1 : (Fᴴ)ᵀ * (Xᴴ * Eᴴ) * (E * Y * Fᵀ) = (Fᴴ)ᵀ * (Xᴴ * (Eᴴ * E) * Y * Fᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [h1, hE, Matrix.mul_one, Matrix.trace_mul_comm]
  have h2 : Xᴴ * Y * Fᵀ * (Fᴴ)ᵀ = Xᴴ * Y * (Fᵀ * (Fᴴ)ᵀ) := by simp only [Matrix.mul_assoc]
  rw [h2, hFFt, Matrix.mul_one]

private lemma trace_iso_bip {dA dB m n : ℕ}
    (E : Matrix (Fin dA) (Fin m) ℂ) (F : Matrix (Fin dB) (Fin n) ℂ)
    (M : Matrix (Fin m) (Fin n) ℂ)
    (A : Matrix (Fin dA) (Fin dA) ℂ) (A2 : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) (B2 : Matrix (Fin n) (Fin n) ℂ)
    (hE : Eᴴ * E = 1) (hF : Fᴴ * F = 1)
    (hAE : A * E = E * A2) (hBF : B * F = F * B2) :
    Matrix.trace ((E * M * Fᵀ)ᴴ * A * (E * M * Fᵀ) * Bᵀ) =
      Matrix.trace (Mᴴ * A2 * M * B2ᵀ) := by
  have hFh : (Fᵀ)ᴴ = (Fᴴ)ᵀ := by ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hFFt : Fᵀ * (Fᴴ)ᵀ = 1 := by rw [← Matrix.transpose_mul, hF, Matrix.transpose_one]
  have hFB : Fᵀ * Bᵀ = B2ᵀ * Fᵀ := by rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hBF]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hFh]
  have h1 : (Fᴴ)ᵀ * (Mᴴ * Eᴴ) * A * (E * M * Fᵀ) * Bᵀ =
      (Fᴴ)ᵀ * (Mᴴ * (Eᴴ * (A * E)) * M * (Fᵀ * Bᵀ)) := by simp only [Matrix.mul_assoc]
  rw [h1, hAE, hFB]
  have h2 : (Fᴴ)ᵀ * (Mᴴ * (Eᴴ * (E * A2)) * M * (B2ᵀ * Fᵀ)) =
      (Fᴴ)ᵀ * (Mᴴ * ((Eᴴ * E) * A2) * M * B2ᵀ * Fᵀ) := by simp only [Matrix.mul_assoc]
  rw [h2, hE, Matrix.one_mul, Matrix.trace_mul_comm]
  have h3 : Mᴴ * A2 * M * B2ᵀ * Fᵀ * (Fᴴ)ᵀ = Mᴴ * A2 * M * B2ᵀ * (Fᵀ * (Fᴴ)ᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [h3, hFFt, Matrix.mul_one]

private lemma trace_orth_left {dA dB : ℕ}
    (P1 P2 A : Matrix (Fin dA) (Fin dA) ℂ) (Q1 Q2 B : Matrix (Fin dB) (Fin dB) ℂ)
    (X : Matrix (Fin dA) (Fin dB) ℂ)
    (hP1H : P1ᴴ = P1) (hQ1H : Q1ᴴ = Q1) (hAP2 : A * P2 = P2 * A) (hP0 : P1 * P2 = 0) :
    Matrix.trace ((P1 * X * Q1ᵀ)ᴴ * A * (P2 * X * Q2ᵀ) * Bᵀ) = 0 := by
  have hQT : (Q1ᵀ)ᴴ = Q1ᵀ := by
    ext i j; have := congrFun (congrFun hQ1H j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP1H, hQT]
  have h1 : Q1ᵀ * (Xᴴ * P1) * A * (P2 * X * Q2ᵀ) * Bᵀ =
      Q1ᵀ * Xᴴ * (P1 * (A * P2)) * X * Q2ᵀ * Bᵀ := by simp only [Matrix.mul_assoc]
  rw [h1, hAP2, ← Matrix.mul_assoc P1 P2 A, hP0, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]

private lemma trace_orth_right {dA dB : ℕ}
    (P1 P2 A : Matrix (Fin dA) (Fin dA) ℂ) (Q1 Q2 B : Matrix (Fin dB) (Fin dB) ℂ)
    (X : Matrix (Fin dA) (Fin dB) ℂ)
    (hP1H : P1ᴴ = P1) (hQ1H : Q1ᴴ = Q1) (hBQ2 : B * Q2 = Q2 * B) (hQ0 : Q1 * Q2 = 0) :
    Matrix.trace ((P1 * X * Q1ᵀ)ᴴ * A * (P2 * X * Q2ᵀ) * Bᵀ) = 0 := by
  have hQT : (Q1ᵀ)ᴴ = Q1ᵀ := by
    ext i j; have := congrFun (congrFun hQ1H j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
  have hQB : Q2ᵀ * Bᵀ = Bᵀ * Q2ᵀ := by rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hBQ2]
  have hQ0T : Q2ᵀ * Q1ᵀ = 0 := by rw [← Matrix.transpose_mul, hQ0, Matrix.transpose_zero]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP1H, hQT]
  have h1 : Q1ᵀ * (Xᴴ * P1) * A * (P2 * X * Q2ᵀ) * Bᵀ =
      Q1ᵀ * (Xᴴ * P1 * A * P2 * X * (Q2ᵀ * Bᵀ)) := by simp only [Matrix.mul_assoc]
  rw [h1, hQB, Matrix.trace_mul_comm]
  have h2 : Xᴴ * P1 * A * P2 * X * (Bᵀ * Q2ᵀ) * Q1ᵀ =
      Xᴴ * P1 * A * P2 * X * Bᵀ * (Q2ᵀ * Q1ᵀ) := by simp only [Matrix.mul_assoc]
  rw [h2, hQ0T, Matrix.mul_zero, Matrix.trace_zero]

private lemma chshExpect_two_qubit_eq (M A₀ A₁ B₀ B₁ : Matrix (Fin 2) (Fin 2) ℂ) :
    chshExpect M A₀ A₁ B₀ B₁ =
      (∑ r : Fin 2, ∑ s : Fin 2, ∑ r' : Fin 2, ∑ s' : Fin 2,
        star (M r s) *
          (A₀ r r' * (B₀ s s' + B₁ s s') + A₁ r r' * (B₀ s s' - B₁ s s')) *
          M r' s').re := by
  unfold chshExpect bipExpect
  have htr_id : ∀ (A2 B2 : Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.trace (Mᴴ * A2 * M * B2ᵀ) =
        ∑ r : Fin 2, ∑ s : Fin 2, ∑ r' : Fin 2, ∑ s' : Fin 2,
          star (M r s) * A2 r r' * B2 s s' * M r' s' := fun A2 B2 => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Fin.sum_univ_two]; ring
  rw [htr_id A₀ B₀, htr_id A₀ B₁, htr_id A₁ B₀, htr_id A₁ B₁,
      ← Complex.add_re, ← Complex.add_re, ← Complex.sub_re]
  congr 1
  simp only [Fin.sum_univ_two]; ring

/-- Helper: for any Hermitian involution `B` (`Bᴴ = B, B * B = 1`), `|bipExpect ξ 1 B| ≤ frobSq ξ`. -/
lemma abs_bipExpect_one_left {dA dB : ℕ} (ξ : Matrix (Fin dA) (Fin dB) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) (hBH : B.IsHermitian) (hBsq : B * B = 1) :
    |bipExpect ξ 1 B| ≤ frobSq ξ := by
  -- Notice bipExpect ξ 1 B = Re ⟨toVec ξ, toVec (ξ * Bᵀ)⟩ and ‖toVec (ξ * Bᵀ)‖ = ‖toVec ξ‖!
  have hBT_H : Bᵀ.IsHermitian := by
    ext i j; have := congrFun (congrFun hBH j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
  have hBT_sq : Bᵀ * Bᵀ = 1 := by rw [← Matrix.transpose_mul, hBsq, Matrix.transpose_one]
  have hnorm_B : frobSq (ξ * Bᵀ) = frobSq ξ := by
    rw [frobSq_eq_trace, frobSq_eq_trace, Matrix.conjTranspose_mul, hBT_H]
    calc (Matrix.trace (Bᵀ * ξᴴ * (ξ * Bᵀ))).re
        = (Matrix.trace (Bᵀ * (ξᴴ * ξ * Bᵀ))).re := by simp only [Matrix.mul_assoc]
      _ = (Matrix.trace (ξᴴ * ξ * Bᵀ * Bᵀ)).re := by rw [Matrix.trace_mul_comm]
      _ = (Matrix.trace (ξᴴ * ξ)).re := by rw [Matrix.mul_assoc, hBT_sq, Matrix.mul_one]
  have hinner : bipExpect ξ 1 B = (inner ℂ (toVec ξ) (toVec (ξ * Bᵀ))).re := by
    rw [bipExpect, Matrix.mul_one, inner_toVec]
    congr 1
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    trans ∑ i : Fin dA, ∑ j : Fin dB, ∑ k : Fin dB, star (ξ i j) * ξ i k * B j k
    · simp_rw [Finset.sum_mul]
      have hswap : ∀ j : Fin dB,
          ∑ k : Fin dB, ∑ i : Fin dA, star (ξ i j) * ξ i k * B j k =
          ∑ i : Fin dA, ∑ k : Fin dB, star (ξ i j) * ξ i k * B j k := fun j => Finset.sum_comm
      simp_rw [hswap]
      exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
  rw [hinner]
  have h1 : |(inner ℂ (toVec ξ) (toVec (ξ * Bᵀ))).re| ≤ ‖inner ℂ (toVec ξ) (toVec (ξ * Bᵀ))‖ :=
    Complex.abs_re_le_norm _
  have h2 : ‖inner ℂ (toVec ξ) (toVec (ξ * Bᵀ))‖ ≤ ‖toVec ξ‖ * ‖toVec (ξ * Bᵀ)‖ :=
    norm_inner_le_norm _ _
  have h3 : ‖toVec (ξ * Bᵀ)‖ = ‖toVec ξ‖ := by
    have hsq : ‖toVec (ξ * Bᵀ)‖ ^ 2 = ‖toVec ξ‖ ^ 2 := by rw [norm_toVec_sq, norm_toVec_sq, hnorm_B]
    nlinarith [norm_nonneg (toVec (ξ * Bᵀ)), norm_nonneg (toVec ξ)]
  rw [h3, ← sq, norm_toVec_sq] at h2
  exact le_trans h1 h2

/-- Symmetric helper: for any Hermitian involution `A`, `|bipExpect ξ A 1| ≤ frobSq ξ`. -/
lemma abs_bipExpect_one_right {dA dB : ℕ} (ξ : Matrix (Fin dA) (Fin dB) ℂ)
    (A : Matrix (Fin dA) (Fin dA) ℂ) (hAH : A.IsHermitian) (hAsq : A * A = 1) :
    |bipExpect ξ A 1| ≤ frobSq ξ := by
  have hnorm_A : frobSq (A * ξ) = frobSq ξ := by
    rw [frobSq_eq_trace, frobSq_eq_trace, Matrix.conjTranspose_mul, hAH]
    calc (Matrix.trace (ξᴴ * A * (A * ξ))).re
        = (Matrix.trace (ξᴴ * (A * A) * ξ)).re := by simp only [Matrix.mul_assoc]
      _ = (Matrix.trace (ξᴴ * ξ)).re := by rw [hAsq, Matrix.mul_one]
  have hinner : bipExpect ξ A 1 = (inner ℂ (toVec ξ) (toVec (A * ξ))).re := by
    rw [bipExpect, Matrix.transpose_one, Matrix.mul_one, inner_toVec]
    congr 1
    rw [Matrix.trace, Finset.sum_comm]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hinner]
  have h1 : |(inner ℂ (toVec ξ) (toVec (A * ξ))).re| ≤ ‖inner ℂ (toVec ξ) (toVec (A * ξ))‖ :=
    Complex.abs_re_le_norm _
  have h2 : ‖inner ℂ (toVec ξ) (toVec (A * ξ))‖ ≤ ‖toVec ξ‖ * ‖toVec (A * ξ)‖ :=
    norm_inner_le_norm _ _
  have h3 : ‖toVec (A * ξ)‖ = ‖toVec ξ‖ := by
    have hsq : ‖toVec (A * ξ)‖ ^ 2 = ‖toVec ξ‖ ^ 2 := by rw [norm_toVec_sq, norm_toVec_sq, hnorm_A]
    nlinarith [norm_nonneg (toVec (A * ξ)), norm_nonneg (toVec ξ)]
  rw [h3, ← sq, norm_toVec_sq] at h2
  exact le_trans h1 h2

/-! ## Section 2: Matrix Projections of Jordan Blocks -/

/-- Orthogonal projection matrix `Π : Matrix (Fin d) (Fin d) ℂ` of a `JordanBlock` on `ℂ^d`. -/
noncomputable def blockProjMat {d : ℕ} {A₀ A₁ : Matrix (Fin d) (Fin d) ℂ}
    (B : JordanBlock (Matrix.toEuclideanLin A₀) (Matrix.toEuclideanLin A₁)) :
    Matrix (Fin d) (Fin d) ℂ :=
  match B with
  | .dim1 e _ _ _ _ _ _ _ => Matrix.of fun i j => e.ofLp i * star (e.ofLp j)
  | .dim2 e₀ e₁ _ _ _ _ _ _ _ _ _ _ =>
      Matrix.of fun i j => e₀.ofLp i * star (e₀.ofLp j) + e₁.ofLp i * star (e₁.ofLp j)

lemma blockProjMat_mulVec {d : ℕ} {A₀ A₁ : Matrix (Fin d) (Fin d) ℂ}
    (B : JordanBlock (Matrix.toEuclideanLin A₀) (Matrix.toEuclideanLin A₁))
    (x : Fin d → ℂ) (i : Fin d) :
    (blockProjMat B *ᵥ x) i = (B.proj (WithLp.toLp 2 x)).ofLp i := by
  cases B with
  | dim1 e _ _ _ _ _ _ _ =>
    simp only [blockProjMat, JordanBlock.proj, Matrix.mulVec, dotProduct, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Pi.star_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  | dim2 e₀ e₁ _ _ _ _ _ _ _ _ _ _ =>
    simp only [blockProjMat, JordanBlock.proj, Matrix.mulVec, dotProduct, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.star_apply, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    congr 1 <;> (refine Finset.sum_congr rfl fun j _ => by ring)

lemma blockProjMat_isHermitian {d : ℕ} {A₀ A₁ : Matrix (Fin d) (Fin d) ℂ}
    (B : JordanBlock (Matrix.toEuclideanLin A₀) (Matrix.toEuclideanLin A₁)) :
    (blockProjMat B).IsHermitian := by
  cases B with
  | dim1 e _ _ _ _ _ _ _ =>
    ext i j; simp [blockProjMat, Matrix.conjTranspose_apply, mul_comm]
  | dim2 e₀ e₁ _ _ _ _ _ _ _ _ _ _ =>
    ext i j; simp [blockProjMat, Matrix.conjTranspose_apply, mul_comm]

lemma blockProjMat_idem {d : ℕ} {A₀ A₁ : Matrix (Fin d) (Fin d) ℂ}
    (B : JordanBlock (Matrix.toEuclideanLin A₀) (Matrix.toEuclideanLin A₁)) :
    blockProjMat B * blockProjMat B = blockProjMat B := by
  cases B with
  | dim1 e _ _ he _ _ _ _ =>
    have hee : ∑ k : Fin d, star (e.ofLp k) * e.ofLp k = 1 := by
      have h1 : inner ℂ e e = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1; exact h1
    ext i j
    simp only [blockProjMat, Matrix.mul_apply, Matrix.of_apply]
    calc ∑ k : Fin d, e.ofLp i * star (e.ofLp k) * (e.ofLp k * star (e.ofLp j))
        = e.ofLp i * star (e.ofLp j) * ∑ k : Fin d, star (e.ofLp k) * e.ofLp k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = e.ofLp i * star (e.ofLp j) := by rw [hee, mul_one]
  | dim2 e₀ e₁ _ _ he₀ he₁ horth _ _ _ _ _ =>
    have h00 : ∑ k : Fin d, star (e₀.ofLp k) * e₀.ofLp k = 1 := by
      have h1 : inner ℂ e₀ e₀ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1; exact h1
    have h11 : ∑ k : Fin d, star (e₁.ofLp k) * e₁.ofLp k = 1 := by
      have h1 : inner ℂ e₁ e₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1; exact h1
    have h01 : ∑ k : Fin d, star (e₀.ofLp k) * e₁.ofLp k = 0 := by
      have h1 := horth
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1; exact h1
    have h10 : ∑ k : Fin d, star (e₁.ofLp k) * e₀.ofLp k = 0 := by
      have h1 : inner ℂ e₁ e₀ = 0 := by rw [← inner_conj_symm, horth]; simp
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1; exact h1
    ext i j
    simp only [blockProjMat, Matrix.mul_apply, Matrix.of_apply]
    have hexp : ∀ k : Fin d,
        (e₀.ofLp i * star (e₀.ofLp k) + e₁.ofLp i * star (e₁.ofLp k)) *
        (e₀.ofLp k * star (e₀.ofLp j) + e₁.ofLp k * star (e₁.ofLp j)) =
        e₀.ofLp i * star (e₀.ofLp j) * (star (e₀.ofLp k) * e₀.ofLp k) +
        e₀.ofLp i * star (e₁.ofLp j) * (star (e₀.ofLp k) * e₁.ofLp k) +
        e₁.ofLp i * star (e₀.ofLp j) * (star (e₁.ofLp k) * e₀.ofLp k) +
        e₁.ofLp i * star (e₁.ofLp j) * (star (e₁.ofLp k) * e₁.ofLp k) := fun k => by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        h00, h01, h10, h11]
    ring

lemma blockProjMat_comm_A₀ {d : ℕ} {A₀ A₁ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀H : A₀.IsHermitian)
    (B : JordanBlock (Matrix.toEuclideanLin A₀) (Matrix.toEuclideanLin A₁)) :
    A₀ * blockProjMat B = blockProjMat B * A₀ := by
  have hstar_mul : ∀ (v : EuclideanSpace ℂ (Fin d)) (j : Fin d),
      ∑ k : Fin d, star (v.ofLp k) * A₀ k j = star ((A₀ *ᵥ v.ofLp) j) := by
    intro v j
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ => ?_
    have hH : star (A₀ j k) = A₀ k j := by
      have := congrFun (congrFun hA₀H k) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hH, mul_comm]
  cases B with
  | dim1 e a₀ _ _ _ _ hA₀ _ =>
    have heA : A₀ *ᵥ e.ofLp = (a₀ : ℂ) • e.ofLp := congrArg WithLp.ofLp hA₀
    ext i j
    simp only [blockProjMat, Matrix.mul_apply, Matrix.of_apply]
    have hL : ∑ k : Fin d, A₀ i k * (e.ofLp k * star (e.ofLp j)) =
        (A₀ *ᵥ e.ofLp) i * star (e.ofLp j) := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hR : ∑ k : Fin d, e.ofLp i * star (e.ofLp k) * A₀ k j =
        e.ofLp i * star ((A₀ *ᵥ e.ofLp) j) := by
      rw [← hstar_mul e j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hL, hR, heA]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  | dim2 e₀ e₁ c s _ _ _ _ hA₀_0 hA₀_1 _ _ =>
    have he₀A : A₀ *ᵥ e₀.ofLp = (c : ℂ) • e₀.ofLp + (s : ℂ) • e₁.ofLp := congrArg WithLp.ofLp hA₀_0
    have he₁A : A₀ *ᵥ e₁.ofLp = (s : ℂ) • e₀.ofLp - (c : ℂ) • e₁.ofLp := congrArg WithLp.ofLp hA₀_1
    ext i j
    simp only [blockProjMat, Matrix.mul_apply, Matrix.of_apply]
    have hL : ∑ k : Fin d, A₀ i k * (e₀.ofLp k * star (e₀.ofLp j) + e₁.ofLp k * star (e₁.ofLp j)) =
        (A₀ *ᵥ e₀.ofLp) i * star (e₀.ofLp j) + (A₀ *ᵥ e₁.ofLp) i * star (e₁.ofLp j) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Matrix.mulVec, dotProduct, Finset.sum_mul]
      congr 1 <;> (refine Finset.sum_congr rfl fun k _ => by ring)
    have hR : ∑ k : Fin d, (e₀.ofLp i * star (e₀.ofLp k) + e₁.ofLp i * star (e₁.ofLp k)) * A₀ k j =
        e₀.ofLp i * star ((A₀ *ᵥ e₀.ofLp) j) + e₁.ofLp i * star ((A₀ *ᵥ e₁.ofLp) j) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [← hstar_mul e₀ j, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      · rw [← hstar_mul e₁ j, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hL, hR, he₀A, he₁A]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_add, star_sub,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    ring

lemma blockProjMat_comm_A₁ {d : ℕ} {A₀ A₁ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁H : A₁.IsHermitian)
    (B : JordanBlock (Matrix.toEuclideanLin A₀) (Matrix.toEuclideanLin A₁)) :
    A₁ * blockProjMat B = blockProjMat B * A₁ := by
  have hstar_mul : ∀ (v : EuclideanSpace ℂ (Fin d)) (j : Fin d),
      ∑ k : Fin d, star (v.ofLp k) * A₁ k j = star ((A₁ *ᵥ v.ofLp) j) := by
    intro v j
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ => ?_
    have hH : star (A₁ j k) = A₁ k j := by
      have := congrFun (congrFun hA₁H k) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hH, mul_comm]
  cases B with
  | dim1 e _ a₁ _ _ _ _ hA₁ =>
    have heA : A₁ *ᵥ e.ofLp = (a₁ : ℂ) • e.ofLp := congrArg WithLp.ofLp hA₁
    ext i j
    simp only [blockProjMat, Matrix.mul_apply, Matrix.of_apply]
    have hL : ∑ k : Fin d, A₁ i k * (e.ofLp k * star (e.ofLp j)) =
        (A₁ *ᵥ e.ofLp) i * star (e.ofLp j) := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hR : ∑ k : Fin d, e.ofLp i * star (e.ofLp k) * A₁ k j =
        e.ofLp i * star ((A₁ *ᵥ e.ofLp) j) := by
      rw [← hstar_mul e j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hL, hR, heA]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  | dim2 e₀ e₁ c s _ _ _ _ _ _ hA₁_0 hA₁_1 =>
    have he₀A : A₁ *ᵥ e₀.ofLp = (c : ℂ) • e₀.ofLp - (s : ℂ) • e₁.ofLp := congrArg WithLp.ofLp hA₁_0
    have he₁A : A₁ *ᵥ e₁.ofLp = -(s : ℂ) • e₀.ofLp - (c : ℂ) • e₁.ofLp := congrArg WithLp.ofLp hA₁_1
    ext i j
    simp only [blockProjMat, Matrix.mul_apply, Matrix.of_apply]
    have hL : ∑ k : Fin d, A₁ i k * (e₀.ofLp k * star (e₀.ofLp j) + e₁.ofLp k * star (e₁.ofLp j)) =
        (A₁ *ᵥ e₀.ofLp) i * star (e₀.ofLp j) + (A₁ *ᵥ e₁.ofLp) i * star (e₁.ofLp j) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Matrix.mulVec, dotProduct, Finset.sum_mul]
      congr 1 <;> (refine Finset.sum_congr rfl fun k _ => by ring)
    have hR : ∑ k : Fin d, (e₀.ofLp i * star (e₀.ofLp k) + e₁.ofLp i * star (e₁.ofLp k)) * A₁ k j =
        e₀.ofLp i * star ((A₁ *ᵥ e₀.ofLp) j) + e₁.ofLp i * star ((A₁ *ᵥ e₁.ofLp) j) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [← hstar_mul e₀ j, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      · rw [← hstar_mul e₁ j, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hL, hR, he₀A, he₁A]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub, star_neg,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    ring

lemma decomp_projMat_sum {d : ℕ} {A₀ A₁ : Matrix (Fin d) (Fin d) ℂ}
    (D : JordanDecomp (Matrix.toEuclideanLin A₀) (Matrix.toEuclideanLin A₁)) :
    ∑ α : Fin D.blocks.length, blockProjMat (D.blocks[α]) = 1 := by
  ext i j
  have hcomp := congrArg (fun v : EuclideanSpace ℂ (Fin d) => v.ofLp i)
    (D.complete (WithLp.toLp 2 (Pi.single j 1)))
  have hlhs : (∑ α : Fin D.blocks.length, blockProjMat (D.blocks[α])) i j =
      (∑ α : Fin D.blocks.length, (D.blocks[α]).proj (WithLp.toLp 2 (Pi.single j 1))).ofLp i := by
    rw [Matrix.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← blockProjMat_mulVec (D.blocks[α]) (Pi.single j 1) i, Matrix.mulVec_single_one,
        Matrix.col_apply]
  rw [hlhs, hcomp]
  simp [Matrix.one_apply, Pi.single_apply]

lemma decomp_projMat_orth {d : ℕ} {A₀ A₁ : Matrix (Fin d) (Fin d) ℂ}
    (D : JordanDecomp (Matrix.toEuclideanLin A₀) (Matrix.toEuclideanLin A₁))
    {α α' : Fin D.blocks.length} (hne : α ≠ α') :
    blockProjMat (D.blocks[α]) * blockProjMat (D.blocks[α']) = 0 := by
  ext i j
  have h1 := D.orth α α' hne (WithLp.toLp 2 (Pi.single i 1)) (WithLp.toLp 2 (Pi.single j 1))
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h1
  have hlhs : (blockProjMat (D.blocks[α]) * blockProjMat (D.blocks[α'])) i j =
      ∑ k : Fin d, ((D.blocks[α']).proj (WithLp.toLp 2 (Pi.single j 1))).ofLp k *
        star (((D.blocks[α]).proj (WithLp.toLp 2 (Pi.single i 1))).ofLp k) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← blockProjMat_mulVec (D.blocks[α']) (Pi.single j 1) k, Matrix.mulVec_single_one,
        Matrix.col_apply]
    rw [← blockProjMat_mulVec (D.blocks[α]) (Pi.single i 1) k, Matrix.mulVec_single_one,
        Matrix.col_apply]
    have hH := congrFun (congrFun (blockProjMat_isHermitian (D.blocks[α])) i) k
    simp only [Matrix.conjTranspose_apply] at hH
    rw [hH, mul_comm]
  rw [hlhs]
  exact h1

/-! ## Section 3: Per-Block CHSH Bounds (1D×Any and 2D×2D) -/

/-- Helper: any block with a 1D Jordan block on Alice satisfies `|chshExpect ξ A₀ A₁ B₀ B₁| ≤ 2 * frobSq ξ`. -/
lemma block_chsh_dim1_left {dA dB : ℕ}
    {A₀ A₁ : Matrix (Fin dA) (Fin dA) ℂ} {B₀ B₁ : Matrix (Fin dB) (Fin dB) ℂ}
    (hB₀H : B₀.IsHermitian) (hB₀sq : B₀ * B₀ = 1)
    (hB₁H : B₁.IsHermitian) (hB₁sq : B₁ * B₁ = 1)
    (bA : JordanBlock (Matrix.toEuclideanLin A₀) (Matrix.toEuclideanLin A₁))
    (e : EuclideanSpace ℂ (Fin dA)) (a₀ a₁ : ℝ)
    (he : ‖e‖ = 1) (ha₀ : a₀ = 1 ∨ a₀ = -1) (ha₁ : a₁ = 1 ∨ a₁ = -1)
    (hA₀e : Matrix.toEuclideanLin A₀ e = (a₀ : ℂ) • e)
    (hA₁e : Matrix.toEuclideanLin A₁ e = (a₁ : ℂ) • e)
    (hbA : bA = .dim1 e a₀ a₁ he ha₀ ha₁ hA₀e hA₁e)
    (ψ : Matrix (Fin dA) (Fin dB) ℂ) (Q : Matrix (Fin dB) (Fin dB) ℂ) :
    let ξ := blockProjMat bA * ψ * Qᵀ
    |chshExpect ξ A₀ A₁ B₀ B₁| ≤ 2 * frobSq ξ := by
  intro ξ
  have hA₀_act : A₀ * ξ = (a₀ : ℂ) • ξ := by
    have hA₀P : A₀ * blockProjMat bA = (a₀ : ℂ) • blockProjMat bA := by
      subst hbA
      have heA : A₀ *ᵥ e.ofLp = (a₀ : ℂ) • e.ofLp := congrArg WithLp.ofLp hA₀e
      ext i j
      simp only [blockProjMat, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      have hL : ∑ k : Fin dA, A₀ i k * (e.ofLp k * star (e.ofLp j)) =
          (A₀ *ᵥ e.ofLp) i * star (e.ofLp j) := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hL, heA]; simp [mul_assoc]
    dsimp [ξ]
    calc A₀ * (blockProjMat bA * ψ * Qᵀ)
        = (A₀ * blockProjMat bA) * (ψ * Qᵀ) := by simp only [Matrix.mul_assoc]
      _ = ((a₀ : ℂ) • blockProjMat bA) * (ψ * Qᵀ) := by rw [hA₀P]
      _ = (a₀ : ℂ) • (blockProjMat bA * ψ * Qᵀ) := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
  have hA₁_act : A₁ * ξ = (a₁ : ℂ) • ξ := by
    have hA₁P : A₁ * blockProjMat bA = (a₁ : ℂ) • blockProjMat bA := by
      subst hbA
      have heA : A₁ *ᵥ e.ofLp = (a₁ : ℂ) • e.ofLp := congrArg WithLp.ofLp hA₁e
      ext i j
      simp only [blockProjMat, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      have hL : ∑ k : Fin dA, A₁ i k * (e.ofLp k * star (e.ofLp j)) =
          (A₁ *ᵥ e.ofLp) i * star (e.ofLp j) := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hL, heA]; simp [mul_assoc]
    dsimp [ξ]
    calc A₁ * (blockProjMat bA * ψ * Qᵀ)
        = (A₁ * blockProjMat bA) * (ψ * Qᵀ) := by simp only [Matrix.mul_assoc]
      _ = ((a₁ : ℂ) • blockProjMat bA) * (ψ * Qᵀ) := by rw [hA₁P]
      _ = (a₁ : ℂ) • (blockProjMat bA * ψ * Qᵀ) := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
  have hbipA₀ : ∀ B, bipExpect ξ A₀ B = a₀ * bipExpect ξ 1 B := fun B => by
    unfold bipExpect
    rw [Matrix.mul_assoc ξᴴ A₀ ξ, hA₀_act, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Matrix.mul_one]
  have hbipA₁ : ∀ B, bipExpect ξ A₁ B = a₁ * bipExpect ξ 1 B := fun B => by
    unfold bipExpect
    rw [Matrix.mul_assoc ξᴴ A₁ ξ, hA₁_act, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Matrix.mul_one]
  have hS : chshExpect ξ A₀ A₁ B₀ B₁ =
      (a₀ + a₁) * bipExpect ξ 1 B₀ + (a₀ - a₁) * bipExpect ξ 1 B₁ := by
    unfold chshExpect; rw [hbipA₀ B₀, hbipA₀ B₁, hbipA₁ B₀, hbipA₁ B₁]; ring
  rw [hS]
  have hB₀ := abs_bipExpect_one_left ξ B₀ hB₀H hB₀sq
  have hB₁ := abs_bipExpect_one_left ξ B₁ hB₁H hB₁sq
  rcases ha₀ with rfl | rfl <;> rcases ha₁ with rfl | rfl
  · simp only [show (1 : ℝ) + 1 = 2 by norm_num, sub_self, zero_mul, add_zero, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  · simp only [show (1 : ℝ) + -1 = 0 by norm_num, show (1 : ℝ) - -1 = 2 by norm_num, zero_mul,
      zero_add, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  · simp only [show (-1 : ℝ) + 1 = 0 by norm_num, show (-1 : ℝ) - 1 = -2 by norm_num, zero_mul,
      zero_add, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  · simp only [show (-1 : ℝ) + -1 = -2 by norm_num, sub_self, zero_mul, add_zero, abs_mul,
      abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith

/-- Symmetric helper: any block with a 1D Jordan block on Bob satisfies `|chshExpect ξ A₀ A₁ B₀ B₁| ≤ 2 * frobSq ξ`. -/
lemma block_chsh_dim1_right {dA dB : ℕ}
    {A₀ A₁ : Matrix (Fin dA) (Fin dA) ℂ} {B₀ B₁ : Matrix (Fin dB) (Fin dB) ℂ}
    (hA₀H : A₀.IsHermitian) (hA₀sq : A₀ * A₀ = 1)
    (hA₁H : A₁.IsHermitian) (hA₁sq : A₁ * A₁ = 1)
    (bB : JordanBlock (Matrix.toEuclideanLin B₀) (Matrix.toEuclideanLin B₁))
    (f : EuclideanSpace ℂ (Fin dB)) (b₀ b₁ : ℝ)
    (hf : ‖f‖ = 1) (hb₀ : b₀ = 1 ∨ b₀ = -1) (hb₁ : b₁ = 1 ∨ b₁ = -1)
    (hB₀f : Matrix.toEuclideanLin B₀ f = (b₀ : ℂ) • f)
    (hB₁f : Matrix.toEuclideanLin B₁ f = (b₁ : ℂ) • f)
    (hbB : bB = .dim1 f b₀ b₁ hf hb₀ hb₁ hB₀f hB₁f)
    (ψ : Matrix (Fin dA) (Fin dB) ℂ) (P : Matrix (Fin dA) (Fin dA) ℂ) :
    let ξ := P * ψ * (blockProjMat bB)ᵀ
    |chshExpect ξ A₀ A₁ B₀ B₁| ≤ 2 * frobSq ξ := by
  intro ξ
  have hQ_act : ∀ (B : Matrix (Fin dB) (Fin dB) ℂ) (b : ℝ),
      Matrix.toEuclideanLin B f = (b : ℂ) • f →
      (blockProjMat bB)ᵀ * Bᵀ = (b : ℂ) • (blockProjMat bB)ᵀ := by
    intro B b hBf
    subst hbB
    have hfB : B *ᵥ f.ofLp = (b : ℂ) • f.ofLp := congrArg WithLp.ofLp hBf
    have hBP : B * blockProjMat (.dim1 f b₀ b₁ hf hb₀ hb₁ hB₀f hB₁f) =
        (b : ℂ) • blockProjMat (.dim1 f b₀ b₁ hf hb₀ hb₁ hB₀f hB₁f) := by
      ext i j
      simp only [blockProjMat, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      have hL : ∑ k : Fin dB, B i k * (f.ofLp k * star (f.ofLp j)) =
          (B *ᵥ f.ofLp) i * star (f.ofLp j) := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hL, hfB]; simp [mul_assoc]
    rw [← Matrix.transpose_mul, hBP, Matrix.transpose_smul]
  have hB₀_act : ξ * B₀ᵀ = (b₀ : ℂ) • ξ := by
    dsimp [ξ]; rw [Matrix.mul_assoc, hQ_act B₀ b₀ hB₀f, Matrix.mul_smul]
    ext i j; simp [Complex.real_smul]
  have hB₁_act : ξ * B₁ᵀ = (b₁ : ℂ) • ξ := by
    dsimp [ξ]; rw [Matrix.mul_assoc, hQ_act B₁ b₁ hB₁f, Matrix.mul_smul]
    ext i j; simp [Complex.real_smul]
  have hbipB₀ : ∀ A, bipExpect ξ A B₀ = b₀ * bipExpect ξ A 1 := fun A => by
    unfold bipExpect
    rw [Matrix.mul_assoc (ξᴴ * A) ξ B₀ᵀ, hB₀_act, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Matrix.transpose_one, Matrix.mul_one]
  have hbipB₁ : ∀ A, bipExpect ξ A B₁ = b₁ * bipExpect ξ A 1 := fun A => by
    unfold bipExpect
    rw [Matrix.mul_assoc (ξᴴ * A) ξ B₁ᵀ, hB₁_act, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Matrix.transpose_one, Matrix.mul_one]
  have hS : chshExpect ξ A₀ A₁ B₀ B₁ =
      (b₀ + b₁) * bipExpect ξ A₀ 1 + (b₀ - b₁) * bipExpect ξ A₁ 1 := by
    unfold chshExpect; rw [hbipB₀ A₀, hbipB₁ A₀, hbipB₀ A₁, hbipB₁ A₁]; ring
  rw [hS]
  have hA₀ := abs_bipExpect_one_right ξ A₀ hA₀H hA₀sq
  have hA₁ := abs_bipExpect_one_right ξ A₁ hA₁H hA₁sq
  rcases hb₀ with rfl | rfl <;> rcases hb₁ with rfl | rfl
  · simp only [show (1 : ℝ) + 1 = 2 by norm_num, sub_self, zero_mul, add_zero, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  · simp only [show (1 : ℝ) + -1 = 0 by norm_num, show (1 : ℝ) - -1 = 2 by norm_num, zero_mul,
      zero_add, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  · simp only [show (-1 : ℝ) + 1 = 0 by norm_num, show (-1 : ℝ) - 1 = -2 by norm_num, zero_mul,
      zero_add, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  · simp only [show (-1 : ℝ) + -1 = -2 by norm_num, sub_self, zero_mul, add_zero, abs_mul,
      abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith

/-- Helper: 2D×2D Jordan block reduces directly to `two_qubit_matrix_chsh_bound`. -/
lemma block_chsh_dim2_dim2 {dA dB : ℕ}
    {A₀ A₁ : Matrix (Fin dA) (Fin dA) ℂ} {B₀ B₁ : Matrix (Fin dB) (Fin dB) ℂ}
    (bA : JordanBlock (Matrix.toEuclideanLin A₀) (Matrix.toEuclideanLin A₁))
    (bB : JordanBlock (Matrix.toEuclideanLin B₀) (Matrix.toEuclideanLin B₁))
    (e₀ e₁ : EuclideanSpace ℂ (Fin dA)) (cA sA : ℝ)
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (hAe_orth : inner ℂ e₀ e₁ = 0) (hAcs : cA ^ 2 + sA ^ 2 = 1)
    (hA₀_0 : Matrix.toEuclideanLin A₀ e₀ = (cA : ℂ) • e₀ + (sA : ℂ) • e₁)
    (hA₀_1 : Matrix.toEuclideanLin A₀ e₁ = (sA : ℂ) • e₀ - (cA : ℂ) • e₁)
    (hA₁_0 : Matrix.toEuclideanLin A₁ e₀ = (cA : ℂ) • e₀ - (sA : ℂ) • e₁)
    (hA₁_1 : Matrix.toEuclideanLin A₁ e₁ = -(sA : ℂ) • e₀ - (cA : ℂ) • e₁)
    (hbA : bA = .dim2 e₀ e₁ cA sA he₀ he₁ hAe_orth hAcs hA₀_0 hA₀_1 hA₁_0 hA₁_1)
    (f₀ f₁ : EuclideanSpace ℂ (Fin dB)) (cB sB : ℝ)
    (hf₀ : ‖f₀‖ = 1) (hf₁ : ‖f₁‖ = 1) (hBf_orth : inner ℂ f₀ f₁ = 0) (hBcs : cB ^ 2 + sB ^ 2 = 1)
    (hB₀_0 : Matrix.toEuclideanLin B₀ f₀ = (cB : ℂ) • f₀ + (sB : ℂ) • f₁)
    (hB₀_1 : Matrix.toEuclideanLin B₀ f₁ = (sB : ℂ) • f₀ - (cB : ℂ) • f₁)
    (hB₁_0 : Matrix.toEuclideanLin B₁ f₀ = (cB : ℂ) • f₀ - (sB : ℂ) • f₁)
    (hB₁_1 : Matrix.toEuclideanLin B₁ f₁ = -(sB : ℂ) • f₀ - (cB : ℂ) • f₁)
    (hbB : bB = .dim2 f₀ f₁ cB sB hf₀ hf₁ hBf_orth hBcs hB₀_0 hB₀_1 hB₁_0 hB₁_1)
    (ψ : Matrix (Fin dA) (Fin dB) ℂ)
    (u : Fin dA → ℂ) (v : Fin dB → ℂ) (γ : ℂ) :
    let P := blockProjMat bA
    let Q := blockProjMat bB
    let ξ := P * ψ * Qᵀ
    let φ := P * (γ • Matrix.of fun i j => u i * v j) * Qᵀ
    let w := frobSq ξ
    let q := if w = 0 then 0
             else if toVec φ = 0 then 1
             else 1 - ‖inner ℂ (toVec φ) (toVec ξ)‖ ^ 2 / (‖toVec φ‖ ^ 2 * w)
    |chshExpect ξ A₀ A₁ B₀ B₁| ≤ w * chshCeil q := by
  intro P Q ξ φ w q
  subst hbA hbB
  -- Build isometries E : dA × 2 (columns e₀, e₁) and F : dB × 2 (columns f₀, f₁).
  let E : Matrix (Fin dA) (Fin 2) ℂ := Matrix.of fun i r => if r = 0 then e₀.ofLp i else e₁.ofLp i
  let F : Matrix (Fin dB) (Fin 2) ℂ := Matrix.of fun j s => if s = 0 then f₀.ofLp j else f₁.ofLp j
  have hE_iso : Eᴴ * E = 1 := by
    have h00 : ∑ k : Fin dA, star (e₀.ofLp k) * e₀.ofLp k = 1 := by
      have h1 : inner ℂ e₀ e₀ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1; exact h1
    have h11 : ∑ k : Fin dA, star (e₁.ofLp k) * e₁.ofLp k = 1 := by
      have h1 : inner ℂ e₁ e₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1; exact h1
    have h01 : ∑ k : Fin dA, star (e₀.ofLp k) * e₁.ofLp k = 0 := by
      have h1 := hAe_orth
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1; exact h1
    have h10 : ∑ k : Fin dA, star (e₁.ofLp k) * e₀.ofLp k = 0 := by
      have h1 : inner ℂ e₁ e₀ = 0 := by rw [← inner_conj_symm, hAe_orth]; simp
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1; exact h1
    ext r s; fin_cases r <;> fin_cases s <;>
      simpa [E, Matrix.mul_apply, Matrix.conjTranspose_apply] using
        (by first | exact h00 | exact h01 | exact h10 | exact h11)
  have hF_iso : Fᴴ * F = 1 := by
    have h00 : ∑ k : Fin dB, star (f₀.ofLp k) * f₀.ofLp k = 1 := by
      have h1 : inner ℂ f₀ f₀ = 1 := by rw [inner_self_eq_norm_sq_to_K, hf₀]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1; exact h1
    have h11 : ∑ k : Fin dB, star (f₁.ofLp k) * f₁.ofLp k = 1 := by
      have h1 : inner ℂ f₁ f₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, hf₁]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1; exact h1
    have h01 : ∑ k : Fin dB, star (f₀.ofLp k) * f₁.ofLp k = 0 := by
      have h1 := hBf_orth
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1; exact h1
    have h10 : ∑ k : Fin dB, star (f₁.ofLp k) * f₀.ofLp k = 0 := by
      have h1 : inner ℂ f₁ f₀ = 0 := by rw [← inner_conj_symm, hBf_orth]; simp
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1; exact h1
    ext r s; fin_cases r <;> fin_cases s <;>
      simpa [F, Matrix.mul_apply, Matrix.conjTranspose_apply] using
        (by first | exact h00 | exact h01 | exact h10 | exact h11)
  have hP_eq : P = E * Eᴴ := by
    ext i j; simp [P, blockProjMat, E, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hQ_eq : Q = F * Fᴴ := by
    ext i j; simp [Q, blockProjMat, F, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  -- Pullback 2×2 matrix M_raw := Eᴴ * ψ * Fᴴᵀ.
  set M_raw : Matrix (Fin 2) (Fin 2) ℂ := Eᴴ * ψ * (Fᴴ)ᵀ
  have hξ_eq : ξ = E * M_raw * Fᵀ := by
    dsimp [ξ, M_raw]
    rw [hP_eq, hQ_eq, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hw_eq : w = ∑ r : Fin 2, ∑ s : Fin 2, ‖M_raw r s‖ ^ 2 := by
    dsimp [w]
    rw [frobSq_eq_trace, hξ_eq, trace_iso_inner E F M_raw M_raw hE_iso hF_iso, ← frobSq_eq_trace]
    rfl
  -- Handle w = 0 trivially.
  by_cases hw0 : w = 0
  · have hξ0 : ξ = 0 := by
      ext i j
      have hle : ‖ξ i j‖ ^ 2 ≤ 0 := by
        have h1 := Finset.single_le_sum (f := fun j' : Fin dB => ‖ξ i j'‖ ^ 2)
          (fun j' _ => sq_nonneg _) (Finset.mem_univ j)
        have h2 := Finset.single_le_sum (f := fun i' : Fin dA => ∑ j' : Fin dB, ‖ξ i' j'‖ ^ 2)
          (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg _) (Finset.mem_univ i)
        have : frobSq ξ = 0 := hw0
        dsimp [frobSq] at this; linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    have hch0 : chshExpect ξ A₀ A₁ B₀ B₁ = 0 := by
      simp [chshExpect, bipExpect, hξ0]
    rw [hch0, hw0, abs_zero, zero_mul]
  · have hw_pos : 0 < w := lt_of_le_of_ne (frobSq_nonneg ξ) (Ne.symm hw0)
    -- Define the 2×2 traceless Hermitian involutions A₀_2, A₁_2, B₀_2, B₁_2.
    let A₀_2 : Matrix (Fin 2) (Fin 2) ℂ := ![![(cA : ℂ), (sA : ℂ)], ![(sA : ℂ), -(cA : ℂ)]]
    let A₁_2 : Matrix (Fin 2) (Fin 2) ℂ := ![![(cA : ℂ), -(sA : ℂ)], ![-(sA : ℂ), -(cA : ℂ)]]
    let B₀_2 : Matrix (Fin 2) (Fin 2) ℂ := ![![(cB : ℂ), (sB : ℂ)], ![(sB : ℂ), -(cB : ℂ)]]
    let B₁_2 : Matrix (Fin 2) (Fin 2) ℂ := ![![(cB : ℂ), -(sB : ℂ)], ![-(sB : ℂ), -(cB : ℂ)]]
    have hfin2 : ∀ r : Fin 2, r = 0 ∨ r = 1 := fun r => by omega
    have hPA : ∀ (c s : ℝ), c ^ 2 + s ^ 2 = 1 →
        let X : Matrix (Fin 2) (Fin 2) ℂ := ![![(c : ℂ), (s : ℂ)], ![(s : ℂ), -(c : ℂ)]]
        X.IsHermitian ∧ X * X = 1 ∧ Matrix.trace X = 0 := by
      intro c s hcs X
      have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
      refine ⟨?_, ?_, ?_⟩
      · ext i j
        rw [Matrix.conjTranspose_apply]
        rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;> simp [X]
      · ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
          simp only [X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
            Fin.isValue, ↓reduceIte, Fin.reduceEq]
        · linear_combination hcsC
        · ring
        · ring
        · linear_combination hcsC
      · rw [Matrix.trace, Fin.sum_univ_two]; change (c : ℂ) + -(c : ℂ) = 0; ring
    have hA₀_props := hPA cA sA hAcs
    have hA₁_props := hPA cA (-sA) (by linarith)
    have hB₀_props := hPA cB sB hBcs
    have hB₁_props := hPA cB (-sB) (by linarith)
    -- Verify A₀ * E = E * A₀_2, A₁ * E = E * A₁_2, B₀ * F = F * B₀_2, B₁ * F = F * B₁_2.
    have hAE₀ : A₀ * E = E * A₀_2 := by
      ext i r; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
      rcases hfin2 r with rfl | rfl
      · have h1 : ∑ k, A₀ i k * e₀.ofLp k = (cA : ℂ) * e₀.ofLp i + (sA : ℂ) * e₁.ofLp i := by
          simpa [Matrix.mulVec, dotProduct] using congrFun (congrArg WithLp.ofLp hA₀_0) i
        simp only [E, A₀_2, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [h1]; ring
      · have h1 : ∑ k, A₀ i k * e₁.ofLp k = (sA : ℂ) * e₀.ofLp i - (cA : ℂ) * e₁.ofLp i := by
          simpa [Matrix.mulVec, dotProduct] using congrFun (congrArg WithLp.ofLp hA₀_1) i
        simp only [E, A₀_2, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [h1]; ring
    have hAE₁ : A₁ * E = E * A₁_2 := by
      ext i r; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
      rcases hfin2 r with rfl | rfl
      · have h1 : ∑ k, A₁ i k * e₀.ofLp k = (cA : ℂ) * e₀.ofLp i - (sA : ℂ) * e₁.ofLp i := by
          simpa [Matrix.mulVec, dotProduct] using congrFun (congrArg WithLp.ofLp hA₁_0) i
        simp only [E, A₁_2, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [h1]; ring
      · have h1 : ∑ k, A₁ i k * e₁.ofLp k = -(sA : ℂ) * e₀.ofLp i - (cA : ℂ) * e₁.ofLp i := by
          simpa [Matrix.mulVec, dotProduct] using congrFun (congrArg WithLp.ofLp hA₁_1) i
        simp only [E, A₁_2, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [h1]; ring
    have hBF₀ : B₀ * F = F * B₀_2 := by
      ext j s; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
      rcases hfin2 s with rfl | rfl
      · have h1 : ∑ k, B₀ j k * f₀.ofLp k = (cB : ℂ) * f₀.ofLp j + (sB : ℂ) * f₁.ofLp j := by
          simpa [Matrix.mulVec, dotProduct] using congrFun (congrArg WithLp.ofLp hB₀_0) j
        simp only [F, B₀_2, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [h1]; ring
      · have h1 : ∑ k, B₀ j k * f₁.ofLp k = (sB : ℂ) * f₀.ofLp j - (cB : ℂ) * f₁.ofLp j := by
          simpa [Matrix.mulVec, dotProduct] using congrFun (congrArg WithLp.ofLp hB₀_1) j
        simp only [F, B₀_2, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [h1]; ring
    have hBF₁ : B₁ * F = F * B₁_2 := by
      ext j s; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
      rcases hfin2 s with rfl | rfl
      · have h1 : ∑ k, B₁ j k * f₀.ofLp k = (cB : ℂ) * f₀.ofLp j - (sB : ℂ) * f₁.ofLp j := by
          simpa [Matrix.mulVec, dotProduct] using congrFun (congrArg WithLp.ofLp hB₁_0) j
        simp only [F, B₁_2, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [h1]; ring
      · have h1 : ∑ k, B₁ j k * f₁.ofLp k = -(sB : ℂ) * f₀.ofLp j - (cB : ℂ) * f₁.ofLp j := by
          simpa [Matrix.mulVec, dotProduct] using congrFun (congrArg WithLp.ofLp hB₁_1) j
        simp only [F, B₁_2, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [h1]; ring
    -- Express bipExpect ξ A B as bipExpect M_raw A_2 B_2!
    have hbip_red : ∀ (A : Matrix (Fin dA) (Fin dA) ℂ) (A2 : Matrix (Fin 2) (Fin 2) ℂ)
        (B : Matrix (Fin dB) (Fin dB) ℂ) (B2 : Matrix (Fin 2) (Fin 2) ℂ),
        A * E = E * A2 → B * F = F * B2 →
        bipExpect ξ A B = bipExpect M_raw A2 B2 := by
      intro A A2 B B2 hAE hBF
      unfold bipExpect
      rw [hξ_eq, trace_iso_bip E F M_raw A A2 B B2 hE_iso hF_iso hAE hBF]
    -- Normalize M := (√w)⁻¹ • M_raw.
    set sw : ℝ := Real.sqrt w
    have hsw_pos : 0 < sw := Real.sqrt_pos.mpr hw_pos
    have hsw_ne : (sw : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsw_pos)
    have hsw_sq : sw ^ 2 = w := Real.sq_sqrt (le_of_lt hw_pos)
    set M : Matrix (Fin 2) (Fin 2) ℂ := ((sw : ℂ)⁻¹) • M_raw
    have hM_norm : ∑ r : Fin 2, ∑ s : Fin 2, ‖M r s‖ ^ 2 = 1 := by
      have hterm : ∀ r s : Fin 2, ‖M r s‖ ^ 2 = (sw ^ 2)⁻¹ * ‖M_raw r s‖ ^ 2 := fun r s => by
        dsimp [M]
        rw [norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt hsw_pos), mul_pow, inv_pow]
      simp_rw [hterm, ← Finset.mul_sum, ← hw_eq, hsw_sq]
      exact inv_mul_cancel₀ (ne_of_gt hw_pos)
    have hM_raw_eq : M_raw = (sw : ℂ) • M := by
      ext r s
      simp only [M, Matrix.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hsw_ne, one_mul]
    have hS_scale : chshExpect ξ A₀ A₁ B₀ B₁ =
        w * (∑ r : Fin 2, ∑ s : Fin 2, ∑ r' : Fin 2, ∑ s' : Fin 2,
          star (M r s) *
            (A₀_2 r r' * (B₀_2 s s' + B₁_2 s s') + A₁_2 r r' * (B₀_2 s s' - B₁_2 s s')) *
            M r' s').re := by
      have hbip_scale : ∀ (c : ℝ) (N A2 B2 : Matrix (Fin 2) (Fin 2) ℂ),
          bipExpect ((c : ℂ) • N) A2 B2 = c ^ 2 * bipExpect N A2 B2 := fun c N A2 B2 => by
        unfold bipExpect
        have hc2 : (c : ℂ) * (c : ℂ) = ((c ^ 2 : ℝ) : ℂ) := by rw [← sq]; exact_mod_cast rfl
        simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, Matrix.trace_smul, smul_eq_mul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hbip_M : ∀ A2 B2, bipExpect M_raw A2 B2 = w * bipExpect M A2 B2 := fun A2 B2 => by
        rw [hM_raw_eq, hbip_scale sw M A2 B2, hsw_sq]
      unfold chshExpect
      rw [hbip_red A₀ A₀_2 B₀ B₀_2 hAE₀ hBF₀, hbip_red A₀ A₀_2 B₁ B₁_2 hAE₀ hBF₁,
          hbip_red A₁ A₁_2 B₀ B₀_2 hAE₁ hBF₀, hbip_red A₁ A₁_2 B₁ B₁_2 hAE₁ hBF₁,
          hbip_M, hbip_M, hbip_M, hbip_M]
      have : w * bipExpect M A₀_2 B₀_2 + w * bipExpect M A₀_2 B₁_2 +
          w * bipExpect M A₁_2 B₀_2 - w * bipExpect M A₁_2 B₁_2 =
          w * chshExpect M A₀_2 A₁_2 B₀_2 B₁_2 := by unfold chshExpect; ring
      rw [this, chshExpect_two_qubit_eq]
    rw [hS_scale, abs_mul, abs_of_nonneg (le_of_lt hw_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hw_pos)
    -- Apply two_qubit_matrix_chsh_bound with the projected product state (or arbitrary unit product state if φ = 0).
    have hA₁_norm : A₁_2 = ![![(cA : ℂ), ((-sA : ℝ) : ℂ)], ![((-sA : ℝ) : ℂ), -(cA : ℂ)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₁_2]
    have hB₁_norm : B₁_2 = ![![(cB : ℂ), ((-sB : ℝ) : ℂ)], ![((-sB : ℝ) : ℂ), -(cB : ℂ)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B₁_2]
    have hA₁_H : A₁_2.IsHermitian := by rw [hA₁_norm]; exact hA₁_props.1
    have hA₁_sq : A₁_2 * A₁_2 = 1 := by rw [hA₁_norm]; exact hA₁_props.2.1
    have hA₁_tr : Matrix.trace A₁_2 = 0 := by rw [hA₁_norm]; exact hA₁_props.2.2
    have hB₁_H : B₁_2.IsHermitian := by rw [hB₁_norm]; exact hB₁_props.1
    have hB₁_sq : B₁_2 * B₁_2 = 1 := by rw [hB₁_norm]; exact hB₁_props.2.1
    have hB₁_tr : Matrix.trace B₁_2 = 0 := by rw [hB₁_norm]; exact hB₁_props.2.2
    by_cases hφ0 : toVec φ = 0
    · -- q = 1, so any unit product state (![1,0], ![1,0]) satisfies 1 - 1 = 0 ≤ ‖...‖²!
      have hq1 : q = 1 := by dsimp [q]; simp [hw0, hφ0]
      rw [hq1]
      exact two_qubit_matrix_chsh_bound M hM_norm A₀_2 A₁_2 B₀_2 B₁_2
        hA₀_props.1 hA₀_props.2.1 hA₀_props.2.2 hA₁_H hA₁_sq hA₁_tr
        hB₀_props.1 hB₀_props.2.1 hB₀_props.2.2 hB₁_H hB₁_sq hB₁_tr
        1 (by norm_num) ![1, 0] ![1, 0] (by simp [Fin.sum_univ_two]) (by simp [Fin.sum_univ_two])
        (by linarith [sq_nonneg ‖∑ a : Fin 2, ∑ b : Fin 2, star ((![1, 0] : Fin 2 → ℂ) a * (![1, 0] : Fin 2 → ℂ) b) * M a b‖])
    · -- φ ≠ 0: pull back u_2 = Eᴴ *ᵥ u, v_2 = Fᴴ *ᵥ v (both nonzero!) and normalize them!
      set u2 : Fin 2 → ℂ := Eᴴ *ᵥ u
      set v2 : Fin 2 → ℂ := Fᴴ *ᵥ v
      have hφ_eq : φ = E * (γ • Matrix.of fun r s => u2 r * v2 s) * Fᵀ := by
        have hpull : Eᴴ * (Matrix.of fun i j => u i * v j) * (Fᴴ)ᵀ =
            Matrix.of fun r s => u2 r * v2 s := by
          ext r s
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
            Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, u2, v2]
          rw [Finset.sum_mul]
          have h1 : ∀ l : Fin dB, (∑ k : Fin dA, star (E k r) * (u k * v l)) * star (F l s) =
              ∑ k : Fin dA, star (E k r) * u k * (star (F l s) * v l) := fun l => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
        dsimp [φ]
        rw [hP_eq, hQ_eq, Matrix.transpose_mul]
        calc E * Eᴴ * (γ • Matrix.of fun i j => u i * v j) * ((Fᴴ)ᵀ * Fᵀ)
            = E * (γ • (Eᴴ * (Matrix.of fun i j => u i * v j) * (Fᴴ)ᵀ)) * Fᵀ := by
                rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
                simp only [Matrix.mul_assoc]
          _ = E * (γ • Matrix.of fun r s => u2 r * v2 s) * Fᵀ := by rw [hpull]
      -- Pull back inner product and norm of φ using Eᴴ E = 1 and Fᴴ F = 1.
      set Φ2 : Matrix (Fin 2) (Fin 2) ℂ := γ • Matrix.of fun r s => u2 r * v2 s
      have hφ_norm_eq : ‖toVec φ‖ ^ 2 = ‖γ‖ ^ 2 * (∑ r : Fin 2, ‖u2 r‖ ^ 2) * (∑ s : Fin 2, ‖v2 s‖ ^ 2) := by
        rw [norm_toVec_sq, frobSq_eq_trace, hφ_eq, trace_iso_inner E F Φ2 Φ2 hE_iso hF_iso,
            ← frobSq_eq_trace, frobSq]
        simp only [Φ2, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, norm_mul, mul_pow,
          Fin.sum_univ_two]
        ring
      have hinner_eq : inner ℂ (toVec φ) (toVec ξ) =
          star γ * (sw : ℂ) * ∑ r : Fin 2, ∑ s : Fin 2, star (u2 r * v2 s) * M r s := by
        rw [inner_toVec]
        have htr_in : ∑ i : Fin dA, ∑ j : Fin dB, star (φ i j) * ξ i j = Matrix.trace (φᴴ * ξ) := by
          rw [Matrix.trace, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [htr_in, hφ_eq, hξ_eq, trace_iso_inner E F Φ2 M_raw hE_iso hF_iso, hM_raw_eq]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Φ2, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, star_mul', Fin.sum_univ_two]
        ring
      have hφ_pos : 0 < ‖toVec φ‖ ^ 2 := by positivity
      have hγ_pos : 0 < ‖γ‖ ^ 2 := by
        by_contra h; push Not at h
        have h0 : ‖γ‖ ^ 2 = 0 := le_antisymm h (sq_nonneg _)
        rw [h0, zero_mul, zero_mul] at hφ_norm_eq; linarith
      have hu2_pos : 0 < ∑ r : Fin 2, ‖u2 r‖ ^ 2 := by
        by_contra h; push Not at h
        have h0 : ∑ r : Fin 2, ‖u2 r‖ ^ 2 = 0 :=
          le_antisymm h (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [h0, mul_zero, zero_mul] at hφ_norm_eq; linarith
      have hv2_pos : 0 < ∑ s : Fin 2, ‖v2 s‖ ^ 2 := by
        by_contra h; push Not at h
        have h0 : ∑ s : Fin 2, ‖v2 s‖ ^ 2 = 0 :=
          le_antisymm h (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [h0, mul_zero] at hφ_norm_eq; linarith
      set nu := Real.sqrt (∑ r : Fin 2, ‖u2 r‖ ^ 2)
      set nv := Real.sqrt (∑ s : Fin 2, ‖v2 s‖ ^ 2)
      have hnu_pos : 0 < nu := Real.sqrt_pos.mpr hu2_pos
      have hnv_pos : 0 < nv := Real.sqrt_pos.mpr hv2_pos
      have hnu_sq : nu ^ 2 = ∑ r : Fin 2, ‖u2 r‖ ^ 2 := Real.sq_sqrt (le_of_lt hu2_pos)
      have hnv_sq : nv ^ 2 = ∑ s : Fin 2, ‖v2 s‖ ^ 2 := Real.sq_sqrt (le_of_lt hv2_pos)
      set x : Fin 2 → ℂ := fun r => ((nu : ℂ)⁻¹) * u2 r
      set y : Fin 2 → ℂ := fun s => ((nv : ℂ)⁻¹) * v2 s
      have hx_norm : ∑ r : Fin 2, ‖x r‖ ^ 2 = 1 := by
        have h1 : ∀ r, ‖x r‖ ^ 2 = (nu ^ 2)⁻¹ * ‖u2 r‖ ^ 2 := fun r => by
          dsimp [x]; rw [norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt hnu_pos), mul_pow, inv_pow]
        simp_rw [h1, ← Finset.mul_sum, hnu_sq]
        exact inv_mul_cancel₀ (ne_of_gt hu2_pos)
      have hy_norm : ∑ s : Fin 2, ‖y s‖ ^ 2 = 1 := by
        have h1 : ∀ s, ‖y s‖ ^ 2 = (nv ^ 2)⁻¹ * ‖v2 s‖ ^ 2 := fun s => by
          dsimp [y]; rw [norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt hnv_pos), mul_pow, inv_pow]
        simp_rw [h1, ← Finset.mul_sum, hnv_sq]
        exact inv_mul_cancel₀ (ne_of_gt hv2_pos)
      have hov_eq : 1 - q = ‖∑ r : Fin 2, ∑ s : Fin 2, star (x r * y s) * M r s‖ ^ 2 := by
        have hq_def : q = 1 - ‖inner ℂ (toVec φ) (toVec ξ)‖ ^ 2 / (‖toVec φ‖ ^ 2 * w) := by
          dsimp [q]; simp [hw0, hφ0]
        rw [hq_def, sub_sub_cancel, hinner_eq, hφ_norm_eq]
        have hxy_sum : ∑ r : Fin 2, ∑ s : Fin 2, star (x r * y s) * M r s =
            ((nu : ℂ)⁻¹ * (nv : ℂ)⁻¹) * ∑ r : Fin 2, ∑ s : Fin 2, star (u2 r * v2 s) * M r s := by
          dsimp [x, y]
          simp only [Fin.sum_univ_two, map_mul, map_inv₀, Complex.conj_ofReal]
          ring
        rw [hxy_sum]
        simp only [norm_mul, norm_star, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hsw_pos), Real.norm_of_nonneg (le_of_lt hnu_pos),
          Real.norm_of_nonneg (le_of_lt hnv_pos), mul_pow, inv_pow, hsw_sq, hnu_sq, hnv_sq]
        have hne1 : ‖γ‖ ≠ 0 := by intro h; rw [h] at hγ_pos; norm_num at hγ_pos
        have hne2 : (∑ r : Fin 2, ‖u2 r‖ ^ 2) ≠ 0 := ne_of_gt hu2_pos
        have hne3 : (∑ s : Fin 2, ‖v2 s‖ ^ 2) ≠ 0 := ne_of_gt hv2_pos
        have hne4 : w ≠ 0 := ne_of_gt hw_pos
        field_simp [hne1, hne2, hne3, hne4]
      have hq_nn : 0 ≤ q := by
        have hq_def : q = 1 - ‖inner ℂ (toVec φ) (toVec ξ)‖ ^ 2 / (‖toVec φ‖ ^ 2 * w) := by
          dsimp [q]; simp [hw0, hφ0]
        rw [hq_def]
        have hcs : ‖inner ℂ (toVec φ) (toVec ξ)‖ ^ 2 ≤ ‖toVec φ‖ ^ 2 * w := by
          dsimp [w]; rw [← norm_toVec_sq ξ, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
        have hdiv : ‖inner ℂ (toVec φ) (toVec ξ)‖ ^ 2 / (‖toVec φ‖ ^ 2 * w) ≤ 1 :=
          (div_le_one (mul_pos hφ_pos hw_pos)).mpr hcs
        linarith
      exact two_qubit_matrix_chsh_bound M hM_norm A₀_2 A₁_2 B₀_2 B₁_2
        hA₀_props.1 hA₀_props.2.1 hA₀_props.2.2 hA₁_H hA₁_sq hA₁_tr
        hB₀_props.1 hB₀_props.2.1 hB₀_props.2.2 hB₁_H hB₁_sq hB₁_tr
        q hq_nn x y hx_norm hy_norm (le_of_eq hov_eq)

/-! ## Section 4: Arbitrary-Dimension Bipartite CHSH Ceiling (Involutions, Contractions & POVMs) -/

/-- **Arbitrary-Dimension Bipartite CHSH Ceiling for Hermitian Involutions (No Block/Bloch Hypotheses):**
For ANY finite dimensions `dA, dB`, ANY normalized pure state `ψ : Matrix (Fin dA) (Fin dB) ℂ`,
ANY Hermitian involutions `A₀, A₁ ∈ M_{dA}(ℂ)` and `B₀, B₁ ∈ M_{dB}(ℂ)`, and ANY unit product
state `u ⊗ v` with overlap `‖⟨u ⊗ v, ψ⟩‖² ≥ 1 - p` (`0 ≤ p`):
`|chshExpect ψ A₀ A₁ B₀ B₁| ≤ chshCeil p`. -/
theorem arbitrary_dim_involution_chsh_bound {dA dB : ℕ}
    (ψ : Matrix (Fin dA) (Fin dB) ℂ) (hψ : frobSq ψ = 1)
    (A₀ A₁ : Matrix (Fin dA) (Fin dA) ℂ) (B₀ B₁ : Matrix (Fin dB) (Fin dB) ℂ)
    (hA₀H : A₀.IsHermitian) (hA₀sq : A₀ * A₀ = 1)
    (hA₁H : A₁.IsHermitian) (hA₁sq : A₁ * A₁ = 1)
    (hB₀H : B₀.IsHermitian) (hB₀sq : B₀ * B₀ = 1)
    (hB₁H : B₁.IsHermitian) (hB₁sq : B₁ * B₁ = 1)
    (p : ℝ) (_hp0 : 0 ≤ p)
    (u : Fin dA → ℂ) (v : Fin dB → ℂ)
    (hu : ∑ i : Fin dA, ‖u i‖ ^ 2 = 1) (hv : ∑ j : Fin dB, ‖v j‖ ^ 2 = 1)
    (hov : 1 - p ≤ ‖∑ i : Fin dA, ∑ j : Fin dB, star (u i * v j) * ψ i j‖ ^ 2) :
    |chshExpect ψ A₀ A₁ B₀ B₁| ≤ chshCeil p := by
  -- 1. Apply Jordan's lemma to (A₀, A₁) on ℂ^{dA} and (B₀, B₁) on ℂ^{dB}.
  have hTA₀_sym : (Matrix.toEuclideanLin A₀).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA₀H
  have hTA₁_sym : (Matrix.toEuclideanLin A₁).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA₁H
  have hTB₀_sym : (Matrix.toEuclideanLin B₀).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB₀H
  have hTB₁_sym : (Matrix.toEuclideanLin B₁).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB₁H
  have hTA₀_sq : Matrix.toEuclideanLin A₀ ∘ₗ Matrix.toEuclideanLin A₀ = LinearMap.id :=
    toEuclideanLin_sq_eq_id A₀ hA₀sq
  have hTA₁_sq : Matrix.toEuclideanLin A₁ ∘ₗ Matrix.toEuclideanLin A₁ = LinearMap.id :=
    toEuclideanLin_sq_eq_id A₁ hA₁sq
  have hTB₀_sq : Matrix.toEuclideanLin B₀ ∘ₗ Matrix.toEuclideanLin B₀ = LinearMap.id :=
    toEuclideanLin_sq_eq_id B₀ hB₀sq
  have hTB₁_sq : Matrix.toEuclideanLin B₁ ∘ₗ Matrix.toEuclideanLin B₁ = LinearMap.id :=
    toEuclideanLin_sq_eq_id B₁ hB₁sq
  obtain ⟨DA⟩ := jordan_lemma (Matrix.toEuclideanLin A₀) (Matrix.toEuclideanLin A₁)
    hTA₀_sym hTA₁_sym hTA₀_sq hTA₁_sq
  obtain ⟨DB⟩ := jordan_lemma (Matrix.toEuclideanLin B₀) (Matrix.toEuclideanLin B₁)
    hTB₀_sym hTB₁_sym hTB₀_sq hTB₁_sq
  -- 2. Define block projectors P_α, Q_β and projected blocks ξ_{α,β}, φ_{α,β}.
  let P : Fin DA.blocks.length → Matrix (Fin dA) (Fin dA) ℂ := fun α => blockProjMat (DA.blocks[α])
  let Q : Fin DB.blocks.length → Matrix (Fin dB) (Fin dB) ℂ := fun β => blockProjMat (DB.blocks[β])
  have hP_sum : ∑ α, P α = 1 := decomp_projMat_sum DA
  have hQ_sum : ∑ β, Q β = 1 := decomp_projMat_sum DB
  have hP_H : ∀ α, (P α)ᴴ = P α := fun α => blockProjMat_isHermitian (DA.blocks[α])
  have hQ_H : ∀ β, (Q β)ᴴ = Q β := fun β => blockProjMat_isHermitian (DB.blocks[β])
  have hP_idem : ∀ α, P α * P α = P α := fun α => blockProjMat_idem (DA.blocks[α])
  have hQ_idem : ∀ β, Q β * Q β = Q β := fun β => blockProjMat_idem (DB.blocks[β])
  have hP_orth : ∀ α α', α ≠ α' → P α * P α' = 0 := fun _ _ h => decomp_projMat_orth DA h
  have hQ_orth : ∀ β β', β ≠ β' → Q β * Q β' = 0 := fun _ _ h => decomp_projMat_orth DB h
  -- General block-diagonal decomposition for trace(Xᴴ A X Bᵀ) when A commutes with P and B commutes with Q.
  have hdecomp_bip : ∀ (X : Matrix (Fin dA) (Fin dB) ℂ)
      (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ),
      (∀ α, A * P α = P α * A) → (∀ β, B * Q β = Q β * B) →
      bipExpect X A B = ∑ k : Fin DA.blocks.length × Fin DB.blocks.length,
        bipExpect (P k.1 * X * (Q k.2)ᵀ) A B := by
    intro X A B hAP hBQ
    unfold bipExpect
    rw [← Complex.re_sum]
    congr 1
    have hX_sum : X = ∑ α, ∑ β, P α * X * (Q β)ᵀ := by
      have hQt : ∑ β, (Q β)ᵀ = 1 := by rw [← Matrix.transpose_sum, hQ_sum, Matrix.transpose_one]
      calc X = (∑ α, P α) * X * (∑ β, (Q β)ᵀ) := by rw [hP_sum, hQt, Matrix.one_mul, Matrix.mul_one]
        _ = ∑ α, (P α * X) * (∑ β, (Q β)ᵀ) := by rw [Matrix.sum_mul, Matrix.sum_mul]
        _ = ∑ α, ∑ β, P α * X * (Q β)ᵀ := by simp_rw [Matrix.mul_sum]
    have hLHS : Matrix.trace (Xᴴ * A * X * Bᵀ) =
        ∑ α' : Fin DA.blocks.length, ∑ β' : Fin DB.blocks.length,
          ∑ α : Fin DA.blocks.length, ∑ β : Fin DB.blocks.length,
            Matrix.trace ((P α * X * (Q β)ᵀ)ᴴ * A * (P α' * X * (Q β')ᵀ) * Bᵀ) := by
      conv_lhs => rw [hX_sum]
      simp only [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
    rw [hLHS, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun β' _ => ?_
    rw [Finset.sum_eq_single α']
    · rw [Finset.sum_eq_single β']
      · intro β _ hβ
        exact trace_orth_right (P α') (P α') A (Q β) (Q β') B X
          (hP_H α') (hQ_H β) (hBQ β') (hQ_orth β β' hβ)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro α _ hα
      refine Finset.sum_eq_zero fun β _ => ?_
      exact trace_orth_left (P α) (P α') A (Q β) (Q β') B X
        (hP_H α) (hQ_H β) (hAP α') (hP_orth α α' hα)
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Parseval for frobSq across product blocks (special case A = 1, B = 1!).
  have hdecomp_frob : ∀ X : Matrix (Fin dA) (Fin dB) ℂ,
      frobSq X = ∑ k : Fin DA.blocks.length × Fin DB.blocks.length,
        frobSq (P k.1 * X * (Q k.2)ᵀ) := by
    intro X
    have h1 := hdecomp_bip X 1 1 (fun _ => by simp) (fun _ => by simp)
    simpa only [bipExpect, Matrix.transpose_one, Matrix.mul_one, ← frobSq_eq_trace] using h1
  -- Set up φ = γ • (u ⊗ v), with frobSq (ψ - φ) = 1 - ‖γ‖² ≤ p.
  set γ : ℂ := ∑ i : Fin dA, ∑ j : Fin dB, star (u i * v j) * ψ i j
  set uv : Matrix (Fin dA) (Fin dB) ℂ := Matrix.of fun i j => u i * v j
  set φ : Matrix (Fin dA) (Fin dB) ℂ := γ • uv
  have huv_norm : frobSq uv = 1 := by
    dsimp [frobSq, uv]
    have : ∀ i j, ‖u i * v j‖ ^ 2 = ‖u i‖ ^ 2 * ‖v j‖ ^ 2 := fun i j => by rw [norm_mul, mul_pow]
    simp_rw [this, ← Finset.mul_sum, hv, mul_one]; exact hu
  have hres_le_p : frobSq (ψ - φ) ≤ p := by
    rw [← norm_toVec_sq, toVec_sub]
    have hsub := @norm_sub_sq ℂ _ _ _ _ (toVec ψ) (toVec φ)
    have hφ_in : inner ℂ (toVec ψ) (toVec φ) = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_toVec]
      have h1 : ∑ i : Fin dA, ∑ j : Fin dB, star (ψ i j) * φ i j =
          γ * star (∑ i : Fin dA, ∑ j : Fin dB, star (u i * v j) * ψ i j) := by
        have hφ_entry : ∀ i j, φ i j = γ * (u i * v j) := fun i j => rfl
        simp_rw [hφ_entry, star_sum, star_mul', star_star, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1, show ∑ i : Fin dA, ∑ j : Fin dB, star (u i * v j) * ψ i j = γ from rfl,
          Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hφ_sq : ‖toVec φ‖ ^ 2 = ‖γ‖ ^ 2 := by
      rw [norm_toVec_sq, frobSq]
      have h1 : ∀ i j, ‖φ i j‖ ^ 2 = ‖γ‖ ^ 2 * ‖uv i j‖ ^ 2 := fun i j => by
        dsimp [φ]; rw [norm_mul, mul_pow]
      simp_rw [h1, ← Finset.mul_sum]
      change ‖γ‖ ^ 2 * frobSq uv = ‖γ‖ ^ 2
      rw [huv_norm, mul_one]
    rw [norm_toVec_sq, hψ, hφ_sq, hφ_in] at hsub
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hsub
    linarith
  -- 3. Define weights w k, minor weights q k, and block Bell values S k.
  let ξ : Fin DA.blocks.length × Fin DB.blocks.length → Matrix (Fin dA) (Fin dB) ℂ :=
    fun k => P k.1 * ψ * (Q k.2)ᵀ
  let φb : Fin DA.blocks.length × Fin DB.blocks.length → Matrix (Fin dA) (Fin dB) ℂ :=
    fun k => P k.1 * φ * (Q k.2)ᵀ
  let w : Fin DA.blocks.length × Fin DB.blocks.length → ℝ := fun k => frobSq (ξ k)
  let q : Fin DA.blocks.length × Fin DB.blocks.length → ℝ := fun k =>
    if w k = 0 then 0
    else if toVec (φb k) = 0 then 1
    else 1 - ‖inner ℂ (toVec (φb k)) (toVec (ξ k))‖ ^ 2 / (‖toVec (φb k)‖ ^ 2 * w k)
  let S : Fin DA.blocks.length × Fin DB.blocks.length → ℝ :=
    fun k => chshExpect (ξ k) A₀ A₁ B₀ B₁
  have hS_sum : chshExpect ψ A₀ A₁ B₀ B₁ = ∑ k, S k := by
    unfold chshExpect
    rw [hdecomp_bip ψ A₀ B₀ (fun α => blockProjMat_comm_A₀ hA₀H _) (fun β => blockProjMat_comm_A₀ hB₀H _),
        hdecomp_bip ψ A₀ B₁ (fun α => blockProjMat_comm_A₀ hA₀H _) (fun β => blockProjMat_comm_A₁ hB₁H _),
        hdecomp_bip ψ A₁ B₀ (fun α => blockProjMat_comm_A₁ hA₁H _) (fun β => blockProjMat_comm_A₀ hB₀H _),
        hdecomp_bip ψ A₁ B₁ (fun α => blockProjMat_comm_A₁ hA₁H _) (fun β => blockProjMat_comm_A₁ hB₁H _)]
    simp only [S, chshExpect, ξ, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hw_nn : ∀ k ∈ Finset.univ, 0 ≤ w k := fun k _ => frobSq_nonneg _
  have hw_sum : ∑ k, w k = 1 := by rw [← hdecomp_frob ψ, hψ]
  have hq_nn : ∀ k ∈ Finset.univ, 0 ≤ q k := by
    intro k _
    dsimp [q]
    split_ifs with hw0 hφ0
    · exact le_refl 0
    · norm_num
    · have hw_pos : 0 < w k := lt_of_le_of_ne (frobSq_nonneg _) (Ne.symm hw0)
      have hφ_pos : 0 < ‖toVec (φb k)‖ ^ 2 := by positivity
      have hcs : ‖inner ℂ (toVec (φb k)) (toVec (ξ k))‖ ^ 2 ≤ ‖toVec (φb k)‖ ^ 2 * w k := by
        dsimp [w]; rw [← norm_toVec_sq (ξ k), ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      have := (div_le_one (mul_pos hφ_pos hw_pos)).mpr hcs
      linarith
  have hq_sum : ∑ k, w k * q k ≤ p := by
    have hterm : ∀ k, w k * q k ≤ frobSq (P k.1 * (ψ - φ) * (Q k.2)ᵀ) := by
      intro k
      have hdiff : P k.1 * (ψ - φ) * (Q k.2)ᵀ = ξ k - φb k := by
        dsimp [ξ, φb]; rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [hdiff, ← norm_toVec_sq, toVec_sub]
      have hcone := cone_projection_le_residual (toVec (ξ k)) (toVec (φb k))
      rw [norm_toVec_sq (ξ k)] at hcone
      dsimp [q]
      split_ifs with hw0 hφ0
      · rw [hw0, zero_mul]; exact sq_nonneg _
      · rw [mul_one]; simpa [hφ0] using hcone
      · have hw_pos : 0 < w k := lt_of_le_of_ne (frobSq_nonneg _) (Ne.symm hw0)
        have hφ_pos : 0 < ‖toVec (φb k)‖ ^ 2 := by positivity
        have heq : w k * (1 - ‖inner ℂ (toVec (φb k)) (toVec (ξ k))‖ ^ 2 / (‖toVec (φb k)‖ ^ 2 * w k)) =
            w k - ‖inner ℂ (toVec (φb k)) (toVec (ξ k))‖ ^ 2 / ‖toVec (φb k)‖ ^ 2 := by
          field_simp [ne_of_gt hw_pos, ne_of_gt hφ_pos]
        rw [heq]
        simpa [hφ0] using hcone
    exact le_trans (Finset.sum_le_sum fun k _ => hterm k) (by rw [← hdecomp_frob (ψ - φ)]; exact hres_le_p)
  -- 4. Verify the per-block ceiling |S k| ≤ w k * chshCeil (q k) across all 4 block-type combinations.
  have hblock : ∀ k ∈ Finset.univ, |S k| ≤ w k * chshCeil (q k) := by
    intro k _
    have h2_le_ceil : (2 : ℝ) ≤ chshCeil (q k) := by
      have h0 : chshCeil 0 = 2 := by unfold chshCeil; norm_num
      rw [← h0]; exact chshCeil_mono (le_refl 0) (hq_nn k (Finset.mem_univ k))
    cases hA : DA.blocks[k.1] with
    | dim1 e a₀ a₁ he ha₀ ha₁ hA₀e hA₁e =>
      have h1 := block_chsh_dim1_left hB₀H hB₀sq hB₁H hB₁sq (DA.blocks[k.1]) e a₀ a₁ he ha₀ ha₁
        hA₀e hA₁e hA ψ (Q k.2)
      have h2 : 2 * w k ≤ w k * chshCeil (q k) := by nlinarith [frobSq_nonneg (ξ k)]
      exact le_trans h1 h2
    | dim2 e₀ e₁ cA sA he₀ he₁ hAe hAcs hA₀0 hA₀1 hA₁0 hA₁1 =>
      cases hB : DB.blocks[k.2] with
      | dim1 f b₀ b₁ hf hb₀ hb₁ hB₀f hB₁f =>
        have h1 := block_chsh_dim1_right hA₀H hA₀sq hA₁H hA₁sq (DB.blocks[k.2]) f b₀ b₁ hf hb₀ hb₁
          hB₀f hB₁f hB ψ (P k.1)
        have h2 : 2 * w k ≤ w k * chshCeil (q k) := by nlinarith [frobSq_nonneg (ξ k)]
        exact le_trans h1 h2
      | dim2 f₀ f₁ cB sB hf₀ hf₁ hBf hBcs hB₀0 hB₀1 hB₁0 hB₁1 =>
        exact block_chsh_dim2_dim2 (DA.blocks[k.1]) (DB.blocks[k.2])
          e₀ e₁ cA sA he₀ he₁ hAe hAcs hA₀0 hA₀1 hA₁0 hA₁1 hA
          f₀ f₁ cB sB hf₀ hf₁ hBf hBcs hB₀0 hB₀1 hB₁0 hB₁1 hB
          ψ u v γ
  -- 5. Conclude by chsh_arbitrary_dim_lift!
  rw [hS_sum]
  exact chsh_arbitrary_dim_lift Finset.univ w q S p hw_nn hq_nn hw_sum hq_sum hblock

/-! ## Section 5: Hermitian Contractions → Convex Hull of Involutions & POVM Quantum Strategies -/

/-- **Hermitian Contraction Decomposition:**
Every Hermitian matrix `M : Matrix (Fin d) (Fin d) ℂ` whose eigenvalues lie in `[-1, 1]` is a
finite convex combination of Hermitian involutions (`V_aᴴ = V_a`, `V_a * V_a = 1`). -/
theorem hermitian_contraction_convex_hull {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (hMH : M.IsHermitian) (hM_eig : ∀ i : Fin d, -1 ≤ hMH.eigenvalues i ∧ hMH.eigenvalues i ≤ 1) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (V : Fin k → Matrix (Fin d) (Fin d) ℂ),
      (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧
      (∀ a, (V a).IsHermitian ∧ V a * V a = 1) ∧
      M = ∑ a : Fin k, (w a : ℂ) • V a := by
  obtain ⟨k, w, u, hw, hwsum, hu, hrec⟩ := contraction_convex_hull_involutions d hMH.eigenvalues hM_eig
  let U : Matrix (Fin d) (Fin d) ℂ := hMH.eigenvectorUnitary
  have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hMH.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hMH.eigenvectorUnitary
  let V : Fin k → Matrix (Fin d) (Fin d) ℂ := fun a =>
    U * Matrix.diagonal (fun i => (u a i : ℂ)) * Uᴴ
  refine ⟨k, w, V, hw, hwsum, ?_, ?_⟩
  · intro a
    have hD_H : (Matrix.diagonal (fun i : Fin d => (u a i : ℂ))).IsHermitian := by
      ext i j
      by_cases h : i = j
      · subst h; simp [Matrix.conjTranspose_apply]
      · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
    have hD_sq : Matrix.diagonal (fun i : Fin d => (u a i : ℂ)) *
        Matrix.diagonal (fun i : Fin d => (u a i : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · rcases hu a i with hi | hi <;> simp [hi]
      · rfl
    refine ⟨?_, ?_⟩
    · dsimp [V]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hD_H, Matrix.mul_assoc]
    · dsimp [V]
      calc (U * Matrix.diagonal (fun i => (u a i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (u a i : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun i => (u a i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (u a i : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (u a i : ℂ)) *
              Matrix.diagonal (fun i => (u a i : ℂ))) * Uᴴ := by
              rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hD_sq, Matrix.mul_one, hU2]
  · have hspec := hMH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hdiag_sum : Matrix.diagonal (RCLike.ofReal ∘ hMH.eigenvalues) =
        ∑ a : Fin k, (w a : ℂ) • Matrix.diagonal (fun i => (u a i : ℂ)) := by
      ext i j
      simp only [Matrix.diagonal_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs with h
      · subst h
        have hr := hrec i
        have hC : ((∑ a : Fin k, w a * u a i : ℝ) : ℂ) = (hMH.eigenvalues i : ℂ) :=
          congrArg Complex.ofReal hr
        simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hC.symm
      · simp
    calc M = U * Matrix.diagonal (RCLike.ofReal ∘ hMH.eigenvalues) * Uᴴ := hspec
      _ = U * (∑ a : Fin k, (w a : ℂ) • Matrix.diagonal (fun i => (u a i : ℂ))) * Uᴴ := by rw [hdiag_sum]
      _ = ∑ a : Fin k, (w a : ℂ) • V a := by
            rw [Matrix.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            dsimp [V]; rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **Arbitrary-Dimension CHSH Ceiling for Hermitian Contractions:**
Lifts `arbitrary_dim_involution_chsh_bound` to ANY four Hermitian contractions `A₀, A₁, B₀, B₁`
(eigenvalues in `[-1, 1]`) by convex-hull decomposition + multilinearity. -/
theorem arbitrary_dim_contraction_chsh_bound {dA dB : ℕ}
    (ψ : Matrix (Fin dA) (Fin dB) ℂ) (hψ : frobSq ψ = 1)
    (A₀ A₁ : Matrix (Fin dA) (Fin dA) ℂ) (B₀ B₁ : Matrix (Fin dB) (Fin dB) ℂ)
    (hA₀H : A₀.IsHermitian) (hA₀e : ∀ i, -1 ≤ hA₀H.eigenvalues i ∧ hA₀H.eigenvalues i ≤ 1)
    (hA₁H : A₁.IsHermitian) (hA₁e : ∀ i, -1 ≤ hA₁H.eigenvalues i ∧ hA₁H.eigenvalues i ≤ 1)
    (hB₀H : B₀.IsHermitian) (hB₀e : ∀ j, -1 ≤ hB₀H.eigenvalues j ∧ hB₀H.eigenvalues j ≤ 1)
    (hB₁H : B₁.IsHermitian) (hB₁e : ∀ j, -1 ≤ hB₁H.eigenvalues j ∧ hB₁H.eigenvalues j ≤ 1)
    (p : ℝ) (hp0 : 0 ≤ p)
    (u : Fin dA → ℂ) (v : Fin dB → ℂ)
    (hu : ∑ i : Fin dA, ‖u i‖ ^ 2 = 1) (hv : ∑ j : Fin dB, ‖v j‖ ^ 2 = 1)
    (hov : 1 - p ≤ ‖∑ i : Fin dA, ∑ j : Fin dB, star (u i * v j) * ψ i j‖ ^ 2) :
    |chshExpect ψ A₀ A₁ B₀ B₁| ≤ chshCeil p := by
  obtain ⟨k0, w0, U0, hw0, hw0s, hU0, hA₀_eq⟩ := hermitian_contraction_convex_hull A₀ hA₀H hA₀e
  obtain ⟨k1, w1, U1, hw1, hw1s, hU1, hA₁_eq⟩ := hermitian_contraction_convex_hull A₁ hA₁H hA₁e
  obtain ⟨l0, z0, V0, hz0, hz0s, hV0, hB₀_eq⟩ := hermitian_contraction_convex_hull B₀ hB₀H hB₀e
  obtain ⟨l1, z1, V1, hz1, hz1s, hV1, hB₁_eq⟩ := hermitian_contraction_convex_hull B₁ hB₁H hB₁e
  -- Linearity of bipExpect in A and B under real convex combinations.
  have hbip_A : ∀ {k : ℕ} (w : Fin k → ℝ) (U : Fin k → Matrix (Fin dA) (Fin dA) ℂ) (B),
      bipExpect ψ (∑ a, (w a : ℂ) • U a) B = ∑ a, w a * bipExpect ψ (U a) B := by
    intro k w U B
    unfold bipExpect
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hbip_B : ∀ {k : ℕ} (w : Fin k → ℝ) (V : Fin k → Matrix (Fin dB) (Fin dB) ℂ) (A),
      bipExpect ψ A (∑ b, (w b : ℂ) • V b) = ∑ b, w b * bipExpect ψ A (V b) := by
    intro k w V A
    unfold bipExpect
    rw [Matrix.transpose_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hchsh_conv : chshExpect ψ A₀ A₁ B₀ B₁ =
      ∑ a0 : Fin k0, ∑ a1 : Fin k1, ∑ b0 : Fin l0, ∑ b1 : Fin l1,
        (w0 a0 * w1 a1 * z0 b0 * z1 b1) * chshExpect ψ (U0 a0) (U1 a1) (V0 b0) (V1 b1) := by
    rw [hA₀_eq, hA₁_eq, hB₀_eq, hB₁_eq]
    unfold chshExpect
    simp_rw [hbip_A, hbip_B]
    have h00 : ∑ a0 : Fin k0, w0 a0 * ∑ b0 : Fin l0, z0 b0 * bipExpect ψ (U0 a0) (V0 b0) =
        ∑ a0 : Fin k0, ∑ a1 : Fin k1, ∑ b0 : Fin l0, ∑ b1 : Fin l1,
          (w0 a0 * w1 a1 * z0 b0 * z1 b1) * bipExpect ψ (U0 a0) (V0 b0) := by
      refine Finset.sum_congr rfl fun a0 _ => ?_
      calc w0 a0 * ∑ b0 : Fin l0, z0 b0 * bipExpect ψ (U0 a0) (V0 b0)
          = (∑ a1 : Fin k1, w1 a1) * (w0 a0 * ∑ b0 : Fin l0, (∑ b1 : Fin l1, z1 b1) * (z0 b0 * bipExpect ψ (U0 a0) (V0 b0))) := by
              rw [hw1s, one_mul]; congr 1; refine Finset.sum_congr rfl fun b0 _ => by rw [hz1s, one_mul]
        _ = ∑ a1 : Fin k1, ∑ b0 : Fin l0, ∑ b1 : Fin l1,
              (w0 a0 * w1 a1 * z0 b0 * z1 b1) * bipExpect ψ (U0 a0) (V0 b0) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun b0 _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun b1 _ => by ring
    have h01 : ∑ a0 : Fin k0, w0 a0 * ∑ b1 : Fin l1, z1 b1 * bipExpect ψ (U0 a0) (V1 b1) =
        ∑ a0 : Fin k0, ∑ a1 : Fin k1, ∑ b0 : Fin l0, ∑ b1 : Fin l1,
          (w0 a0 * w1 a1 * z0 b0 * z1 b1) * bipExpect ψ (U0 a0) (V1 b1) := by
      refine Finset.sum_congr rfl fun a0 _ => ?_
      calc w0 a0 * ∑ b1 : Fin l1, z1 b1 * bipExpect ψ (U0 a0) (V1 b1)
          = (∑ a1 : Fin k1, w1 a1) * (w0 a0 * ((∑ b0 : Fin l0, z0 b0) * ∑ b1 : Fin l1, z1 b1 * bipExpect ψ (U0 a0) (V1 b1))) := by
              rw [hw1s, hz0s, one_mul, one_mul]
        _ = ∑ a1 : Fin k1, ∑ b0 : Fin l0, ∑ b1 : Fin l1,
              (w0 a0 * w1 a1 * z0 b0 * z1 b1) * bipExpect ψ (U0 a0) (V1 b1) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [← mul_assoc, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun b0 _ => ?_
              rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun b1 _ => by ring
    have h10 : ∑ a1 : Fin k1, w1 a1 * ∑ b0 : Fin l0, z0 b0 * bipExpect ψ (U1 a1) (V0 b0) =
        ∑ a0 : Fin k0, ∑ a1 : Fin k1, ∑ b0 : Fin l0, ∑ b1 : Fin l1,
          (w0 a0 * w1 a1 * z0 b0 * z1 b1) * bipExpect ψ (U1 a1) (V0 b0) := by
      calc ∑ a1 : Fin k1, w1 a1 * ∑ b0 : Fin l0, z0 b0 * bipExpect ψ (U1 a1) (V0 b0)
          = (∑ a0 : Fin k0, w0 a0) * ∑ a1 : Fin k1, w1 a1 * ∑ b0 : Fin l0, (∑ b1 : Fin l1, z1 b1) * (z0 b0 * bipExpect ψ (U1 a1) (V0 b0)) := by
              rw [hw0s, one_mul]; refine Finset.sum_congr rfl fun a1 _ => by
                congr 1; refine Finset.sum_congr rfl fun b0 _ => by rw [hz1s, one_mul]
        _ = ∑ a0 : Fin k0, ∑ a1 : Fin k1, ∑ b0 : Fin l0, ∑ b1 : Fin l1,
              (w0 a0 * w1 a1 * z0 b0 * z1 b1) * bipExpect ψ (U1 a1) (V0 b0) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a0 _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun b0 _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun b1 _ => by ring
    have h11 : ∑ a1 : Fin k1, w1 a1 * ∑ b1 : Fin l1, z1 b1 * bipExpect ψ (U1 a1) (V1 b1) =
        ∑ a0 : Fin k0, ∑ a1 : Fin k1, ∑ b0 : Fin l0, ∑ b1 : Fin l1,
          (w0 a0 * w1 a1 * z0 b0 * z1 b1) * bipExpect ψ (U1 a1) (V1 b1) := by
      calc ∑ a1 : Fin k1, w1 a1 * ∑ b1 : Fin l1, z1 b1 * bipExpect ψ (U1 a1) (V1 b1)
          = (∑ a0 : Fin k0, w0 a0) * ∑ a1 : Fin k1, w1 a1 * ((∑ b0 : Fin l0, z0 b0) * ∑ b1 : Fin l1, z1 b1 * bipExpect ψ (U1 a1) (V1 b1)) := by
              rw [hw0s, one_mul]; refine Finset.sum_congr rfl fun a1 _ => by rw [hz0s, one_mul]
        _ = ∑ a0 : Fin k0, ∑ a1 : Fin k1, ∑ b0 : Fin l0, ∑ b1 : Fin l1,
              (w0 a0 * w1 a1 * z0 b0 * z1 b1) * bipExpect ψ (U1 a1) (V1 b1) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a0 _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [← mul_assoc, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun b0 _ => ?_
              rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun b1 _ => by ring
    rw [h00, h01, h10, h11]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ =>
      Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => by ring
  rw [hchsh_conv]
  -- Apply triangle inequality and arbitrary_dim_involution_chsh_bound to each vertex!
  calc |∑ a0 : Fin k0, ∑ a1 : Fin k1, ∑ b0 : Fin l0, ∑ b1 : Fin l1,
          (w0 a0 * w1 a1 * z0 b0 * z1 b1) * chshExpect ψ (U0 a0) (U1 a1) (V0 b0) (V1 b1)|
      ≤ ∑ a0 : Fin k0, ∑ a1 : Fin k1, ∑ b0 : Fin l0, ∑ b1 : Fin l1,
          |(w0 a0 * w1 a1 * z0 b0 * z1 b1) * chshExpect ψ (U0 a0) (U1 a1) (V0 b0) (V1 b1)| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a0 _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a1 _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b0 _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a0 : Fin k0, ∑ a1 : Fin k1, ∑ b0 : Fin l0, ∑ b1 : Fin l1,
          (w0 a0 * w1 a1 * z0 b0 * z1 b1) * chshCeil p := by
          refine Finset.sum_le_sum fun a0 _ => Finset.sum_le_sum fun a1 _ =>
            Finset.sum_le_sum fun b0 _ => Finset.sum_le_sum fun b1 _ => ?_
          have hw_nn : 0 ≤ w0 a0 * w1 a1 * z0 b0 * z1 b1 :=
            mul_nonneg (mul_nonneg (mul_nonneg (hw0 a0) (hw1 a1)) (hz0 b0)) (hz1 b1)
          rw [abs_mul, abs_of_nonneg hw_nn]
          exact mul_le_mul_of_nonneg_left
            (arbitrary_dim_involution_chsh_bound ψ hψ (U0 a0) (U1 a1) (V0 b0) (V1 b1)
              (hU0 a0).1 (hU0 a0).2 (hU1 a1).1 (hU1 a1).2
              (hV0 b0).1 (hV0 b0).2 (hV1 b1).1 (hV1 b1).2
              p hp0 u v hu hv hov) hw_nn
    _ = chshCeil p := by
          have h1 : ∀ a0 a1 b0, ∑ b1 : Fin l1, (w0 a0 * w1 a1 * z0 b0 * z1 b1) * chshCeil p =
              (w0 a0 * w1 a1 * z0 b0) * chshCeil p := fun a0 a1 b0 => by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hz1s, mul_one]
          have h2 : ∀ a0 a1, ∑ b0 : Fin l0, (w0 a0 * w1 a1 * z0 b0) * chshCeil p =
              (w0 a0 * w1 a1) * chshCeil p := fun a0 a1 => by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hz0s, mul_one]
          have h3 : ∀ a0, ∑ a1 : Fin k1, (w0 a0 * w1 a1) * chshCeil p =
              w0 a0 * chshCeil p := fun a0 => by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hw1s, mul_one]
          simp_rw [h1, h2, h3]
          rw [← Finset.sum_mul, hw0s, one_mul]

/-! ## Section 6: General POVM `QuantumStrategy` (EntangledGames Convention) & Born-Rule CHSH Ceiling -/

/-- A finite-dimensional bipartite two-setting, two-outcome quantum strategy: a shared pure state
`ψ ∈ ℂ^{dA × dB}` and POVM measurement operators `E x a`, `F y b` (positive semidefinite, summing
to `1`), matching the `EntangledGames.lean` Born-rule convention. -/
structure QuantumStrategy (dA dB : ℕ) where
  psi : Matrix (Fin dA) (Fin dB) ℂ
  hpsi : frobSq psi = 1
  E : Fin 2 → Fin 2 → Matrix (Fin dA) (Fin dA) ℂ
  F : Fin 2 → Fin 2 → Matrix (Fin dB) (Fin dB) ℂ
  hE_psd : ∀ x a, (E x a).PosSemidef
  hF_psd : ∀ y b, (F y b).PosSemidef
  hE_sum : ∀ x, E x 0 + E x 1 = 1
  hF_sum : ∀ y, F y 0 + F y 1 = 1

namespace QuantumStrategy

/-- Born-rule joint outcome probability `P(a, b | x, y) = Re ⟨ψ | E_{x,a} ⊗ F_{y,b} | ψ⟩`. -/
noncomputable def prob {dA dB : ℕ} (S : QuantumStrategy dA dB) (x y a b : Fin 2) : ℝ :=
  bipExpect S.psi (S.E x a) (S.F y b)

/-- Binary-outcome correlator `⟨A_x B_y⟩ = P(0,0|x,y) - P(0,1|x,y) - P(1,0|x,y) + P(1,1|x,y)`. -/
noncomputable def corr {dA dB : ℕ} (S : QuantumStrategy dA dB) (x y : Fin 2) : ℝ :=
  S.prob x y 0 0 - S.prob x y 0 1 - S.prob x y 1 0 + S.prob x y 1 1

/-- CHSH score of a `QuantumStrategy`: `⟨A₀ B₀⟩ + ⟨A₀ B₁⟩ + ⟨A₁ B₀⟩ - ⟨A₁ B₁⟩`. -/
noncomputable def chshValue {dA dB : ℕ} (S : QuantumStrategy dA dB) : ℝ :=
  S.corr 0 0 + S.corr 0 1 + S.corr 1 0 - S.corr 1 1

lemma chshValue_eq_chshExpect {dA dB : ℕ} (S : QuantumStrategy dA dB) :
    S.chshValue = chshExpect S.psi (S.E 0 0 - S.E 0 1) (S.E 1 0 - S.E 1 1)
      (S.F 0 0 - S.F 0 1) (S.F 1 0 - S.F 1 1) := by
  have hcorr : ∀ x y, S.corr x y = bipExpect S.psi (S.E x 0 - S.E x 1) (S.F y 0 - S.F y 1) := by
    intro x y
    unfold corr prob bipExpect
    simp only [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    ring
  unfold chshValue chshExpect
  rw [hcorr 0 0, hcorr 0 1, hcorr 1 0, hcorr 1 1]

/-- Helper: if `P₀, P₁ ≥ 0` and `P₀ + P₁ = 1`, then `P₀ - P₁` is Hermitian with eigenvalues in `[-1, 1]`. -/
lemma povm_diff_contraction {d : ℕ} (P₀ P₁ : Matrix (Fin d) (Fin d) ℂ)
    (h₀ : P₀.PosSemidef) (h₁ : P₁.PosSemidef) (hsum : P₀ + P₁ = 1) :
    let A := P₀ - P₁
    ∃ hAH : A.IsHermitian, ∀ i : Fin d, -1 ≤ hAH.eigenvalues i ∧ hAH.eigenvalues i ≤ 1 := by
  intro A
  have hAH : A.IsHermitian := h₀.isHermitian.sub h₁.isHermitian
  refine ⟨hAH, fun i => ?_⟩
  let v : Fin d → ℂ := ⇑(hAH.eigenvectorBasis i)
  have hv_norm : (dotProduct (star v) v).re = 1 := by
    have h1 : inner ℂ (hAH.eigenvectorBasis i) (hAH.eigenvectorBasis i) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hAH.eigenvectorBasis.orthonormal.1 i]; norm_num
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    simpa [v] using congrArg Complex.re h1
  have h0_nn : 0 ≤ (dotProduct (star v) (P₀ *ᵥ v)).re := by
    simpa [RCLike.re_to_complex] using h₀.re_dotProduct_nonneg v
  have h1_nn : 0 ≤ (dotProduct (star v) (P₁ *ᵥ v)).re := by
    simpa [RCLike.re_to_complex] using h₁.re_dotProduct_nonneg v
  have hsum_v : (dotProduct (star v) (P₀ *ᵥ v)).re + (dotProduct (star v) (P₁ *ᵥ v)).re = 1 := by
    rw [← Complex.add_re, ← dotProduct_add, ← Matrix.add_mulVec, hsum, Matrix.one_mulVec]
    exact hv_norm
  have hdiff_v : (dotProduct (star v) (P₀ *ᵥ v)).re - (dotProduct (star v) (P₁ *ᵥ v)).re =
      hAH.eigenvalues i := by
    rw [← Complex.sub_re, ← dotProduct_sub, ← Matrix.sub_mulVec]
    simpa [A, v, RCLike.re_to_complex] using (hAH.eigenvalues_eq i).symm
  constructor <;> linarith

/-- **Main Finite-Dimensional Quantum Strategy CHSH Ceiling (Born Rule, Arbitrary Dimension, POVMs):**
For EVERY finite-dimensional bipartite POVM quantum strategy `S : QuantumStrategy dA dB` and EVERY
unit product state `u ⊗ v` with overlap `‖⟨u ⊗ v, S.psi⟩‖² ≥ 1 - p` (`0 ≤ p`):
`|S.chshValue| ≤ chshCeil p`. -/
theorem quantum_strategy_chsh_ceiling {dA dB : ℕ} (S : QuantumStrategy dA dB)
    (p : ℝ) (hp0 : 0 ≤ p)
    (u : Fin dA → ℂ) (v : Fin dB → ℂ)
    (hu : ∑ i : Fin dA, ‖u i‖ ^ 2 = 1) (hv : ∑ j : Fin dB, ‖v j‖ ^ 2 = 1)
    (hov : 1 - p ≤ ‖∑ i : Fin dA, ∑ j : Fin dB, star (u i * v j) * S.psi i j‖ ^ 2) :
    |S.chshValue| ≤ chshCeil p := by
  rw [S.chshValue_eq_chshExpect]
  obtain ⟨hA₀H, hA₀e⟩ := povm_diff_contraction (S.E 0 0) (S.E 0 1) (S.hE_psd 0 0) (S.hE_psd 0 1) (S.hE_sum 0)
  obtain ⟨hA₁H, hA₁e⟩ := povm_diff_contraction (S.E 1 0) (S.E 1 1) (S.hE_psd 1 0) (S.hE_psd 1 1) (S.hE_sum 1)
  obtain ⟨hB₀H, hB₀e⟩ := povm_diff_contraction (S.F 0 0) (S.F 0 1) (S.hF_psd 0 0) (S.hF_psd 0 1) (S.hF_sum 0)
  obtain ⟨hB₁H, hB₁e⟩ := povm_diff_contraction (S.F 1 0) (S.F 1 1) (S.hF_psd 1 0) (S.hF_psd 1 1) (S.hF_sum 1)
  exact arbitrary_dim_contraction_chsh_bound S.psi S.hpsi
    (S.E 0 0 - S.E 0 1) (S.E 1 0 - S.E 1 1) (S.F 0 0 - S.F 0 1) (S.F 1 0 - S.F 1 1)
    hA₀H hA₀e hA₁H hA₁e hB₀H hB₀e hB₁H hB₁e p hp0 u v hu hv hov

/-- **Device-Independent `E_G` Lower Bound for General Finite-Dimensional POVM Strategies:** -/
theorem quantum_strategy_EG_lower_bound {dA dB : ℕ} (S : QuantumStrategy dA dB)
    (p : ℝ) (hp0 : 0 ≤ p) (hph : p ≤ 1 / 2)
    (hS2 : 2 ≤ S.chshValue) (hStsir : S.chshValue ≤ 2 * Real.sqrt 2)
    (u : Fin dA → ℂ) (v : Fin dB → ℂ)
    (hu : ∑ i : Fin dA, ‖u i‖ ^ 2 = 1) (hv : ∑ j : Fin dB, ‖v j‖ ^ 2 = 1)
    (hov : 1 - p ≤ ‖∑ i : Fin dA, ∑ j : Fin dB, star (u i * v j) * S.psi i j‖ ^ 2) :
    egLowerBound S.chshValue ≤ p := by
  have hceil := le_trans (le_abs_self S.chshValue)
    (quantum_strategy_chsh_ceiling S p hp0 u v hu hv hov)
  exact egLowerBound_of_chsh hS2 hStsir hp0 hph hceil

end QuantumStrategy

/-! ## Section 7: Matrix-Level Multipartite GME Ceilings (Removing the `hchsh` Hypothesis) -/

/-- **Matrix-Level Theorem 1 (MABK GME Ceiling, `n ≥ 2`):**
Given any bipartition `S | T` (Hilbert dimensions `dS, dT`), a normalized state `ψ`, a biseparable
product state `u ⊗ v` with overlap `≥ 1 - p` (`0 ≤ p ≤ 1/2`), and Hermitian contractions
`U₀, U₁ ∈ M_{dS}(ℂ)`, `V₀, V₁ ∈ M_{dT}(ℂ)` from the Collins et al. (2002) MABK splitting,
the rescaled MABK expectation `M_n = √(2^(n-2)) · chshExpect ψ U₀ U₁ V₀ V₁` satisfies
`|M_n| ≤ √(2^n) · √(1 + 4p(1-p))` — with NO `hchsh` hypothesis! -/
theorem mabk_matrix_gme_ceiling {dS dT : ℕ} (n : ℕ) (hn : 2 ≤ n)
    (ψ : Matrix (Fin dS) (Fin dT) ℂ) (hψ : frobSq ψ = 1)
    (U₀ U₁ : Matrix (Fin dS) (Fin dS) ℂ) (V₀ V₁ : Matrix (Fin dT) (Fin dT) ℂ)
    (hU₀H : U₀.IsHermitian) (hU₀e : ∀ i, -1 ≤ hU₀H.eigenvalues i ∧ hU₀H.eigenvalues i ≤ 1)
    (hU₁H : U₁.IsHermitian) (hU₁e : ∀ i, -1 ≤ hU₁H.eigenvalues i ∧ hU₁H.eigenvalues i ≤ 1)
    (hV₀H : V₀.IsHermitian) (hV₀e : ∀ j, -1 ≤ hV₀H.eigenvalues j ∧ hV₀H.eigenvalues j ≤ 1)
    (hV₁H : V₁.IsHermitian) (hV₁e : ∀ j, -1 ≤ hV₁H.eigenvalues j ∧ hV₁H.eigenvalues j ≤ 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hph : p ≤ 1 / 2)
    (u : Fin dS → ℂ) (v : Fin dT → ℂ)
    (hu : ∑ i : Fin dS, ‖u i‖ ^ 2 = 1) (hv : ∑ j : Fin dT, ‖v j‖ ^ 2 = 1)
    (hov : 1 - p ≤ ‖∑ i : Fin dS, ∑ j : Fin dT, star (u i * v j) * ψ i j‖ ^ 2) :
    |Real.sqrt ((2 : ℝ) ^ (n - 2)) * chshExpect ψ U₀ U₁ V₀ V₁| ≤
      Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (1 + 4 * p * (1 - p)) := by
  have hchsh := arbitrary_dim_contraction_chsh_bound ψ hψ U₀ U₁ V₀ V₁
    hU₀H hU₀e hU₁H hU₁e hV₀H hV₀e hV₁H hV₁e p hp0 u v hu hv hov
  exact mabk_gme_ceiling n hn p _ _ hp0 hph rfl hchsh

/-- **Matrix-Level Theorem 1 (Svetlichny GME Ceiling, `n ≥ 3`):**
For `n ≥ 3` across any bipartition `S | T` (choosing `|S| ≥ 2` so `U_± = (K_S ± K'_S)/√(2^m)` are
Hermitian contractions), the rescaled Svetlichny expectation
`S_n = √(2^(n-1)) · chshExpect ψ U_+ U_- V₀ V₁` satisfies
`|S_n| ≤ √(2^(n+1)) · √(1 + 4p(1-p))` — with NO `hchsh` hypothesis! -/
theorem svetlichny_matrix_gme_ceiling {dS dT : ℕ} (n : ℕ) (hn : 3 ≤ n)
    (ψ : Matrix (Fin dS) (Fin dT) ℂ) (hψ : frobSq ψ = 1)
    (Up Um : Matrix (Fin dS) (Fin dS) ℂ) (V₀ V₁ : Matrix (Fin dT) (Fin dT) ℂ)
    (hUpH : Up.IsHermitian) (hUpe : ∀ i, -1 ≤ hUpH.eigenvalues i ∧ hUpH.eigenvalues i ≤ 1)
    (hUmH : Um.IsHermitian) (hUme : ∀ i, -1 ≤ hUmH.eigenvalues i ∧ hUmH.eigenvalues i ≤ 1)
    (hV₀H : V₀.IsHermitian) (hV₀e : ∀ j, -1 ≤ hV₀H.eigenvalues j ∧ hV₀H.eigenvalues j ≤ 1)
    (hV₁H : V₁.IsHermitian) (hV₁e : ∀ j, -1 ≤ hV₁H.eigenvalues j ∧ hV₁H.eigenvalues j ≤ 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hph : p ≤ 1 / 2)
    (u : Fin dS → ℂ) (v : Fin dT → ℂ)
    (hu : ∑ i : Fin dS, ‖u i‖ ^ 2 = 1) (hv : ∑ j : Fin dT, ‖v j‖ ^ 2 = 1)
    (hov : 1 - p ≤ ‖∑ i : Fin dS, ∑ j : Fin dT, star (u i * v j) * ψ i j‖ ^ 2) :
    |Real.sqrt ((2 : ℝ) ^ (n - 1)) * chshExpect ψ Up Um V₀ V₁| ≤
      Real.sqrt ((2 : ℝ) ^ (n + 1)) * Real.sqrt (1 + 4 * p * (1 - p)) := by
  have hchsh := arbitrary_dim_contraction_chsh_bound ψ hψ Up Um V₀ V₁
    hUpH hUpe hUmH hUme hV₀H hV₀e hV₁H hV₁e p hp0 u v hu hv hov
  exact svetlichny_gme_ceiling n hn p _ _ hp0 hph rfl hchsh

end BellCeilings.Strategy
