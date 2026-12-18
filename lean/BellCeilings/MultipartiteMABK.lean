import BellCeilings.QuantumStrategyCHSH

/-!
# End-to-End Multipartite MABK & Svetlichny GME Ceilings on Kronecker Products

This file removes the remaining multipartite operator-norm and bipartition-splitting hypotheses
from Theorem 1 by constructing the `n`-party MABK and Svetlichny operators explicitly on
Kronecker products of arbitrary finite-dimensional local Hilbert spaces:

1. **Concrete Kronecker Product (`kron`, `reshape`, `expect`):**
   Defines `kron A B : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ` via `finProdFinEquiv`, proves
   Hermiticity, bilinearity, `expect_kron : expect ψ (kron A B) = bipExpect (reshape ψ) A B`,
   and the contraction expectation bound `|bipExpect ξ A B| ≤ frobSq ξ`.

2. **Recursive `n`-Party MABK & Svetlichny Operators (`PartyGroup`, `mabkK`, `mabkK'`,
   `mabkOp`, `svetlichnyOp`):**
   Given any nonempty sequence of parties `g : PartyGroup`, each equipped with arbitrary local
   dimension `p.dim` and two Hermitian contractions `p.A, p.A'` (eigenvalues in `[-1, 1]`):
   - Base (`single p`): `K = p.A`, `K' = p.A'`.
   - Step (`cons p g`):
     `K = (1/2) (p.A ⊗ (K_g + K'_g) + p.A' ⊗ (K_g - K'_g))`,
     `K' = (1/2) (p.A' ⊗ (K_g + K'_g) - p.A ⊗ (K_g - K'_g))`.
   - `mabkOp g = 2 • mabkK g`, `svetlichnyOp g = 2 • (mabkK g + mabkK' g)`.

3. **Inductive Operator-Norm / Eigenvalue Bounds (`mabk_norm_bound`, `mabk_rescaled_contraction`,
   `svetlichny_sum_rescaled_contraction`):**
   Proves by induction on `g : PartyGroup`, using `arbitrary_dim_contraction_chsh_bound` at
   `p = 1` (Tsirelson's bound `2√2`), that:
   - `|expect ψ (mabkK g)| ≤ √(2^(g.len - 1))` and `|expect ψ (mabkK' g)| ≤ √(2^(g.len - 1))`
     for every unit vector `ψ`, so `mabkK g / √(2^(g.len - 1))` and `mabkK' g / √(2^(g.len - 1))`
     are Hermitian contractions.
   - For `2 ≤ g.len`, `(mabkK g ± mabkK' g) / √(2^g.len)` are Hermitian contractions (via
     cancellation of cross terms in the recursion + triangle inequality).

4. **Exact Kronecker Bipartition Splitting & End-to-End GME Ceilings
   (`mabk_append_split`, `kronecker_mabk_gme_ceiling`, `kronecker_svetlichny_gme_ceiling`):**
   Proves that across ANY bipartition `gS | gT` (`g = gS.append gT`), `mabkOp g` and
   `svetlichnyOp g` split exactly into rescaled bipartite CHSH expectations on `gS | gT`, and
   connects directly to `mabk_matrix_gme_ceiling` and `svetlichny_matrix_gme_ceiling` — with
   zero `hchsh`, splitting, or operator-norm hypotheses.
-/

namespace BellCeilings.Multipartite

open scoped BigOperators Matrix ComplexConjugate InnerProductSpace ComplexOrder
open BellCeilings.CHSH BellCeilings.Strategy

/-! ## Section 1: Concrete Kronecker Products, Expectation Values, and Contraction Bounds -/

/-- Expectation value `Re ⟨ψ | M | ψ⟩` of a matrix `M` on a state vector `ψ : Fin d → ℂ`. -/
noncomputable def expect {d : ℕ} (ψ : Fin d → ℂ) (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (dotProduct (star ψ) (M *ᵥ ψ)).re

/-- Norm squared `∑ p, ‖ψ p‖²` of a state vector `ψ : Fin d → ℂ`. -/
noncomputable def vecNormSq {d : ℕ} (ψ : Fin d → ℂ) : ℝ :=
  ∑ p : Fin d, ‖ψ p‖ ^ 2

/-- Concrete Kronecker product `A ⊗ B` indexed by `Fin (d₁ * d₂)` via `finProdFinEquiv`. -/
def kron {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ :=
  Matrix.of fun p q =>
    A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
    B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2

/-- Reshape a vector `ψ : Fin (dA * dB) → ℂ` into a bipartite matrix `Matrix (Fin dA) (Fin dB) ℂ`. -/
def reshape {dA dB : ℕ} (ψ : Fin (dA * dB) → ℂ) : Matrix (Fin dA) (Fin dB) ℂ :=
  Matrix.of fun i j => ψ (finProdFinEquiv (i, j))

lemma expect_add {d : ℕ} (ψ : Fin d → ℂ) (M N : Matrix (Fin d) (Fin d) ℂ) :
    expect ψ (M + N) = expect ψ M + expect ψ N := by
  unfold expect
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma expect_sub {d : ℕ} (ψ : Fin d → ℂ) (M N : Matrix (Fin d) (Fin d) ℂ) :
    expect ψ (M - N) = expect ψ M - expect ψ N := by
  unfold expect
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

lemma expect_real_smul {d : ℕ} (ψ : Fin d → ℂ) (c : ℝ) (M : Matrix (Fin d) (Fin d) ℂ) :
    expect ψ (c • M) = c * expect ψ M := by
  unfold expect
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul]

lemma kron_isHermitian {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (kron A B).IsHermitian := by
  ext p q
  rw [Matrix.conjTranspose_apply]
  simp only [kron, Matrix.of_apply, star_mul']
  have h1 := congrFun (congrFun hA (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm q).1
  have h2 := congrFun (congrFun hB (finProdFinEquiv.symm p).2) (finProdFinEquiv.symm q).2
  simp only [Matrix.conjTranspose_apply] at h1 h2
  rw [h1, h2, mul_comm]

lemma kron_add_left {d₁ d₂ : ℕ} (A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    kron (A₁ + A₂) B = kron A₁ B + kron A₂ B := by
  ext p q; simp [kron, add_mul]

lemma kron_add_right {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    kron A (B₁ + B₂) = kron A B₁ + kron A B₂ := by
  ext p q; simp [kron, mul_add]

lemma kron_sub_left {d₁ d₂ : ℕ} (A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    kron (A₁ - A₂) B = kron A₁ B - kron A₂ B := by
  ext p q; simp [kron, sub_mul]

lemma kron_sub_right {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    kron A (B₁ - B₂) = kron A B₁ - kron A B₂ := by
  ext p q; simp [kron, mul_sub]

lemma kron_smul_left {d₁ d₂ : ℕ} (c : ℂ) (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    kron (c • A) B = c • kron A B := by
  ext p q; simp [kron, mul_assoc]

lemma kron_smul_right {d₁ d₂ : ℕ} (c : ℂ) (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    kron A (c • B) = c • kron A B := by
  ext p q; simp [kron]; ring

lemma frobSq_reshape {dA dB : ℕ} (ψ : Fin (dA * dB) → ℂ) :
    frobSq (reshape ψ) = vecNormSq ψ := by
  unfold frobSq vecNormSq reshape
  rw [← Fintype.sum_prod_type']
  simpa [Matrix.of_apply] using
    (Equiv.sum_comp finProdFinEquiv (fun p : Fin (dA * dB) => ‖ψ p‖ ^ 2))

lemma kron_rsmul_left {d₁ d₂ : ℕ} (c : ℝ) (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    kron (c • A) B = c • kron A B := by
  ext p q; simp [kron, Complex.real_smul, mul_assoc]

lemma kron_rsmul_right {d₁ d₂ : ℕ} (c : ℝ) (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    kron A (c • B) = c • kron A B := by
  ext p q; simp [kron, Complex.real_smul]; ring

private lemma isHermitian_real_smul {d : ℕ} (c : ℝ) {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) : (c • M).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  have h1 := congrFun (congrFun hM i) j
  simp only [Matrix.conjTranspose_apply] at h1
  simp [Complex.real_smul, h1]

private lemma real_smul_inv_cancel {d : ℕ} {c : ℝ} (hc : c ≠ 0) (M : Matrix (Fin d) (Fin d) ℂ) :
    c • (c⁻¹ • M) = M := by
  rw [smul_smul, mul_inv_cancel₀ hc, one_smul]

lemma expect_kron {dA dB : ℕ} (ψ : Fin (dA * dB) → ℂ)
    (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ) :
    expect ψ (kron A B) = bipExpect (reshape ψ) A B := by
  unfold expect bipExpect
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp_rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [kron, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, reshape, Matrix.of_apply]
  trans ∑ j : Fin dB, ∑ i : Fin dA, ∑ i' : Fin dA, ∑ j' : Fin dB,
      star (ψ (finProdFinEquiv (i, j))) * A i i' * B j j' * ψ (finProdFinEquiv (i', j'))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_mul]
    trans ∑ j' : Fin dB, ∑ i' : Fin dA, ∑ i : Fin dA,
        star (ψ (finProdFinEquiv (i, j))) * A i i' * B j j' * ψ (finProdFinEquiv (i', j'))
    · rw [Finset.sum_comm]
      have hswap : ∀ i' : Fin dA,
          ∑ i : Fin dA, ∑ j' : Fin dB,
            star (ψ (finProdFinEquiv (i, j))) * A i i' * B j j' * ψ (finProdFinEquiv (i', j')) =
          ∑ j' : Fin dB, ∑ i : Fin dA,
            star (ψ (finProdFinEquiv (i, j))) * A i i' * B j j' * ψ (finProdFinEquiv (i', j')) :=
        fun _ => Finset.sum_comm
      simp_rw [hswap]
      exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i' _ =>
        Finset.sum_congr rfl fun i _ => by ring

/-- Eigenvalue bound from uniform expectation bound on unit vectors. -/
lemma eigenvalues_abs_le_of_expect {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hMH : M.IsHermitian) {C : ℝ}
    (hbound : ∀ ψ : Fin d → ℂ, vecNormSq ψ = 1 → |expect ψ M| ≤ C) :
    ∀ i : Fin d, -C ≤ hMH.eigenvalues i ∧ hMH.eigenvalues i ≤ C := by
  intro i
  let v : Fin d → ℂ := ⇑(hMH.eigenvectorBasis i)
  have hv_norm : vecNormSq v = 1 := by
    have h1 : ‖hMH.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hMH.eigenvectorBasis.orthonormal.1 i]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [vecNormSq, v] using h1
  have hv_exp : expect v M = hMH.eigenvalues i := by
    unfold expect
    simpa [v, RCLike.re_to_complex] using (hMH.eigenvalues_eq i).symm
  have hle := hbound v hv_norm
  rw [hv_exp] at hle
  exact abs_le.mp hle

/-- Expectation value of a Hermitian contraction is bounded by `vecNormSq ψ`. -/
lemma abs_expect_le_of_eigenvalues {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hMH : M.IsHermitian) {C : ℝ} (_hC : 0 ≤ C)
    (heig : ∀ i : Fin d, -C ≤ hMH.eigenvalues i ∧ hMH.eigenvalues i ≤ C)
    (ψ : Fin d → ℂ) :
    |expect ψ M| ≤ C * vecNormSq ψ := by
  -- Expand ψ in the orthonormal eigenvector basis e_i = hMH.eigenvectorBasis i.
  let e := hMH.eigenvectorBasis
  let x : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 ψ
  have hx_norm : ∑ i : Fin d, ‖inner ℂ (e i) x‖ ^ 2 = vecNormSq ψ := by
    have h1 := e.sum_sq_norm_inner_right x
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [vecNormSq, x, WithLp.ofLp_toLp] using h1
  have hx_exp : expect ψ M = ∑ i : Fin d, hMH.eigenvalues i * ‖inner ℂ (e i) x‖ ^ 2 := by
    have h1 : (dotProduct (star ψ) (M *ᵥ ψ)) = inner ℂ x (Matrix.toEuclideanLin M x) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    have h2 : Matrix.toEuclideanLin M x = ∑ i : Fin d, ((hMH.eigenvalues i : ℂ) * inner ℂ (e i) x) • e i := by
      conv_lhs => rw [← e.sum_repr' x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      have hev : Matrix.toEuclideanLin M (e i) = (hMH.eigenvalues i : ℂ) • e i := by
        ext j
        have := congrFun (hMH.mulVec_eigenvectorBasis i) j
        simpa [e, RCLike.ofReal_eq_complex_ofReal] using this
      rw [hev, smul_smul, mul_comm]
    have h3 : inner ℂ x (Matrix.toEuclideanLin M x) =
        ∑ i : Fin d, (hMH.eigenvalues i : ℂ) * (star (inner ℂ (e i) x) * inner ℂ (e i) x) := by
      rw [h2, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, ← inner_conj_symm x (e i), Complex.star_def]
      ring
    unfold expect
    rw [h1, h3, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hst : (star (inner ℂ (e i) x) * inner ℂ (e i) x) = ((‖inner ℂ (e i) x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hst, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
  rw [hx_exp, ← hx_norm, Finset.mul_sum]
  calc |∑ i : Fin d, hMH.eigenvalues i * ‖inner ℂ (e i) x‖ ^ 2|
      ≤ ∑ i : Fin d, |hMH.eigenvalues i * ‖inner ℂ (e i) x‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, C * ‖inner ℂ (e i) x‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖inner ℂ (e i) x‖)]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr (heig i)) (sq_nonneg _)

/-- For any two Hermitian involutions `U, V`, `|bipExpect ξ U V| ≤ frobSq ξ`. -/
lemma abs_bipExpect_involution {dA dB : ℕ} (ξ : Matrix (Fin dA) (Fin dB) ℂ)
    (U : Matrix (Fin dA) (Fin dA) ℂ) (V : Matrix (Fin dB) (Fin dB) ℂ)
    (hUH : U.IsHermitian) (hUsq : U * U = 1)
    (hVH : V.IsHermitian) (hVsq : V * V = 1) :
    |bipExpect ξ U V| ≤ frobSq ξ := by
  have hVT_H : Vᵀ.IsHermitian := by
    ext i j; have := congrFun (congrFun hVH j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
  have hVT_sq : Vᵀ * Vᵀ = 1 := by rw [← Matrix.transpose_mul, hVsq, Matrix.transpose_one]
  have hnorm_U : frobSq (U * ξ) = frobSq ξ := by
    rw [frobSq_eq_trace, frobSq_eq_trace, Matrix.conjTranspose_mul, hUH]
    have h1 : ξᴴ * U * (U * ξ) = ξᴴ * (U * U) * ξ := by simp only [Matrix.mul_assoc]
    rw [h1, hUsq, Matrix.mul_one]
  have hnorm_V : frobSq (ξ * Vᵀ) = frobSq ξ := by
    rw [frobSq_eq_trace, frobSq_eq_trace, Matrix.conjTranspose_mul, hVT_H]
    have h1 : Vᵀ * ξᴴ * (ξ * Vᵀ) = Vᵀ * (ξᴴ * ξ * Vᵀ) := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    have h2 : ξᴴ * ξ * Vᵀ * Vᵀ = ξᴴ * ξ * (Vᵀ * Vᵀ) := by simp only [Matrix.mul_assoc]
    rw [h2, hVT_sq, Matrix.mul_one]
  have hinner : bipExpect ξ U V = (inner ℂ (toVec (U * ξ)) (toVec (ξ * Vᵀ))).re := by
    unfold bipExpect
    rw [inner_toVec]
    congr 1
    have htr : ∑ i : Fin dA, ∑ j : Fin dB, star ((U * ξ) i j) * (ξ * Vᵀ) i j =
        Matrix.trace ((U * ξ)ᴴ * (ξ * Vᵀ)) := by
      rw [Matrix.trace, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [htr, Matrix.conjTranspose_mul, hUH]
    simp only [Matrix.mul_assoc]
  rw [hinner]
  have h1 : |(inner ℂ (toVec (U * ξ)) (toVec (ξ * Vᵀ))).re| ≤
      ‖inner ℂ (toVec (U * ξ)) (toVec (ξ * Vᵀ))‖ := Complex.abs_re_le_norm _
  have h2 : ‖inner ℂ (toVec (U * ξ)) (toVec (ξ * Vᵀ))‖ ≤
      ‖toVec (U * ξ)‖ * ‖toVec (ξ * Vᵀ)‖ := norm_inner_le_norm _ _
  have h3 : ‖toVec (U * ξ)‖ = ‖toVec ξ‖ := by
    have hsq : ‖toVec (U * ξ)‖ ^ 2 = ‖toVec ξ‖ ^ 2 := by rw [norm_toVec_sq, norm_toVec_sq, hnorm_U]
    nlinarith [norm_nonneg (toVec (U * ξ)), norm_nonneg (toVec ξ)]
  have h4 : ‖toVec (ξ * Vᵀ)‖ = ‖toVec ξ‖ := by
    have hsq : ‖toVec (ξ * Vᵀ)‖ ^ 2 = ‖toVec ξ‖ ^ 2 := by rw [norm_toVec_sq, norm_toVec_sq, hnorm_V]
    nlinarith [norm_nonneg (toVec (ξ * Vᵀ)), norm_nonneg (toVec ξ)]
  rw [h3, h4, ← sq, norm_toVec_sq] at h2
  exact le_trans h1 h2

/-- For any two Hermitian contractions `A, B`, `|bipExpect ξ A B| ≤ frobSq ξ`. -/
lemma abs_bipExpect_contraction {dA dB : ℕ} (ξ : Matrix (Fin dA) (Fin dB) ℂ)
    (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ)
    (hAH : A.IsHermitian) (hAe : ∀ i, -1 ≤ hAH.eigenvalues i ∧ hAH.eigenvalues i ≤ 1)
    (hBH : B.IsHermitian) (hBe : ∀ j, -1 ≤ hBH.eigenvalues j ∧ hBH.eigenvalues j ≤ 1) :
    |bipExpect ξ A B| ≤ frobSq ξ := by
  obtain ⟨kA, wA, UA, hwA, hwAs, hUA, hA_eq⟩ := hermitian_contraction_convex_hull A hAH hAe
  obtain ⟨kB, wB, VB, hwB, hwBs, hVB, hB_eq⟩ := hermitian_contraction_convex_hull B hBH hBe
  have hbip_A : ∀ (B' : Matrix (Fin dB) (Fin dB) ℂ),
      bipExpect ξ (∑ a, (wA a : ℂ) • UA a) B' = ∑ a, wA a * bipExpect ξ (UA a) B' := fun B' => by
    unfold bipExpect
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hbip_B : ∀ (A' : Matrix (Fin dA) (Fin dA) ℂ),
      bipExpect ξ A' (∑ b, (wB b : ℂ) • VB b) = ∑ b, wB b * bipExpect ξ A' (VB b) := fun A' => by
    unfold bipExpect
    rw [Matrix.transpose_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hA_eq, hB_eq, hbip_A]
  simp_rw [hbip_B]
  calc |∑ a : Fin kA, wA a * ∑ b : Fin kB, wB b * bipExpect ξ (UA a) (VB b)|
      ≤ ∑ a : Fin kA, |wA a * ∑ b : Fin kB, wB b * bipExpect ξ (UA a) (VB b)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin kA, wA a * ∑ b : Fin kB, wB b * frobSq ξ := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (hwA a)]
        refine mul_le_mul_of_nonneg_left ?_ (hwA a)
        calc |∑ b : Fin kB, wB b * bipExpect ξ (UA a) (VB b)|
            ≤ ∑ b : Fin kB, |wB b * bipExpect ξ (UA a) (VB b)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b : Fin kB, wB b * frobSq ξ := by
              refine Finset.sum_le_sum fun b _ => ?_
              rw [abs_mul, abs_of_nonneg (hwB b)]
              exact mul_le_mul_of_nonneg_left
                (abs_bipExpect_involution ξ (UA a) (VB b) (hUA a).1 (hUA a).2 (hVB b).1 (hVB b).2)
                (hwB b)
    _ = frobSq ξ := by
        have h1 : ∀ a, wA a * ∑ b : Fin kB, wB b * frobSq ξ = wA a * frobSq ξ := fun a => by
          rw [← Finset.sum_mul, hwBs, one_mul]
        simp_rw [h1]
        rw [← Finset.sum_mul, hwAs, one_mul]

/-- Tsirelson's bound for arbitrary finite-dimensional Hermitian contractions (no overlap needed,
taking `p = 1` in `arbitrary_dim_contraction_chsh_bound`). -/
lemma tsirelson_contraction_bound {dA dB : ℕ}
    (ψ : Matrix (Fin dA) (Fin dB) ℂ) (hψ : frobSq ψ = 1)
    (A₀ A₁ : Matrix (Fin dA) (Fin dA) ℂ) (B₀ B₁ : Matrix (Fin dB) (Fin dB) ℂ)
    (hA₀H : A₀.IsHermitian) (hA₀e : ∀ i, -1 ≤ hA₀H.eigenvalues i ∧ hA₀H.eigenvalues i ≤ 1)
    (hA₁H : A₁.IsHermitian) (hA₁e : ∀ i, -1 ≤ hA₁H.eigenvalues i ∧ hA₁H.eigenvalues i ≤ 1)
    (hB₀H : B₀.IsHermitian) (hB₀e : ∀ j, -1 ≤ hB₀H.eigenvalues j ∧ hB₀H.eigenvalues j ≤ 1)
    (hB₁H : B₁.IsHermitian) (hB₁e : ∀ j, -1 ≤ hB₁H.eigenvalues j ∧ hB₁H.eigenvalues j ≤ 1) :
    |chshExpect ψ A₀ A₁ B₀ B₁| ≤ 2 * Real.sqrt 2 := by
  have hdA : 0 < dA := by
    by_contra h
    have h0 : dA = 0 := by omega
    subst h0; simp [frobSq] at hψ
  have hdB : 0 < dB := by
    by_contra h
    have h0 : dB = 0 := by omega
    subst h0; simp [frobSq] at hψ
  let u : Fin dA → ℂ := Pi.single ⟨0, hdA⟩ 1
  let v : Fin dB → ℂ := Pi.single ⟨0, hdB⟩ 1
  have hu : ∑ i : Fin dA, ‖u i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single ⟨0, hdA⟩]
    · simp [u]
    · intro i _ hi; simp [u, Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv : ∑ j : Fin dB, ‖v j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single ⟨0, hdB⟩]
    · simp [v]
    · intro j _ hj; simp [v, Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hceil1 : chshCeil 1 = 2 * Real.sqrt 2 := by unfold chshCeil; norm_num
  rw [← hceil1]
  exact arbitrary_dim_contraction_chsh_bound ψ hψ A₀ A₁ B₀ B₁
    hA₀H hA₀e hA₁H hA₁e hB₀H hB₀e hB₁H hB₁e 1 (by norm_num) u v hu hv
    (by linarith [sq_nonneg ‖∑ i : Fin dA, ∑ j : Fin dB, star (u i * v j) * ψ i j‖])

/-! ## Section 2: Recursive `n`-Party MABK & Svetlichny Operators on Kronecker Products -/

/-- A single party with arbitrary local Hilbert dimension `dim` and two Hermitian contractions
`A, A'` (eigenvalues in `[-1, 1]`). -/
structure LocalParty where
  dim : ℕ
  A : Matrix (Fin dim) (Fin dim) ℂ
  A' : Matrix (Fin dim) (Fin dim) ℂ
  hAH : A.IsHermitian
  hA'H : A'.IsHermitian
  hAe : ∀ i, -1 ≤ hAH.eigenvalues i ∧ hAH.eigenvalues i ≤ 1
  hA'e : ∀ i, -1 ≤ hA'H.eigenvalues i ∧ hA'H.eigenvalues i ≤ 1

/-- A nonempty sequence of `n ≥ 1` parties. -/
inductive PartyGroup : Type
  | single (p : LocalParty) : PartyGroup
  | cons (p : LocalParty) (rest : PartyGroup) : PartyGroup

namespace PartyGroup

/-- Number of parties `n ≥ 1` in a `PartyGroup`. -/
def len : PartyGroup → ℕ
  | single _ => 1
  | cons _ rest => rest.len + 1

lemma len_pos (g : PartyGroup) : 1 ≤ g.len := by
  cases g <;> simp [len]

/-- Total Hilbert-space dimension `∏ p.dim` of a `PartyGroup`. -/
def dim : PartyGroup → ℕ
  | single p => p.dim
  | cons p rest => p.dim * rest.dim

/-- Concatenate two party groups `gS` and `gT` (representing a bipartition `S | T`). -/
def append : PartyGroup → PartyGroup → PartyGroup
  | single p, gT => cons p gT
  | cons p rest, gT => cons p (append rest gT)

lemma len_append (gS gT : PartyGroup) : (gS.append gT).len = gS.len + gT.len := by
  induction gS with
  | single p => simp [append, len]; omega
  | cons p rest ih => simp [append, len, ih]; omega

lemma dim_append (gS gT : PartyGroup) : (gS.append gT).dim = gS.dim * gT.dim := by
  induction gS with
  | single p => rfl
  | cons p rest ih => simp [append, dim, ih, Nat.mul_assoc]

/-- Canonical associativity equivalence `Fin (a * (b * c)) ≃ Fin ((a * b) * c)`. -/
def assocEquiv (a b c : ℕ) : Fin (a * (b * c)) ≃ Fin ((a * b) * c) :=
  finProdFinEquiv.symm.trans <|
    (Equiv.prodCongr (Equiv.refl (Fin a)) finProdFinEquiv.symm).trans <|
      (Equiv.prodAssoc (Fin a) (Fin b) (Fin c)).symm.trans <|
        (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin c))).trans finProdFinEquiv

/-- Canonical tensor-associativity equivalence `Fin (gS.append gT).dim ≃ Fin (gS.dim * gT.dim)`. -/
def appendEquiv : (gS gT : PartyGroup) → Fin (gS.append gT).dim ≃ Fin (gS.dim * gT.dim)
  | single _, _ => Equiv.refl _
  | cons p rest, gT =>
      finProdFinEquiv.symm.trans <|
        (Equiv.prodCongr (Equiv.refl (Fin p.dim)) (appendEquiv rest gT)).trans <|
          (Equiv.prodCongr (Equiv.refl (Fin p.dim)) finProdFinEquiv.symm).trans <|
            (Equiv.prodAssoc (Fin p.dim) (Fin rest.dim) (Fin gT.dim)).symm.trans <|
              (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin gT.dim))).trans finProdFinEquiv

end PartyGroup

/-- Recursive MABK operator pair `(K_n, K'_n)` on `g.dim`-dimensional Kronecker product space. -/
noncomputable def mabkPair :
    (g : PartyGroup) → Matrix (Fin g.dim) (Fin g.dim) ℂ × Matrix (Fin g.dim) (Fin g.dim) ℂ
  | .single p => (p.A, p.A')
  | .cons p rest =>
      let K := (mabkPair rest).1
      let K' := (mabkPair rest).2
      ((1 / 2 : ℝ) • (kron p.A (K + K') + kron p.A' (K - K')),
       (1 / 2 : ℝ) • (kron p.A' (K + K') - kron p.A (K - K')))

/-- Recursive MABK operator `K_n` on `g.dim`-dimensional Kronecker product space. -/
noncomputable def mabkK (g : PartyGroup) : Matrix (Fin g.dim) (Fin g.dim) ℂ := (mabkPair g).1

/-- Conjugate recursive MABK operator `K'_n` on `g.dim`-dimensional Kronecker product space. -/
noncomputable def mabkK' (g : PartyGroup) : Matrix (Fin g.dim) (Fin g.dim) ℂ := (mabkPair g).2

lemma mabkK_single (p : LocalParty) : mabkK (.single p) = p.A := rfl
lemma mabkK'_single (p : LocalParty) : mabkK' (.single p) = p.A' := rfl

lemma mabkK_cons (p : LocalParty) (rest : PartyGroup) :
    mabkK (.cons p rest) =
      (1 / 2 : ℝ) • (kron p.A (mabkK rest + mabkK' rest) +
                     kron p.A' (mabkK rest - mabkK' rest)) := rfl

lemma mabkK'_cons (p : LocalParty) (rest : PartyGroup) :
    mabkK' (.cons p rest) =
      (1 / 2 : ℝ) • (kron p.A' (mabkK rest + mabkK' rest) -
                     kron p.A (mabkK rest - mabkK' rest)) := rfl

/-- Standard normalized `n`-party MABK operator `M_n = 2 K_n` (equals standard CHSH at `n = 2`). -/
noncomputable def mabkOp (g : PartyGroup) : Matrix (Fin g.dim) (Fin g.dim) ℂ :=
  (2 : ℝ) • mabkK g

/-- Standard normalized `n`-party Svetlichny operator `S_n = 2 (K_n + K'_n)`. -/
noncomputable def svetlichnyOp (g : PartyGroup) : Matrix (Fin g.dim) (Fin g.dim) ℂ :=
  (2 : ℝ) • (mabkK g + mabkK' g)

/-- Exact cancellation identity `K_{cons p g} + K'_{cons p g} = p.A ⊗ K'_g + p.A' ⊗ K_g`. -/
lemma mabk_add_cons (p : LocalParty) (rest : PartyGroup) :
    mabkK (.cons p rest) + mabkK' (.cons p rest) =
      kron p.A (mabkK' rest) + kron p.A' (mabkK rest) := by
  change ((1 / 2 : ℝ) • (kron p.A (mabkK rest + mabkK' rest) +
                         kron p.A' (mabkK rest - mabkK' rest)) +
          (1 / 2 : ℝ) • (kron p.A' (mabkK rest + mabkK' rest) -
                         kron p.A (mabkK rest - mabkK' rest)) :
      Matrix (Fin (p.dim * rest.dim)) (Fin (p.dim * rest.dim)) ℂ) =
    kron p.A (mabkK' rest) + kron p.A' (mabkK rest)
  simp only [kron_add_right, kron_sub_right]
  module

/-- Exact cancellation identity `K_{cons p g} - K'_{cons p g} = p.A ⊗ K_g - p.A' ⊗ K'_g`. -/
lemma mabk_sub_cons (p : LocalParty) (rest : PartyGroup) :
    mabkK (.cons p rest) - mabkK' (.cons p rest) =
      kron p.A (mabkK rest) - kron p.A' (mabkK' rest) := by
  change ((1 / 2 : ℝ) • (kron p.A (mabkK rest + mabkK' rest) +
                         kron p.A' (mabkK rest - mabkK' rest)) -
          (1 / 2 : ℝ) • (kron p.A' (mabkK rest + mabkK' rest) -
                         kron p.A (mabkK rest - mabkK' rest)) :
      Matrix (Fin (p.dim * rest.dim)) (Fin (p.dim * rest.dim)) ℂ) =
    kron p.A (mabkK rest) - kron p.A' (mabkK' rest)
  simp only [kron_add_right, kron_sub_right]
  module

/-- Hermiticity of `mabkK g` and `mabkK' g` for every `PartyGroup`. -/
lemma mabk_isHermitian (g : PartyGroup) :
    (mabkK g).IsHermitian ∧ (mabkK' g).IsHermitian := by
  induction g with
  | single p => exact ⟨p.hAH, p.hA'H⟩
  | cons p rest ih =>
    have hsum : (mabkK rest + mabkK' rest).IsHermitian := ih.1.add ih.2
    have hsub : (mabkK rest - mabkK' rest).IsHermitian := ih.1.sub ih.2
    rw [mabkK_cons, mabkK'_cons]
    exact ⟨isHermitian_real_smul _ ((kron_isHermitian p.hAH hsum).add (kron_isHermitian p.hA'H hsub)),
           isHermitian_real_smul _ ((kron_isHermitian p.hA'H hsum).sub (kron_isHermitian p.hAH hsub))⟩

/-! ## Section 3: Inductive Operator-Norm Bounds `‖K_m‖ ≤ √(2^(m-1))` & `‖K_m ± K'_m‖ ≤ √(2^m)` -/

/-- **Inductive Operator-Norm Bound for `n`-Party Kronecker MABK Operators:**
For every `g : PartyGroup` (of `m = g.len ≥ 1` parties, arbitrary local dimensions and local
Hermitian contractions) and every unit vector `ψ : Fin g.dim → ℂ`:
`|expect ψ (mabkK g)| ≤ √(2^(m-1))` and `|expect ψ (mabkK' g)| ≤ √(2^(m-1))`. -/
theorem mabk_norm_bound (g : PartyGroup) :
    (∀ ψ : Fin g.dim → ℂ, vecNormSq ψ = 1 → |expect ψ (mabkK g)| ≤ Real.sqrt ((2 : ℝ) ^ (g.len - 1))) ∧
    (∀ ψ : Fin g.dim → ℂ, vecNormSq ψ = 1 → |expect ψ (mabkK' g)| ≤ Real.sqrt ((2 : ℝ) ^ (g.len - 1))) := by
  induction g with
  | single p =>
    have h1 : Real.sqrt ((2 : ℝ) ^ (1 - 1)) = 1 := by norm_num
    simp only [PartyGroup.len, mabkK_single, mabkK'_single, h1]
    constructor
    · intro ψ hψ
      have hψ' : vecNormSq (d := p.dim) ψ = 1 := hψ
      have h := abs_expect_le_of_eigenvalues p.hAH (by norm_num) p.hAe ψ
      rw [hψ', mul_one] at h; exact h
    · intro ψ hψ
      have hψ' : vecNormSq (d := p.dim) ψ = 1 := hψ
      have h := abs_expect_le_of_eigenvalues p.hA'H (by norm_num) p.hA'e ψ
      rw [hψ', mul_one] at h; exact h
  | cons p rest ih =>
    set c : ℝ := Real.sqrt ((2 : ℝ) ^ (rest.len - 1))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    let V₀ : Matrix (Fin rest.dim) (Fin rest.dim) ℂ := c⁻¹ • mabkK rest
    let V₁ : Matrix (Fin rest.dim) (Fin rest.dim) ℂ := c⁻¹ • mabkK' rest
    have hH_rest := mabk_isHermitian rest
    have hV₀H : V₀.IsHermitian := isHermitian_real_smul c⁻¹ hH_rest.1
    have hV₁H : V₁.IsHermitian := isHermitian_real_smul c⁻¹ hH_rest.2
    have hV₀e : ∀ j, -1 ≤ hV₀H.eigenvalues j ∧ hV₀H.eigenvalues j ≤ 1 :=
      eigenvalues_abs_le_of_expect hV₀H fun φ hφ => by
        dsimp [V₀]
        rw [expect_real_smul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hc_pos))]
        calc c⁻¹ * |expect φ (mabkK rest)| ≤ c⁻¹ * c :=
              mul_le_mul_of_nonneg_left (ih.1 φ hφ) (inv_nonneg.mpr (le_of_lt hc_pos))
          _ = 1 := inv_mul_cancel₀ hc_ne
    have hV₁e : ∀ j, -1 ≤ hV₁H.eigenvalues j ∧ hV₁H.eigenvalues j ≤ 1 :=
      eigenvalues_abs_le_of_expect hV₁H fun φ hφ => by
        dsimp [V₁]
        rw [expect_real_smul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hc_pos))]
        calc c⁻¹ * |expect φ (mabkK' rest)| ≤ c⁻¹ * c :=
              mul_le_mul_of_nonneg_left (ih.2 φ hφ) (inv_nonneg.mpr (le_of_lt hc_pos))
          _ = 1 := inv_mul_cancel₀ hc_ne
    have hpow : (1 / 2 : ℝ) * c * (2 * Real.sqrt 2) = Real.sqrt ((2 : ℝ) ^ ((rest.len + 1) - 1)) := by
      have hlen : 1 ≤ rest.len := rest.len_pos
      calc (1 / 2 : ℝ) * c * (2 * Real.sqrt 2)
          = c * Real.sqrt 2 := by ring
        _ = Real.sqrt ((2 : ℝ) ^ (rest.len - 1) * 2) := by
              dsimp [c]; rw [← Real.sqrt_mul (by positivity)]
        _ = Real.sqrt ((2 : ℝ) ^ ((rest.len + 1) - 1)) := by
              congr 1; rw [← pow_succ]; congr 1; omega
    have hscale : ∀ (X : Matrix (Fin rest.dim) (Fin rest.dim) ℂ),
        X = c • (c⁻¹ • X) := fun X => (real_smul_inv_cancel hc_ne X).symm
    have hbip_s : ∀ (ψ : Fin (p.dim * rest.dim) → ℂ) (A : Matrix (Fin p.dim) (Fin p.dim) ℂ)
        (V : Matrix (Fin rest.dim) (Fin rest.dim) ℂ),
        bipExpect (reshape ψ) A (c • V) = c * bipExpect (reshape ψ) A V := fun ψ A V => by
      unfold bipExpect
      rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    constructor
    · intro ψ hψ
      dsimp only [PartyGroup.dim] at ψ hψ ⊢
      have hM_norm : frobSq (reshape ψ) = 1 := by rw [frobSq_reshape, hψ]
      have hexp : expect ψ (mabkK (.cons p rest)) =
          ((1 / 2 : ℝ) * c) * chshExpect (reshape ψ) p.A p.A' V₀ V₁ := by
        rw [mabkK_cons]
        simp only [kron_add_right, kron_sub_right, expect_real_smul, expect_add, expect_sub,
          expect_kron]
        have hK0 : mabkK rest = c • V₀ := hscale (mabkK rest)
        have hK1 : mabkK' rest = c • V₁ := hscale (mabkK' rest)
        rw [hK0, hK1, hbip_s, hbip_s, hbip_s, hbip_s]
        unfold chshExpect; ring
      rw [hexp, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * c)]
      calc (1 / 2 : ℝ) * c * |chshExpect (reshape ψ) p.A p.A' V₀ V₁|
          ≤ (1 / 2 : ℝ) * c * (2 * Real.sqrt 2) :=
            mul_le_mul_of_nonneg_left
              (tsirelson_contraction_bound (reshape ψ) hM_norm p.A p.A' V₀ V₁
                p.hAH p.hAe p.hA'H p.hA'e hV₀H hV₀e hV₁H hV₁e)
              (by positivity)
        _ = Real.sqrt ((2 : ℝ) ^ ((PartyGroup.cons p rest).len - 1)) := hpow
    · intro ψ hψ
      dsimp only [PartyGroup.dim] at ψ hψ ⊢
      have hM_norm : frobSq (reshape ψ) = 1 := by rw [frobSq_reshape, hψ]
      have hnegAH : (-p.A).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, p.hAH]
      have hnegAe : ∀ i, -1 ≤ hnegAH.eigenvalues i ∧ hnegAH.eigenvalues i ≤ 1 :=
        eigenvalues_abs_le_of_expect hnegAH fun φ hφ => by
          have : expect φ (-p.A) = -expect φ p.A := by
            unfold expect; rw [Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]
          rw [this, abs_neg]
          have h := abs_expect_le_of_eigenvalues p.hAH (by norm_num) p.hAe φ
          rw [hφ, mul_one] at h; exact h
      have hexp : expect ψ (mabkK' (.cons p rest)) =
          ((1 / 2 : ℝ) * c) * chshExpect (reshape ψ) p.A' (-p.A) V₀ V₁ := by
        rw [mabkK'_cons]
        simp only [kron_add_right, kron_sub_right, expect_real_smul, expect_add, expect_sub,
          expect_kron]
        have hK0 : mabkK rest = c • V₀ := hscale (mabkK rest)
        have hK1 : mabkK' rest = c • V₁ := hscale (mabkK' rest)
        have hbip_neg : ∀ (V : Matrix (Fin rest.dim) (Fin rest.dim) ℂ),
            bipExpect (reshape ψ) (-p.A) V = -bipExpect (reshape ψ) p.A V := fun V => by
          unfold bipExpect
          rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
        rw [hK0, hK1, hbip_s, hbip_s, hbip_s, hbip_s]
        unfold chshExpect
        rw [hbip_neg V₀, hbip_neg V₁]; ring
      rw [hexp, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * c)]
      calc (1 / 2 : ℝ) * c * |chshExpect (reshape ψ) p.A' (-p.A) V₀ V₁|
          ≤ (1 / 2 : ℝ) * c * (2 * Real.sqrt 2) :=
            mul_le_mul_of_nonneg_left
              (tsirelson_contraction_bound (reshape ψ) hM_norm p.A' (-p.A) V₀ V₁
                p.hA'H p.hA'e hnegAH hnegAe hV₀H hV₀e hV₁H hV₁e)
              (by positivity)
        _ = Real.sqrt ((2 : ℝ) ^ ((PartyGroup.cons p rest).len - 1)) := hpow

/-- Rescaled MABK operators `U₀ = K_g / √(2^(m-1))` and `U₁ = K'_g / √(2^(m-1))` are Hermitian
contractions (eigenvalues in `[-1, 1]`). -/
lemma mabk_rescaled_contractions (g : PartyGroup) :
    let c := Real.sqrt ((2 : ℝ) ^ (g.len - 1))
    let U₀ := c⁻¹ • mabkK g
    let U₁ := c⁻¹ • mabkK' g
    ∃ (hU₀H : U₀.IsHermitian) (hU₁H : U₁.IsHermitian),
      (∀ i, -1 ≤ hU₀H.eigenvalues i ∧ hU₀H.eigenvalues i ≤ 1) ∧
      (∀ i, -1 ≤ hU₁H.eigenvalues i ∧ hU₁H.eigenvalues i ≤ 1) := by
  intro c U₀ U₁
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hH := mabk_isHermitian g
  have hB := mabk_norm_bound g
  have hU₀H : U₀.IsHermitian := isHermitian_real_smul c⁻¹ hH.1
  have hU₁H : U₁.IsHermitian := isHermitian_real_smul c⁻¹ hH.2
  refine ⟨hU₀H, hU₁H, ?_, ?_⟩
  · exact eigenvalues_abs_le_of_expect hU₀H fun ψ hψ => by
      dsimp [U₀]; rw [expect_real_smul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hc_pos))]
      calc c⁻¹ * |expect ψ (mabkK g)| ≤ c⁻¹ * c :=
            mul_le_mul_of_nonneg_left (hB.1 ψ hψ) (inv_nonneg.mpr (le_of_lt hc_pos))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hc_pos)
  · exact eigenvalues_abs_le_of_expect hU₁H fun ψ hψ => by
      dsimp [U₁]; rw [expect_real_smul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hc_pos))]
      calc c⁻¹ * |expect ψ (mabkK' g)| ≤ c⁻¹ * c :=
            mul_le_mul_of_nonneg_left (hB.2 ψ hψ) (inv_nonneg.mpr (le_of_lt hc_pos))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hc_pos)

/-- For `2 ≤ g.len`, the Svetlichny combinations `(K_g ± K'_g) / √(2^m)` are Hermitian
contractions (proved via `mabk_add_cons` / `mabk_sub_cons` + triangle inequality). -/
lemma svetlichny_rescaled_contractions (g : PartyGroup) (hg : 2 ≤ g.len) :
    let cm := Real.sqrt ((2 : ℝ) ^ g.len)
    let Up := cm⁻¹ • (mabkK g + mabkK' g)
    let Um := cm⁻¹ • (mabkK g - mabkK' g)
    ∃ (hUpH : Up.IsHermitian) (hUmH : Um.IsHermitian),
      (∀ i, -1 ≤ hUpH.eigenvalues i ∧ hUpH.eigenvalues i ≤ 1) ∧
      (∀ i, -1 ≤ hUmH.eigenvalues i ∧ hUmH.eigenvalues i ≤ 1) := by
  cases g with
  | single p => simp [PartyGroup.len] at hg
  | cons p rest =>
    intro cm Up Um
    have hcm_pos : 0 < cm := Real.sqrt_pos.mpr (by positivity)
    set c := Real.sqrt ((2 : ℝ) ^ (rest.len - 1))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have h2c : 2 * c = cm := by
      have hlen : 1 ≤ rest.len := rest.len_pos
      dsimp [c, cm]
      calc 2 * Real.sqrt ((2 : ℝ) ^ (rest.len - 1))
          = Real.sqrt ((2 : ℝ) ^ 2) * Real.sqrt ((2 : ℝ) ^ (rest.len - 1)) := by norm_num
        _ = Real.sqrt ((2 : ℝ) ^ 2 * (2 : ℝ) ^ (rest.len - 1)) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt ((2 : ℝ) ^ (PartyGroup.cons p rest).len) := by
              congr 1; rw [← pow_add]; congr 1; simp [PartyGroup.len]; omega
    obtain ⟨hV₀H, hV₁H, hV₀e, hV₁e⟩ := mabk_rescaled_contractions rest
    have hK0 : mabkK rest = c • (c⁻¹ • mabkK rest) :=
      (real_smul_inv_cancel (ne_of_gt hc_pos) _).symm
    have hK1 : mabkK' rest = c • (c⁻¹ • mabkK' rest) :=
      (real_smul_inv_cancel (ne_of_gt hc_pos) _).symm
    have hH := mabk_isHermitian (.cons p rest)
    have hUpH : Up.IsHermitian := isHermitian_real_smul cm⁻¹ (hH.1.add hH.2)
    have hUmH : Um.IsHermitian := isHermitian_real_smul cm⁻¹ (hH.1.sub hH.2)
    have hterm_le : ∀ (ψ : Fin (p.dim * rest.dim) → ℂ), vecNormSq ψ = 1 →
        ∀ (A : Matrix (Fin p.dim) (Fin p.dim) ℂ) (hAH : A.IsHermitian)
          (_ : ∀ i, -1 ≤ hAH.eigenvalues i ∧ hAH.eigenvalues i ≤ 1)
          (V : Matrix (Fin rest.dim) (Fin rest.dim) ℂ) (hVH : V.IsHermitian)
          (_ : ∀ j, -1 ≤ hVH.eigenvalues j ∧ hVH.eigenvalues j ≤ 1),
          |expect ψ (kron A (c • V))| ≤ c := fun ψ hψ A hAH hAe V hVH hVe => by
      rw [kron_rsmul_right, expect_real_smul, expect_kron, abs_mul, abs_of_nonneg (le_of_lt hc_pos)]
      have h1 := abs_bipExpect_contraction (reshape ψ) A V hAH hAe hVH hVe
      rw [frobSq_reshape, hψ] at h1
      calc c * |bipExpect (reshape ψ) A V| ≤ c * 1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc_pos)
        _ = c := mul_one c
    refine ⟨hUpH, hUmH, ?_, ?_⟩
    · exact eigenvalues_abs_le_of_expect hUpH fun ψ hψ => by
        dsimp only [Up]
        rw [mabk_add_cons]
        dsimp only [PartyGroup.dim] at ψ hψ
        change |expect ψ (cm⁻¹ • (kron p.A (mabkK' rest) + kron p.A' (mabkK rest)))| ≤ 1
        rw [expect_real_smul, expect_add, hK1, hK0,
            abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hcm_pos))]
        have h1 := hterm_le ψ hψ p.A p.hAH p.hAe _ hV₁H hV₁e
        have h2 := hterm_le ψ hψ p.A' p.hA'H p.hA'e _ hV₀H hV₀e
        have htri : |expect ψ (kron p.A (c • (c⁻¹ • mabkK' rest))) +
            expect ψ (kron p.A' (c • (c⁻¹ • mabkK rest)))| ≤ cm := by
          linarith [abs_add_le
            (expect ψ (kron p.A (c • (c⁻¹ • mabkK' rest))))
            (expect ψ (kron p.A' (c • (c⁻¹ • mabkK rest))))]
        calc cm⁻¹ * |expect ψ (kron p.A (c • (c⁻¹ • mabkK' rest))) +
              expect ψ (kron p.A' (c • (c⁻¹ • mabkK rest)))|
            ≤ cm⁻¹ * cm := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (le_of_lt hcm_pos))
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hcm_pos)
    · exact eigenvalues_abs_le_of_expect hUmH fun ψ hψ => by
        dsimp only [Um]
        rw [mabk_sub_cons]
        dsimp only [PartyGroup.dim] at ψ hψ
        change |expect ψ (cm⁻¹ • (kron p.A (mabkK rest) - kron p.A' (mabkK' rest)))| ≤ 1
        rw [expect_real_smul, expect_sub, hK0, hK1,
            abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hcm_pos))]
        have h1 := hterm_le ψ hψ p.A p.hAH p.hAe _ hV₀H hV₀e
        have h2 := hterm_le ψ hψ p.A' p.hA'H p.hA'e _ hV₁H hV₁e
        have htri : |expect ψ (kron p.A (c • (c⁻¹ • mabkK rest))) -
            expect ψ (kron p.A' (c • (c⁻¹ • mabkK' rest)))| ≤ cm := by
          linarith [abs_sub
            (expect ψ (kron p.A (c • (c⁻¹ • mabkK rest))))
            (expect ψ (kron p.A' (c • (c⁻¹ • mabkK' rest))))]
        calc cm⁻¹ * |expect ψ (kron p.A (c • (c⁻¹ • mabkK rest))) -
              expect ψ (kron p.A' (c • (c⁻¹ • mabkK' rest)))|
            ≤ cm⁻¹ * cm := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (le_of_lt hcm_pos))
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hcm_pos)

/-! ## Section 4: Exact Kronecker Bipartition Splitting & End-to-End GME Ceilings -/

/-- Reindexing a matrix by an equivalence `e : Fin d₁ ≃ Fin d₂` preserves expectation values. -/
private def reindexMat {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (M : Matrix (Fin d₁) (Fin d₁) ℂ) :
    Matrix (Fin d₂) (Fin d₂) ℂ :=
  Matrix.of fun i j => M (e.symm i) (e.symm j)

private lemma expect_reindexMat {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (M : Matrix (Fin d₁) (Fin d₁) ℂ)
    (ψ : Fin d₁ → ℂ) :
    expect (fun q => ψ (e.symm q)) (reindexMat e M) = expect ψ M := by
  unfold expect reindexMat
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => by simp

/-- Associativity of `kron` under `PartyGroup.assocEquiv`:
`reindexMat (assocEquiv a b c) (kron A (kron B C)) = kron (kron A B) C`. -/
private lemma kron_assoc_reindex {a b c : ℕ}
    (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ) (C : Matrix (Fin c) (Fin c) ℂ) :
    reindexMat (PartyGroup.assocEquiv a b c) (kron A (kron B C)) = kron (kron A B) C := by
  ext p q
  simp only [reindexMat, kron, Matrix.of_apply, PartyGroup.assocEquiv, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
    Equiv.refl_apply, Equiv.prodAssoc_apply, Equiv.symm_apply_apply, Prod.map_fst, Prod.map_snd]
  ring

/-- **Exact Kronecker Bipartition Splitting (Collins et al. 2002):**
For ANY two party groups `gS` and `gT`, under the canonical associativity reindexing
`e = PartyGroup.appendEquiv gS gT : Fin (gS.append gT).dim ≃ Fin (gS.dim * gT.dim)`:
- `reindexMat e (mabkK (gS.append gT)) = (1/2) (K_S ⊗ (K_T + K'_T) + K'_S ⊗ (K_T - K'_T))`
- `reindexMat e (mabkK' (gS.append gT)) = (1/2) (K'_S ⊗ (K_T + K'_T) - K_S ⊗ (K_T - K'_T))`. -/
theorem mabk_append_split (gS gT : PartyGroup) :
    let e := PartyGroup.appendEquiv gS gT
    reindexMat e (mabkK (gS.append gT)) =
      (1 / 2 : ℝ) • (kron (mabkK gS) (mabkK gT + mabkK' gT) +
                     kron (mabkK' gS) (mabkK gT - mabkK' gT)) ∧
    reindexMat e (mabkK' (gS.append gT)) =
      (1 / 2 : ℝ) • (kron (mabkK' gS) (mabkK gT + mabkK' gT) -
                     kron (mabkK gS) (mabkK gT - mabkK' gT)) := by
  induction gS with
  | single p =>
    constructor
    · ext i j; rfl
    · ext i j; rfl
  | cons p rest ih =>
    let e_cons : Fin (p.dim * (rest.append gT).dim) ≃ Fin ((p.dim * rest.dim) * gT.dim) :=
      PartyGroup.appendEquiv (.cons p rest) gT
    have hstep : ∀ M : Matrix (Fin (p.dim * (rest.append gT).dim)) (Fin (p.dim * (rest.append gT).dim)) ℂ,
        reindexMat e_cons M =
          reindexMat (PartyGroup.assocEquiv p.dim rest.dim gT.dim)
            (reindexMat
              (finProdFinEquiv.symm.trans <|
                (Equiv.prodCongr (Equiv.refl (Fin p.dim)) (PartyGroup.appendEquiv rest gT)).trans
                  finProdFinEquiv) M) := fun M => by
      have heq : e_cons =
          (finProdFinEquiv.symm.trans <|
            (Equiv.prodCongr (Equiv.refl (Fin p.dim)) (PartyGroup.appendEquiv rest gT)).trans
              finProdFinEquiv).trans (PartyGroup.assocEquiv p.dim rest.dim gT.dim) := by
        refine Equiv.ext fun x => ?_
        simp only [e_cons, PartyGroup.appendEquiv, PartyGroup.assocEquiv, Equiv.trans_apply,
          Equiv.symm_apply_apply]
        rfl
      ext i j
      simp only [reindexMat, Matrix.of_apply, heq, Equiv.symm_trans_apply]
    have hkron_mid : ∀ (A : Matrix (Fin p.dim) (Fin p.dim) ℂ)
        (B : Matrix (Fin (rest.append gT).dim) (Fin (rest.append gT).dim) ℂ),
        reindexMat e_cons (kron A B) =
          reindexMat (PartyGroup.assocEquiv p.dim rest.dim gT.dim)
            (kron A (reindexMat (PartyGroup.appendEquiv rest gT) B)) := fun A B => by
      rw [hstep]
      congr 1
      ext i j
      simp only [reindexMat, kron, Matrix.of_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
        Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.refl_apply,
        Equiv.symm_apply_apply, Prod.map_fst, Prod.map_snd]
    have hre_add : ∀ {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (X Y : Matrix (Fin d₁) (Fin d₁) ℂ),
        reindexMat e (X + Y) = reindexMat e X + reindexMat e Y := fun _ _ _ => by
      ext i j; simp [reindexMat]
    have hre_sub : ∀ {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (X Y : Matrix (Fin d₁) (Fin d₁) ℂ),
        reindexMat e (X - Y) = reindexMat e X - reindexMat e Y := fun _ _ _ => by
      ext i j; simp [reindexMat]
    have hre_rsmul : ∀ {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (c : ℝ) (X : Matrix (Fin d₁) (Fin d₁) ℂ),
        reindexMat e (c • X) = c • reindexMat e X := fun _ _ _ => by
      ext i j; simp [reindexMat]
    have hih_add : reindexMat (PartyGroup.appendEquiv rest gT)
        (mabkK (rest.append gT) + mabkK' (rest.append gT)) =
        kron (mabkK rest) (mabkK' gT) + kron (mabkK' rest) (mabkK gT) := by
      rw [hre_add, ih.1, ih.2]
      simp only [kron_add_right, kron_sub_right]
      module
    have hih_sub : reindexMat (PartyGroup.appendEquiv rest gT)
        (mabkK (rest.append gT) - mabkK' (rest.append gT)) =
        kron (mabkK rest) (mabkK gT) - kron (mabkK' rest) (mabkK' gT) := by
      rw [hre_sub, ih.1, ih.2]
      simp only [kron_add_right, kron_sub_right]
      module
    constructor
    · change reindexMat e_cons
        ((1 / 2 : ℝ) • (kron p.A (mabkK (rest.append gT) + mabkK' (rest.append gT)) +
                        kron p.A' (mabkK (rest.append gT) - mabkK' (rest.append gT)))) =
        (1 / 2 : ℝ) •
          (kron ((1 / 2 : ℝ) • (kron p.A (mabkK rest + mabkK' rest) +
                                kron p.A' (mabkK rest - mabkK' rest))) (mabkK gT + mabkK' gT) +
           kron ((1 / 2 : ℝ) • (kron p.A' (mabkK rest + mabkK' rest) -
                                kron p.A (mabkK rest - mabkK' rest))) (mabkK gT - mabkK' gT))
      rw [hre_rsmul, hre_add, hkron_mid, hkron_mid, hih_add, hih_sub]
      simp only [kron_add_right, kron_sub_right, hre_add, hre_sub, kron_assoc_reindex,
        kron_add_left, kron_sub_left, kron_rsmul_left]
      module
    · change reindexMat e_cons
        ((1 / 2 : ℝ) • (kron p.A' (mabkK (rest.append gT) + mabkK' (rest.append gT)) -
                        kron p.A (mabkK (rest.append gT) - mabkK' (rest.append gT)))) =
        (1 / 2 : ℝ) •
          (kron ((1 / 2 : ℝ) • (kron p.A' (mabkK rest + mabkK' rest) -
                                kron p.A (mabkK rest - mabkK' rest))) (mabkK gT + mabkK' gT) -
           kron ((1 / 2 : ℝ) • (kron p.A (mabkK rest + mabkK' rest) +
                                kron p.A' (mabkK rest - mabkK' rest))) (mabkK gT - mabkK' gT))
      rw [hre_rsmul, hre_sub, hkron_mid, hkron_mid, hih_add, hih_sub]
      simp only [kron_add_right, kron_sub_right, hre_add, hre_sub, kron_assoc_reindex,
        kron_add_left, kron_sub_left, kron_rsmul_left]
      module

/-- **End-to-End Kronecker-Product Theorem 1 (MABK GME Ceiling, `n ≥ 2`):**
For ANY two party groups `gS, gT` (`n = gS.len + gT.len ≥ 2`), arbitrary local dimensions and
local Hermitian contractions `(A_k, A'_k)`, ANY normalized `n`-party pure state
`ψ : Fin (gS.append gT).dim → ℂ`, and ANY unit biseparable product state `u ⊗ v` across `gS | gT`
with overlap `‖⟨u ⊗ v, ψ⟩‖² ≥ 1 - p` (`0 ≤ p ≤ 1/2`):
`|expect ψ (mabkOp (gS.append gT))| ≤ √(2^n) · √(1 + 4 p (1 - p))`.
Zero `hchsh`, operator-norm, or bipartition-splitting hypotheses! -/
theorem kronecker_mabk_gme_ceiling (gS gT : PartyGroup)
    (ψ : Fin (gS.append gT).dim → ℂ) (hψ : vecNormSq ψ = 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hph : p ≤ 1 / 2)
    (u : Fin gS.dim → ℂ) (v : Fin gT.dim → ℂ)
    (hu : ∑ i : Fin gS.dim, ‖u i‖ ^ 2 = 1) (hv : ∑ j : Fin gT.dim, ‖v j‖ ^ 2 = 1)
    (hov : 1 - p ≤ ‖∑ i : Fin gS.dim, ∑ j : Fin gT.dim,
      star (u i * v j) * ψ ((PartyGroup.appendEquiv gS gT).symm (finProdFinEquiv (i, j)))‖ ^ 2) :
    |expect ψ (mabkOp (gS.append gT))| ≤
      Real.sqrt ((2 : ℝ) ^ (gS.append gT).len) * Real.sqrt (1 + 4 * p * (1 - p)) := by
  set e := PartyGroup.appendEquiv gS gT
  let ψ' : Fin (gS.dim * gT.dim) → ℂ := fun q => ψ (e.symm q)
  let Mψ : Matrix (Fin gS.dim) (Fin gT.dim) ℂ := reshape ψ'
  have hMψ_norm : frobSq Mψ = 1 := by
    rw [frobSq_reshape]
    unfold vecNormSq ψ'
    rw [Equiv.sum_comp e.symm (fun q => ‖ψ q‖ ^ 2)]
    exact hψ
  set cm := Real.sqrt ((2 : ℝ) ^ (gS.len - 1))
  set cr := Real.sqrt ((2 : ℝ) ^ (gT.len - 1))
  have hcm_pos : 0 < cm := Real.sqrt_pos.mpr (by positivity)
  have hcr_pos : 0 < cr := Real.sqrt_pos.mpr (by positivity)
  let U₀ : Matrix (Fin gS.dim) (Fin gS.dim) ℂ := cm⁻¹ • mabkK gS
  let U₁ : Matrix (Fin gS.dim) (Fin gS.dim) ℂ := cm⁻¹ • mabkK' gS
  let V₀ : Matrix (Fin gT.dim) (Fin gT.dim) ℂ := cr⁻¹ • mabkK gT
  let V₁ : Matrix (Fin gT.dim) (Fin gT.dim) ℂ := cr⁻¹ • mabkK' gT
  obtain ⟨hU₀H, hU₁H, hU₀e, hU₁e⟩ := mabk_rescaled_contractions gS
  obtain ⟨hV₀H, hV₁H, hV₀e, hV₁e⟩ := mabk_rescaled_contractions gT
  have hKS0 : mabkK gS = cm • U₀ := (real_smul_inv_cancel (ne_of_gt hcm_pos) _).symm
  have hKS1 : mabkK' gS = cm • U₁ := (real_smul_inv_cancel (ne_of_gt hcm_pos) _).symm
  have hKT0 : mabkK gT = cr • V₀ := (real_smul_inv_cancel (ne_of_gt hcr_pos) _).symm
  have hKT1 : mabkK' gT = cr • V₁ := (real_smul_inv_cancel (ne_of_gt hcr_pos) _).symm
  have hprod : cm * cr = Real.sqrt ((2 : ℝ) ^ ((gS.append gT).len - 2)) := by
    have hm := gS.len_pos
    have hr := gT.len_pos
    dsimp [cm, cr]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; rw [← pow_add]; congr 1; rw [PartyGroup.len_append]; omega
  have hexp_eq : expect ψ (mabkOp (gS.append gT)) =
      Real.sqrt ((2 : ℝ) ^ ((gS.append gT).len - 2)) * chshExpect Mψ U₀ U₁ V₀ V₁ := by
    unfold mabkOp
    rw [expect_real_smul, ← expect_reindexMat e (mabkK (gS.append gT)) ψ,
        (mabk_append_split gS gT).1]
    change 2 * expect ψ' _ = _
    simp only [kron_add_right, kron_sub_right, expect_real_smul, expect_add, expect_sub,
      expect_kron]
    have hscale_bip : ∀ (A : Matrix (Fin gS.dim) (Fin gS.dim) ℂ)
        (B : Matrix (Fin gT.dim) (Fin gT.dim) ℂ),
        bipExpect Mψ (cm • A) (cr • B) = (cm * cr) * bipExpect Mψ A B := fun A B => by
      unfold bipExpect
      simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
      ring
    rw [hKS0, hKS1, hKT0, hKT1]
    change 2 * (1 / 2 * (bipExpect Mψ (cm • U₀) (cr • V₀) +
        bipExpect Mψ (cm • U₀) (cr • V₁) +
        (bipExpect Mψ (cm • U₁) (cr • V₀) -
         bipExpect Mψ (cm • U₁) (cr • V₁)))) = _
    rw [hscale_bip, hscale_bip, hscale_bip, hscale_bip, hprod]
    unfold chshExpect; ring
  have hn : 2 ≤ (gS.append gT).len := by
    rw [PartyGroup.len_append]; linarith [gS.len_pos, gT.len_pos]
  rw [hexp_eq]
  exact mabk_matrix_gme_ceiling (gS.append gT).len hn Mψ hMψ_norm U₀ U₁ V₀ V₁
    hU₀H hU₀e hU₁H hU₁e hV₀H hV₀e hV₁H hV₁e p hp0 hph u v hu hv hov

/-- **End-to-End Kronecker-Product Theorem 1 (Svetlichny GME Ceiling, `n ≥ 3`):**
For ANY two party groups `gS, gT` with `2 ≤ gS.len` (always achievable across any bipartition
when `n = gS.len + gT.len ≥ 3`), arbitrary local dimensions and local Hermitian contractions,
ANY normalized `n`-party pure state `ψ`, and ANY unit biseparable product state `u ⊗ v` across
`gS | gT` with overlap `≥ 1 - p` (`0 ≤ p ≤ 1/2`):
`|expect ψ (svetlichnyOp (gS.append gT))| ≤ √(2^(n+1)) · √(1 + 4 p (1 - p))`. -/
theorem kronecker_svetlichny_gme_ceiling (gS gT : PartyGroup) (hgS : 2 ≤ gS.len)
    (ψ : Fin (gS.append gT).dim → ℂ) (hψ : vecNormSq ψ = 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hph : p ≤ 1 / 2)
    (u : Fin gS.dim → ℂ) (v : Fin gT.dim → ℂ)
    (hu : ∑ i : Fin gS.dim, ‖u i‖ ^ 2 = 1) (hv : ∑ j : Fin gT.dim, ‖v j‖ ^ 2 = 1)
    (hov : 1 - p ≤ ‖∑ i : Fin gS.dim, ∑ j : Fin gT.dim,
      star (u i * v j) * ψ ((PartyGroup.appendEquiv gS gT).symm (finProdFinEquiv (i, j)))‖ ^ 2) :
    |expect ψ (svetlichnyOp (gS.append gT))| ≤
      Real.sqrt ((2 : ℝ) ^ ((gS.append gT).len + 1)) * Real.sqrt (1 + 4 * p * (1 - p)) := by
  set e := PartyGroup.appendEquiv gS gT
  let ψ' : Fin (gS.dim * gT.dim) → ℂ := fun q => ψ (e.symm q)
  let Mψ : Matrix (Fin gS.dim) (Fin gT.dim) ℂ := reshape ψ'
  have hMψ_norm : frobSq Mψ = 1 := by
    rw [frobSq_reshape]
    unfold vecNormSq ψ'
    rw [Equiv.sum_comp e.symm (fun q => ‖ψ q‖ ^ 2)]
    exact hψ
  set cm' := Real.sqrt ((2 : ℝ) ^ gS.len)
  set cr := Real.sqrt ((2 : ℝ) ^ (gT.len - 1))
  have hcm_pos : 0 < cm' := Real.sqrt_pos.mpr (by positivity)
  have hcr_pos : 0 < cr := Real.sqrt_pos.mpr (by positivity)
  let Up : Matrix (Fin gS.dim) (Fin gS.dim) ℂ := cm'⁻¹ • (mabkK gS + mabkK' gS)
  let Um : Matrix (Fin gS.dim) (Fin gS.dim) ℂ := cm'⁻¹ • (mabkK gS - mabkK' gS)
  let V₀ : Matrix (Fin gT.dim) (Fin gT.dim) ℂ := cr⁻¹ • mabkK gT
  let V₁ : Matrix (Fin gT.dim) (Fin gT.dim) ℂ := cr⁻¹ • mabkK' gT
  obtain ⟨hUpH, hUmH, hUpe, hUme⟩ := svetlichny_rescaled_contractions gS hgS
  obtain ⟨hV₀H, hV₁H, hV₀e, hV₁e⟩ := mabk_rescaled_contractions gT
  have hprod : cm' * cr = Real.sqrt ((2 : ℝ) ^ ((gS.append gT).len - 1)) := by
    have hr := gT.len_pos
    dsimp [cm', cr]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; rw [← pow_add]; congr 1; rw [PartyGroup.len_append]; omega
  -- Reindexed K_{S ++ T} + K'_{S ++ T} = K_S ⊗ K'_T + K'_S ⊗ K_T
  --   = (1/2) * ((K_S + K'_S) ⊗ (K'_T + K_T) + (K_S - K'_S) ⊗ (K'_T - K_T)).
  have hsplit_svet : reindexMat e (mabkK (gS.append gT) + mabkK' (gS.append gT)) =
      (1 / 2 : ℝ) •
        (kron (mabkK gS + mabkK' gS) (mabkK' gT + mabkK gT) +
         kron (mabkK gS - mabkK' gS) (mabkK' gT - mabkK gT)) := by
    have hadd : reindexMat e (mabkK (gS.append gT) + mabkK' (gS.append gT)) =
        reindexMat e (mabkK (gS.append gT)) + reindexMat e (mabkK' (gS.append gT)) := by
      ext i j; simp [reindexMat]
    rw [hadd, (mabk_append_split gS gT).1, (mabk_append_split gS gT).2]
    simp only [kron_add_left, kron_sub_left, kron_add_right, kron_sub_right]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hexp_eq : expect ψ (svetlichnyOp (gS.append gT)) =
      Real.sqrt ((2 : ℝ) ^ ((gS.append gT).len - 1)) * chshExpect Mψ Up Um V₁ V₀ := by
    unfold svetlichnyOp
    rw [expect_real_smul, ← expect_reindexMat e (mabkK (gS.append gT) + mabkK' (gS.append gT)) ψ,
        hsplit_svet]
    change 2 * expect ψ' _ = _
    simp only [kron_add_right, kron_sub_right, expect_real_smul, expect_add, expect_sub,
      expect_kron]
    have hKSp : mabkK gS + mabkK' gS = cm' • Up :=
      (real_smul_inv_cancel (ne_of_gt hcm_pos) _).symm
    have hKSm : mabkK gS - mabkK' gS = cm' • Um :=
      (real_smul_inv_cancel (ne_of_gt hcm_pos) _).symm
    have hKT0 : mabkK gT = cr • V₀ := (real_smul_inv_cancel (ne_of_gt hcr_pos) _).symm
    have hKT1 : mabkK' gT = cr • V₁ := (real_smul_inv_cancel (ne_of_gt hcr_pos) _).symm
    have hscale_bip : ∀ (A : Matrix (Fin gS.dim) (Fin gS.dim) ℂ)
        (B : Matrix (Fin gT.dim) (Fin gT.dim) ℂ),
        bipExpect Mψ (cm' • A) (cr • B) = (cm' * cr) * bipExpect Mψ A B := fun A B => by
      unfold bipExpect
      simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
      ring
    rw [hKSp, hKSm, hKT0, hKT1]
    change 2 * (1 / 2 * (bipExpect Mψ (cm' • Up) (cr • V₁) +
        bipExpect Mψ (cm' • Up) (cr • V₀) +
        (bipExpect Mψ (cm' • Um) (cr • V₁) -
         bipExpect Mψ (cm' • Um) (cr • V₀)))) = _
    rw [hscale_bip, hscale_bip, hscale_bip, hscale_bip, hprod]
    unfold chshExpect; ring
  have hn : 3 ≤ (gS.append gT).len := by
    rw [PartyGroup.len_append]; linarith [gT.len_pos]
  rw [hexp_eq]
  exact svetlichny_matrix_gme_ceiling (gS.append gT).len hn Mψ hMψ_norm Up Um V₁ V₀
    hUpH hUpe hUmH hUme hV₁H hV₁e hV₀H hV₀e p hp0 hph u v hu hv hov

end BellCeilings.Multipartite
