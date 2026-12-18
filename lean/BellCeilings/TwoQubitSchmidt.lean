import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import BellCeilings.CHSHCeiling

/-!
# Explicit 2×2 Schmidt Decomposition & Two-Qubit Finite-Matrix CHSH Ceiling

This file proves the finite-matrix two-qubit CHSH ceiling without Bloch-vector or Schmidt-form
hypotheses:
1. `schmidt_two_qubit`: Every normalized `2 × 2` amplitude matrix `M` (`∑ a b, ‖M a b‖² = 1`)
   factors as `M = U * diag(√(1 - p), √p) * Vᴴ` with `2 × 2` unitaries `U, V` and `p ∈ [0, 1/2]`.
2. `schmidt_max_product_overlap`: Every unit product state `x ⊗ y` satisfies
   `‖⟨x ⊗ y, M⟩‖² ≤ 1 - p` (so `p ≤ 1 - ‖⟨x ⊗ y, M⟩‖²`).
3. `traceless_involution_bloch`: Every traceless `2 × 2` Hermitian involution has a real unit
   Bloch vector `(ax, ay, az) ∈ S²`.
4. `two_qubit_matrix_chsh_bound`: Combining (1)–(3) with `BellCeilings.CHSH.two_qubit_chsh_bound`,
   every normalized two-qubit state `M` and traceless `2 × 2` Hermitian involutions `A₀, A₁, B₀, B₁`
   obey `|Re ⟨M | CHSH(A₀, A₁, B₀, B₁) | M⟩| ≤ chshCeil q` whenever some unit product state has
   overlap `≥ 1 - q`.
-/

namespace BellCeilings.TwoQubit

open scoped BigOperators Matrix ComplexConjugate
open BellCeilings.CHSH

/-- Helper: `∑ a, star (M *ᵥ x) a * (M *ᵥ y) a = dotProduct (star x) ((Mᴴ * M) *ᵥ y)`. -/
private lemma mulVec_inner_eq (M : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → ℂ) :
    ∑ a : Fin 2, star ((M *ᵥ x) a) * (M *ᵥ y) a = dotProduct (star x) ((Mᴴ * M) *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Pi.star_apply, Fin.sum_univ_two, star_add, star_mul']
  ring

private lemma star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Helper: `‖M *ᵥ x‖²` as a real number equals `(dotProduct (star x) ((Mᴴ * M) *ᵥ x)).re`. -/
private lemma mulVec_norm_sq_eq (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    ∑ a : Fin 2, ‖(M *ᵥ x) a‖ ^ 2 = (dotProduct (star x) ((Mᴴ * M) *ᵥ x)).re := by
  have h1 := congrArg Complex.re (mulVec_inner_eq M x x)
  rw [← h1, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => (star_mul_self_re _).symm

/-- **Explicit 2×2 Schmidt Decomposition:**
Every `M : Matrix (Fin 2) (Fin 2) ℂ` with `∑ a b, ‖M a b‖² = 1` admits `p ∈ [0, 1/2]` and
`2 × 2` unitary matrices `U, V` such that `M = U * diagonal ![√(1 - p), √p] * Vᴴ`. -/
theorem schmidt_two_qubit (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∑ a : Fin 2, ∑ b : Fin 2, ‖M a b‖ ^ 2 = 1) :
    ∃ (p : ℝ) (U V : Matrix (Fin 2) (Fin 2) ℂ),
      0 ≤ p ∧ p ≤ 1 / 2 ∧
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      M = U * Matrix.diagonal ![((Real.sqrt (1 - p) : ℝ) : ℂ), ((Real.sqrt p : ℝ) : ℂ)] * Vᴴ := by
  set H : Matrix (Fin 2) (Fin 2) ℂ := Mᴴ * M
  have hH : H.IsHermitian := by
    dsimp [H]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  let b := hH.eigenvectorBasis
  let lam : Fin 2 → ℝ := hH.eigenvalues
  have hlam_nn : ∀ k : Fin 2, 0 ≤ lam k := by
    intro k
    have heq := hH.eigenvalues_eq k
    simp only [RCLike.re_to_complex] at heq
    dsimp [lam]
    rw [heq, ← mulVec_norm_sq_eq M (⇑(b k))]
    exact Finset.sum_nonneg fun a _ => sq_nonneg _
  have hlam_sum : lam 0 + lam 1 = 1 := by
    have htrH : Matrix.trace H = (lam 0 : ℂ) + (lam 1 : ℂ) := by
      have hspec := hH.spectral_theorem
      have hU : (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
          (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
        Unitary.coe_star_mul_self hH.eigenvectorUnitary
      have h1 : Matrix.trace H =
          Matrix.trace (Matrix.diagonal (RCLike.ofReal ∘ lam)) := by
        conv_lhs => rw [hspec]
        simp only [Unitary.conjStarAlgAut_apply]
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        have hst : star (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
            (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) = 1 := hU
        rw [hst, Matrix.one_mul]
      rw [h1, Matrix.trace_diagonal, Fin.sum_univ_two]
      simp
    have htrM : (Matrix.trace H).re = 1 := by
      dsimp [H]
      rw [Matrix.trace, Fin.sum_univ_two]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      simp only [Complex.add_re, star_mul_self_re]
      rw [Fin.sum_univ_two] at hM
      simp only [Fin.sum_univ_two] at hM
      linarith
    have hre := congrArg Complex.re htrH
    rw [htrM] at hre
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    linarith
  -- Order indices (i₀, i₁) so lam i₁ ≤ lam i₀.
  let i₀ : Fin 2 := if lam 1 ≤ lam 0 then 0 else 1
  let i₁ : Fin 2 := if lam 1 ≤ lam 0 then 1 else 0
  have hi_ne : i₀ ≠ i₁ := by dsimp [i₀, i₁]; split_ifs <;> decide
  have hlam_ord : lam i₁ ≤ lam i₀ := by dsimp [i₀, i₁]; split_ifs with h <;> linarith
  have hlam_pair : lam i₀ + lam i₁ = 1 := by dsimp [i₀, i₁]; split_ifs <;> linarith
  set p : ℝ := lam i₁
  have hp0 : 0 ≤ p := hlam_nn i₁
  have hp_half : p ≤ 1 / 2 := by linarith
  have h1mp : lam i₀ = 1 - p := by linarith
  set σ₀ : ℝ := Real.sqrt (1 - p)
  set σ₁ : ℝ := Real.sqrt p
  have hσ₀_pos : 0 < σ₀ := Real.sqrt_pos.mpr (by linarith)
  have hσ₀_ne : (σ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσ₀_pos)
  have hσ₀_sq : σ₀ ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  have hσ₁_sq : σ₁ ^ 2 = p := Real.sq_sqrt hp0
  -- Right singular vectors v₀, v₁.
  let v₀ : Fin 2 → ℂ := ⇑(b i₀)
  let v₁ : Fin 2 → ℂ := ⇑(b i₁)
  have hv_orth : ∀ j k : Fin 2, dotProduct (star ⇑(b j)) ⇑(b k) = if j = k then 1 else 0 := by
    intro j k
    have h1 : inner ℂ (b j) (b k) = if j = k then 1 else 0 := orthonormal_iff_ite.mp b.orthonormal j k
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    exact h1
  have hv₀₀ : dotProduct (star v₀) v₀ = 1 := by simpa [v₀] using hv_orth i₀ i₀
  have hv₁₁ : dotProduct (star v₁) v₁ = 1 := by simpa [v₁] using hv_orth i₁ i₁
  have hv₀₁ : dotProduct (star v₀) v₁ = 0 := by simpa [v₀, v₁, hi_ne] using hv_orth i₀ i₁
  have hv₁₀ : dotProduct (star v₁) v₀ = 0 := by simpa [v₀, v₁, hi_ne.symm] using hv_orth i₁ i₀
  have hHv₀ : H *ᵥ v₀ = ((1 - p : ℝ) : ℂ) • v₀ := by
    have h1 := hH.mulVec_eigenvectorBasis i₀
    dsimp [v₀]; rw [h1, ← h1mp]
  have hHv₁ : H *ᵥ v₁ = (p : ℂ) • v₁ := by
    have h1 := hH.mulVec_eigenvectorBasis i₁
    dsimp [v₁]; rw [h1]
  -- Define unitary V with columns v₀, v₁.
  let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r c => if c = 0 then v₀ r else v₁ r
  have hV_unit : Vᴴ * V = 1 := by
    ext j k
    fin_cases j <;> fin_cases k
    · simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Fin.sum_univ_two] using hv₀₀
    · simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Fin.sum_univ_two] using hv₀₁
    · simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Fin.sum_univ_two] using hv₁₀
    · simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Fin.sum_univ_two] using hv₁₁
  have hV_unit' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV_unit
  -- Left singular vectors u₀, u₁.
  let u₀ : Fin 2 → ℂ := ((σ₀ : ℂ)⁻¹) • (M *ᵥ v₀)
  let u₁ : Fin 2 → ℂ :=
    if σ₁ = 0 then ![ -star (u₀ 1), star (u₀ 0) ] else ((σ₁ : ℂ)⁻¹) • (M *ᵥ v₁)
  have hu₀₀ : dotProduct (star u₀) u₀ = 1 := by
    have h1 : dotProduct (star (M *ᵥ v₀)) (M *ᵥ v₀) = ((1 - p : ℝ) : ℂ) := by
      rw [show dotProduct (star (M *ᵥ v₀)) (M *ᵥ v₀) = ∑ a : Fin 2, star ((M *ᵥ v₀) a) * (M *ᵥ v₀) a from rfl,
          mulVec_inner_eq, hHv₀, dotProduct_smul, smul_eq_mul, hv₀₀, mul_one]
    have h2 : dotProduct (star u₀) u₀ = ((σ₀ : ℂ)⁻¹ * (σ₀ : ℂ)⁻¹) * dotProduct (star (M *ᵥ v₀)) (M *ᵥ v₀) := by
      dsimp [u₀]
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀,
        Complex.star_def, Complex.conj_ofReal, Fin.sum_univ_two]
      ring
    rw [h2, h1, ← hσ₀_sq]; push_cast; field_simp [hσ₀_ne]
  have hu₁₁ : dotProduct (star u₁) u₁ = 1 := by
    dsimp [u₁]
    split_ifs with hσ₁
    · simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def, map_neg, Complex.conj_conj]
      have h0 := hu₀₀
      simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, Complex.star_def] at h0
      linear_combination h0
    · have hσ₁_ne : (σ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ₁
      have h1 : dotProduct (star (M *ᵥ v₁)) (M *ᵥ v₁) = (p : ℂ) := by
        rw [show dotProduct (star (M *ᵥ v₁)) (M *ᵥ v₁) = ∑ a : Fin 2, star ((M *ᵥ v₁) a) * (M *ᵥ v₁) a from rfl,
            mulVec_inner_eq, hHv₁, dotProduct_smul, smul_eq_mul, hv₁₁, mul_one]
      have h2 : dotProduct (star (((σ₁ : ℂ)⁻¹) • (M *ᵥ v₁))) (((σ₁ : ℂ)⁻¹) • (M *ᵥ v₁)) =
          ((σ₁ : ℂ)⁻¹ * (σ₁ : ℂ)⁻¹) * dotProduct (star (M *ᵥ v₁)) (M *ᵥ v₁) := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀,
          Complex.star_def, Complex.conj_ofReal, Fin.sum_univ_two]
        ring
      rw [h2, h1, ← hσ₁_sq]; push_cast; field_simp [hσ₁_ne]
  have hu₀₁ : dotProduct (star u₀) u₁ = 0 := by
    dsimp [u₁]
    split_ifs with hσ₁
    · simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def]
      ring
    · have h1 : dotProduct (star (M *ᵥ v₀)) (M *ᵥ v₁) = 0 := by
        rw [show dotProduct (star (M *ᵥ v₀)) (M *ᵥ v₁) = ∑ a : Fin 2, star ((M *ᵥ v₀) a) * (M *ᵥ v₁) a from rfl,
            mulVec_inner_eq, hHv₁, dotProduct_smul, smul_eq_mul, hv₀₁, mul_zero]
      have h2 : dotProduct (star u₀) (((σ₁ : ℂ)⁻¹) • (M *ᵥ v₁)) =
          ((σ₀ : ℂ)⁻¹ * (σ₁ : ℂ)⁻¹) * dotProduct (star (M *ᵥ v₀)) (M *ᵥ v₁) := by
        dsimp [u₀]
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀,
          Complex.star_def, Complex.conj_ofReal, Fin.sum_univ_two]
        ring
      rw [h2, h1, mul_zero]
  have hu₁₀ : dotProduct (star u₁) u₀ = 0 := by
    have hconj := congrArg star hu₀₁
    simp only [star_zero, dotProduct, Pi.star_apply, Fin.sum_univ_two, star_add, star_mul',
      star_star] at hconj ⊢
    linear_combination hconj
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r c => if c = 0 then u₀ r else u₁ r
  have hU_unit : Uᴴ * U = 1 := by
    ext j k
    fin_cases j <;> fin_cases k
    · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Fin.sum_univ_two] using hu₀₀
    · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Fin.sum_univ_two] using hu₀₁
    · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Fin.sum_univ_two] using hu₁₀
    · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Fin.sum_univ_two] using hu₁₁
  have hU_unit' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_unit
  -- Verify M * V = U * diagonal ![σ₀, σ₁].
  have hMV : M * V = U * Matrix.diagonal ![(σ₀ : ℂ), (σ₁ : ℂ)] := by
    ext a k
    fin_cases k
    · change (M * V) a 0 = (U * Matrix.diagonal ![(σ₀ : ℂ), (σ₁ : ℂ)]) a 0
      have hlhs : (M * V) a 0 = (M *ᵥ v₀) a := by
        simp [V, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hrhs : (U * Matrix.diagonal ![(σ₀ : ℂ), (σ₁ : ℂ)]) a 0 = u₀ a * (σ₀ : ℂ) := by
        simp [U, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hlhs, hrhs]
      change (M *ᵥ v₀) a = ((σ₀ : ℂ)⁻¹ * (M *ᵥ v₀) a) * (σ₀ : ℂ)
      field_simp [hσ₀_ne]
    · change (M * V) a 1 = (U * Matrix.diagonal ![(σ₀ : ℂ), (σ₁ : ℂ)]) a 1
      have hlhs : (M * V) a 1 = (M *ᵥ v₁) a := by
        simp [V, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hrhs : (U * Matrix.diagonal ![(σ₀ : ℂ), (σ₁ : ℂ)]) a 1 = u₁ a * (σ₁ : ℂ) := by
        simp [U, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hlhs, hrhs]
      by_cases hσ₁ : σ₁ = 0
      · have hpz : p = 0 := by rw [← hσ₁_sq, hσ₁]; norm_num
        have hnorm0 : ∑ r : Fin 2, ‖(M *ᵥ v₁) r‖ ^ 2 = 0 := by
          rw [mulVec_norm_sq_eq, hHv₁, hpz]; simp
        have hle : ‖(M *ᵥ v₁) a‖ ^ 2 ≤ 0 := by
          have := Finset.single_le_sum (fun r _ => sq_nonneg ‖(M *ᵥ v₁) r‖) (Finset.mem_univ a)
          linarith
        have hzero : (M *ᵥ v₁) a = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
        rw [hzero, hσ₁]; simp
      · have hσ₁_ne : (σ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ₁
        dsimp [u₁]
        simp only [hσ₁, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        field_simp [hσ₁_ne]
  have hfact : M = U * Matrix.diagonal ![(σ₀ : ℂ), (σ₁ : ℂ)] * Vᴴ := by
    calc M = M * (V * Vᴴ) := by rw [hV_unit', Matrix.mul_one]
      _ = (M * V) * Vᴴ := by rw [Matrix.mul_assoc]
      _ = U * Matrix.diagonal ![(σ₀ : ℂ), (σ₁ : ℂ)] * Vᴴ := by rw [hMV]
  exact ⟨p, U, V, hp0, hp_half, hU_unit, hU_unit', hV_unit, hV_unit', hfact⟩

/-- Helper: unitary multiplication preserves the Euclidean norm squared on `Fin 2 → ℂ`. -/
private lemma unitary_mulVec_norm_sq (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1)
    (x : Fin 2 → ℂ) :
    ∑ a : Fin 2, ‖(U *ᵥ x) a‖ ^ 2 = ∑ a : Fin 2, ‖x a‖ ^ 2 := by
  rw [mulVec_norm_sq_eq, hU, Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, Complex.add_re, star_mul_self_re]

/-- **Maximum Product Overlap in Schmidt Form:**
For `M = U * diag(√(1-p), √p) * Vᴴ` (`0 ≤ p ≤ 1/2`), every unit product state `x ⊗ y` satisfies
`‖∑ a b, star (x a * y b) * M a b‖² ≤ 1 - p`. -/
theorem schmidt_max_product_overlap (p : ℝ) (_hp0 : 0 ≤ p) (hph : p ≤ 1 / 2)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1)
    (x y : Fin 2 → ℂ)
    (hx : ∑ a : Fin 2, ‖x a‖ ^ 2 = 1) (hy : ∑ b : Fin 2, ‖y b‖ ^ 2 = 1) :
    let M := U * Matrix.diagonal ![((Real.sqrt (1 - p) : ℝ) : ℂ), ((Real.sqrt p : ℝ) : ℂ)] * Vᴴ
    ‖∑ a : Fin 2, ∑ b : Fin 2, star (x a * y b) * M a b‖ ^ 2 ≤ 1 - p := by
  intro M
  set σ₀ : ℝ := Real.sqrt (1 - p)
  set σ₁ : ℝ := Real.sqrt p
  have hσ₀_nn : 0 ≤ σ₀ := Real.sqrt_nonneg _
  have hσ₁_nn : 0 ≤ σ₁ := Real.sqrt_nonneg _
  have hσ_le : σ₁ ≤ σ₀ := Real.sqrt_le_sqrt (by linarith)
  set x' : Fin 2 → ℂ := Uᴴ *ᵥ x
  set ybar : Fin 2 → ℂ := fun b => star (y b)
  set y' : Fin 2 → ℂ := Vᴴ *ᵥ ybar
  have hx' : ∑ a : Fin 2, ‖x' a‖ ^ 2 = 1 := by
    have hUh : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hU
    rw [unitary_mulVec_norm_sq Uᴴ hUh x, hx]
  have hy' : ∑ b : Fin 2, ‖y' b‖ ^ 2 = 1 := by
    have hVh : (Vᴴ)ᴴ * Vᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hV
    have hybar : ∑ b : Fin 2, ‖ybar b‖ ^ 2 = 1 := by
      dsimp [ybar]; simp only [Complex.norm_conj]; exact hy
    rw [unitary_mulVec_norm_sq Vᴴ hVh ybar, hybar]
  -- Express overlap as star (x' 0) * σ₀ * y' 0 + star (x' 1) * σ₁ * y' 1.
  have hov_eq : ∑ a : Fin 2, ∑ b : Fin 2, star (x a * y b) * M a b =
      star (x' 0) * (σ₀ : ℂ) * y' 0 + star (x' 1) * (σ₁ : ℂ) * y' 1 := by
    dsimp [M, x', y', ybar, σ₀, σ₁]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_two, Complex.star_def, map_add, map_mul,
      Complex.conj_conj, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hov_eq]
  have hnorm_le : ‖star (x' 0) * (σ₀ : ℂ) * y' 0 + star (x' 1) * (σ₁ : ℂ) * y' 1‖ ≤
      σ₀ * (‖x' 0‖ * ‖y' 0‖ + ‖x' 1‖ * ‖y' 1‖) := by
    calc ‖star (x' 0) * (σ₀ : ℂ) * y' 0 + star (x' 1) * (σ₁ : ℂ) * y' 1‖
        ≤ ‖star (x' 0) * (σ₀ : ℂ) * y' 0‖ + ‖star (x' 1) * (σ₁ : ℂ) * y' 1‖ := norm_add_le _ _
      _ = σ₀ * (‖x' 0‖ * ‖y' 0‖) + σ₁ * (‖x' 1‖ * ‖y' 1‖) := by
            simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hσ₀_nn,
              Real.norm_of_nonneg hσ₁_nn]; ring
      _ ≤ σ₀ * (‖x' 0‖ * ‖y' 0‖) + σ₀ * (‖x' 1‖ * ‖y' 1‖) := by
            have := mul_le_mul_of_nonneg_right hσ_le (mul_nonneg (norm_nonneg (x' 1)) (norm_nonneg (y' 1)))
            linarith
      _ = σ₀ * (‖x' 0‖ * ‖y' 0‖ + ‖x' 1‖ * ‖y' 1‖) := by ring
  have hcs : (‖x' 0‖ * ‖y' 0‖ + ‖x' 1‖ * ‖y' 1‖) ^ 2 ≤ 1 := by
    rw [Fin.sum_univ_two] at hx' hy'
    have h1 : (‖x' 0‖ * ‖y' 0‖ + ‖x' 1‖ * ‖y' 1‖) ^ 2 ≤
        (‖x' 0‖ ^ 2 + ‖x' 1‖ ^ 2) * (‖y' 0‖ ^ 2 + ‖y' 1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x' 0‖ * ‖y' 1‖ - ‖x' 1‖ * ‖y' 0‖)]
    rw [hx', hy', mul_one] at h1
    exact h1
  have hsq_le : ‖star (x' 0) * (σ₀ : ℂ) * y' 0 + star (x' 1) * (σ₁ : ℂ) * y' 1‖ ^ 2 ≤
      σ₀ ^ 2 * (‖x' 0‖ * ‖y' 0‖ + ‖x' 1‖ * ‖y' 1‖) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hσ₀_sq : σ₀ ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  nlinarith [sq_nonneg σ₀]

/-- **Bloch Vector of a Traceless `2 × 2` Hermitian Involution:**
Every `A : Matrix (Fin 2) (Fin 2) ℂ` with `Aᴴ = A`, `A * A = 1`, and `Matrix.trace A = 0` has
a real unit Bloch vector `(ax, ay, az)` with `ax² + ay² + az² = 1` reconstructing all 4 entries. -/
lemma traceless_involution_bloch (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hH : A.IsHermitian) (hsq : A * A = 1) (htr : Matrix.trace A = 0) :
    let ax : ℝ := (A 0 1).re
    let ay : ℝ := -(A 0 1).im
    let az : ℝ := (A 0 0).re
    ax ^ 2 + ay ^ 2 + az ^ 2 = 1 ∧
    A 0 0 = (az : ℂ) ∧ A 1 1 = -(az : ℂ) ∧
    A 0 1 = ⟨ax, -ay⟩ ∧ A 1 0 = ⟨ax, ay⟩ := by
  intro ax ay az
  have h00_conj : star (A 0 0) = A 0 0 := congrFun (congrFun hH 0) 0
  have h10_conj : A 1 0 = star (A 0 1) := (congrFun (congrFun hH 1) 0).symm
  have h00_im : (A 0 0).im = 0 := by
    have := congrArg Complex.im h00_conj
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hA00 : A 0 0 = (az : ℂ) := Complex.ext rfl (by simpa using h00_im)
  have hA11 : A 1 1 = -(az : ℂ) := by
    have h1 : A 0 0 + A 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using htr
    rw [hA00] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hA01 : A 0 1 = ⟨ax, -ay⟩ := Complex.ext rfl (by dsimp [ay]; ring)
  have hA10 : A 1 0 = ⟨ax, ay⟩ := by
    rw [h10_conj, hA01]; exact Complex.ext rfl (by simp)
  have h00_sq : (A * A) 0 0 = 1 := congrFun (congrFun hsq 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00_sq
  rw [hA00, hA01, hA10] at h00_sq
  have hre := congrArg Complex.re h00_sq
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re] at hre
  refine ⟨by linarith, hA00, hA11, hA01, hA10⟩

/-- Helper: expectation value `⟨M | A ⊗ B | M⟩` in the Schmidt basis `M = U * D * Vᴴ` equals
`Tr(D * (Uᴴ A U) * D * (Vᴴ Bᵀ V))`. -/
private lemma two_qubit_corr_eq_trace (U V D A B : Matrix (Fin 2) (Fin 2) ℂ) :
    let M := U * D * Vᴴ
    ∑ a : Fin 2, ∑ b : Fin 2, ∑ a' : Fin 2, ∑ b' : Fin 2,
        star (M a b) * A a a' * B b b' * M a' b' =
      Matrix.trace (Dᴴ * (Uᴴ * A * U) * D * (Vᴴ * Bᵀ * V)) := by
  intro M
  have htr : ∑ a : Fin 2, ∑ b : Fin 2, ∑ a' : Fin 2, ∑ b' : Fin 2,
      star (M a b) * A a a' * B b b' * M a' b' =
      Matrix.trace (Mᴴ * A * M * Bᵀ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  rw [htr]
  dsimp [M]
  have hMh : (U * D * Vᴴ)ᴴ = V * Dᴴ * Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
  rw [hMh]
  calc Matrix.trace (V * Dᴴ * Uᴴ * A * (U * D * Vᴴ) * Bᵀ)
      = Matrix.trace (V * (Dᴴ * (Uᴴ * A * U) * D * Vᴴ * Bᵀ)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Dᴴ * (Uᴴ * A * U) * D * Vᴴ * Bᵀ * V) := by
          rw [Matrix.trace_mul_comm]
    _ = Matrix.trace (Dᴴ * (Uᴴ * A * U) * D * (Vᴴ * Bᵀ * V)) := by simp only [Matrix.mul_assoc]

/-- Helper: explicit evaluation of `(Tr(D * A' * D * B')).re` for `D = diag(√(1-p), √p)` and
traceless Hermitian `2 × 2` involutions `A', B'`. -/
private lemma schmidt_bloch_corr (p : ℝ) (hp0 : 0 ≤ p) (hph : p ≤ 1 / 2)
    (A' B' : Matrix (Fin 2) (Fin 2) ℂ)
    (hA_H : A'.IsHermitian) (hA_sq : A' * A' = 1) (hA_tr : Matrix.trace A' = 0)
    (hB_H : B'.IsHermitian) (hB_sq : B' * B' = 1) (hB_tr : Matrix.trace B' = 0) :
    let D := Matrix.diagonal ![((Real.sqrt (1 - p) : ℝ) : ℂ), ((Real.sqrt p : ℝ) : ℂ)]
    let ax := (A' 0 1).re
    let ay := -(A' 0 1).im
    let az := (A' 0 0).re
    let bx := (B' 0 1).re
    let by_ := (B' 0 1).im
    let bz := (B' 0 0).re
    let t := 2 * Real.sqrt (p * (1 - p))
    (Matrix.trace (Dᴴ * A' * D * B')).re = ax * (t * bx) + ay * (-t * by_) + az * bz := by
  intro D ax ay az bx by_ bz t
  obtain ⟨_, hA00, hA11, hA01, hA10⟩ := traceless_involution_bloch A' hA_H hA_sq hA_tr
  obtain ⟨_, hB00, hB11, hB01, hB10⟩ := traceless_involution_bloch B' hB_H hB_sq hB_tr
  set σ₀ : ℝ := Real.sqrt (1 - p)
  set σ₁ : ℝ := Real.sqrt p
  have hσ₀_sq : σ₀ ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  have hσ₁_sq : σ₁ ^ 2 = p := Real.sq_sqrt hp0
  have hσ_mul : σ₀ * σ₁ = Real.sqrt (p * (1 - p)) := by
    dsimp [σ₀, σ₁]; rw [← Real.sqrt_mul (by linarith) p, mul_comm]
  have hD_conj : Dᴴ = D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.conjTranspose_apply]
  rw [hD_conj]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, D, Matrix.diagonal_apply,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hA00, hA11, hA01, hA10, hB00, hB11, hB01, hB10]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
  dsimp [t, by_, ax, ay, az, bx, bz]
  dsimp [σ₀, σ₁] at hσ₀_sq hσ₁_sq hσ_mul
  linear_combination (A' 0 0).re * (B' 0 0).re * (hσ₀_sq + hσ₁_sq) +
    2 * ((A' 0 1).re * (B' 0 1).re + (A' 0 1).im * (B' 0 1).im) * hσ_mul

/-- **Two-Qubit Finite-Matrix CHSH Ceiling (No Bloch or Schmidt Hypotheses):**
For any normalized two-qubit state `M : Matrix (Fin 2) (Fin 2) ℂ`, any four traceless `2 × 2`
Hermitian involutions `A₀, A₁, B₀, B₁`, and any unit product state `x ⊗ y` with overlap
`≥ 1 - q` (`0 ≤ q`), the CHSH expectation obeys `|S| ≤ chshCeil q`. -/
theorem two_qubit_matrix_chsh_bound (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∑ a : Fin 2, ∑ b : Fin 2, ‖M a b‖ ^ 2 = 1)
    (A₀ A₁ B₀ B₁ : Matrix (Fin 2) (Fin 2) ℂ)
    (hA₀_H : A₀.IsHermitian) (hA₀_sq : A₀ * A₀ = 1) (hA₀_tr : Matrix.trace A₀ = 0)
    (hA₁_H : A₁.IsHermitian) (hA₁_sq : A₁ * A₁ = 1) (hA₁_tr : Matrix.trace A₁ = 0)
    (hB₀_H : B₀.IsHermitian) (hB₀_sq : B₀ * B₀ = 1) (hB₀_tr : Matrix.trace B₀ = 0)
    (hB₁_H : B₁.IsHermitian) (hB₁_sq : B₁ * B₁ = 1) (hB₁_tr : Matrix.trace B₁ = 0)
    (q : ℝ) (_hq0 : 0 ≤ q)
    (x y : Fin 2 → ℂ)
    (hx : ∑ a : Fin 2, ‖x a‖ ^ 2 = 1) (hy : ∑ b : Fin 2, ‖y b‖ ^ 2 = 1)
    (hov : 1 - q ≤ ‖∑ a : Fin 2, ∑ b : Fin 2, star (x a * y b) * M a b‖ ^ 2) :
    |(∑ a : Fin 2, ∑ b : Fin 2, ∑ a' : Fin 2, ∑ b' : Fin 2,
        star (M a b) *
          (A₀ a a' * (B₀ b b' + B₁ b b') + A₁ a a' * (B₀ b b' - B₁ b b')) *
          M a' b').re| ≤ chshCeil q := by
  obtain ⟨p, U, V, hp0, hph, hUu, hUu', hVu, hVu', hfact⟩ := schmidt_two_qubit M hM
  -- Show p ≤ q from schmidt_max_product_overlap.
  have hp_le_q : p ≤ q := by
    have hmax := schmidt_max_product_overlap p hp0 hph U V hUu' hVu' x y hx hy
    rw [← hfact] at hmax
    linarith
  -- Helper: unitary conjugation preserves Hermiticity, involution, and zero trace.
  have hconj_props : ∀ (W X : Matrix (Fin 2) (Fin 2) ℂ),
      Wᴴ * W = 1 → W * Wᴴ = 1 → X.IsHermitian → X * X = 1 → Matrix.trace X = 0 →
      (Wᴴ * X * W).IsHermitian ∧ (Wᴴ * X * W) * (Wᴴ * X * W) = 1 ∧
      Matrix.trace (Wᴴ * X * W) = 0 := by
    intro W X hW1 hW2 hXH hXsq hXtr
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hXH, Matrix.mul_assoc]
    · calc (Wᴴ * X * W) * (Wᴴ * X * W)
          = Wᴴ * X * (W * Wᴴ) * X * W := by simp only [Matrix.mul_assoc]
        _ = Wᴴ * (X * X) * W := by rw [hW2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hXsq, Matrix.mul_one, hW1]
    · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW2, Matrix.one_mul, hXtr]
  have htrans_props : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ),
      X.IsHermitian → X * X = 1 → Matrix.trace X = 0 →
      Xᵀ.IsHermitian ∧ Xᵀ * Xᵀ = 1 ∧ Matrix.trace Xᵀ = 0 := by
    intro X hXH hXsq hXtr
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      have := congrFun (congrFun hXH j) i
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
    · rw [← Matrix.transpose_mul, hXsq, Matrix.transpose_one]
    · rw [Matrix.trace_transpose, hXtr]
  set A₀' := Uᴴ * A₀ * U
  set A₁' := Uᴴ * A₁ * U
  set B₀' := Vᴴ * B₀ᵀ * V
  set B₁' := Vᴴ * B₁ᵀ * V
  obtain ⟨hA₀'H, hA₀'sq, hA₀'tr⟩ := hconj_props U A₀ hUu hUu' hA₀_H hA₀_sq hA₀_tr
  obtain ⟨hA₁'H, hA₁'sq, hA₁'tr⟩ := hconj_props U A₁ hUu hUu' hA₁_H hA₁_sq hA₁_tr
  obtain ⟨hB₀TH, hB₀Tsq, hB₀Ttr⟩ := htrans_props B₀ hB₀_H hB₀_sq hB₀_tr
  obtain ⟨hB₁TH, hB₁Tsq, hB₁Ttr⟩ := htrans_props B₁ hB₁_H hB₁_sq hB₁_tr
  obtain ⟨hB₀'H, hB₀'sq, hB₀'tr⟩ := hconj_props V B₀ᵀ hVu hVu' hB₀TH hB₀Tsq hB₀Ttr
  obtain ⟨hB₁'H, hB₁'sq, hB₁'tr⟩ := hconj_props V B₁ᵀ hVu hVu' hB₁TH hB₁Tsq hB₁Ttr
  set D := Matrix.diagonal ![((Real.sqrt (1 - p) : ℝ) : ℂ), ((Real.sqrt p : ℝ) : ℂ)]
  -- Split CHSH expectation into 4 correlators via two_qubit_corr_eq_trace.
  have hsplit :
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ a' : Fin 2, ∑ b' : Fin 2,
        star (M a b) *
          (A₀ a a' * (B₀ b b' + B₁ b b') + A₁ a a' * (B₀ b b' - B₁ b b')) *
          M a' b').re =
      (Matrix.trace (Dᴴ * A₀' * D * B₀')).re + (Matrix.trace (Dᴴ * A₀' * D * B₁')).re +
      (Matrix.trace (Dᴴ * A₁' * D * B₀')).re - (Matrix.trace (Dᴴ * A₁' * D * B₁')).re := by
    have hlin :
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ a' : Fin 2, ∑ b' : Fin 2,
          star (M a b) *
            (A₀ a a' * (B₀ b b' + B₁ b b') + A₁ a a' * (B₀ b b' - B₁ b b')) *
            M a' b' =
        (∑ a : Fin 2, ∑ b : Fin 2, ∑ a' : Fin 2, ∑ b' : Fin 2, star (M a b) * A₀ a a' * B₀ b b' * M a' b') +
        (∑ a : Fin 2, ∑ b : Fin 2, ∑ a' : Fin 2, ∑ b' : Fin 2, star (M a b) * A₀ a a' * B₁ b b' * M a' b') +
        (∑ a : Fin 2, ∑ b : Fin 2, ∑ a' : Fin 2, ∑ b' : Fin 2, star (M a b) * A₁ a a' * B₀ b b' * M a' b') -
        (∑ a : Fin 2, ∑ b : Fin 2, ∑ a' : Fin 2, ∑ b' : Fin 2, star (M a b) * A₁ a a' * B₁ b b' * M a' b') := by
      simp only [Fin.sum_univ_two]; ring
    rw [hlin, hfact]
    rw [two_qubit_corr_eq_trace U V D A₀ B₀, two_qubit_corr_eq_trace U V D A₀ B₁,
        two_qubit_corr_eq_trace U V D A₁ B₀, two_qubit_corr_eq_trace U V D A₁ B₁]
    simp only [Complex.add_re, Complex.sub_re]
    rfl
  rw [hsplit]
  -- Apply schmidt_bloch_corr to each of the 4 terms and feed into two_qubit_chsh_bound!
  have hc00 := schmidt_bloch_corr p hp0 hph A₀' B₀' hA₀'H hA₀'sq hA₀'tr hB₀'H hB₀'sq hB₀'tr
  have hc01 := schmidt_bloch_corr p hp0 hph A₀' B₁' hA₀'H hA₀'sq hA₀'tr hB₁'H hB₁'sq hB₁'tr
  have hc10 := schmidt_bloch_corr p hp0 hph A₁' B₀' hA₁'H hA₁'sq hA₁'tr hB₀'H hB₀'sq hB₀'tr
  have hc11 := schmidt_bloch_corr p hp0 hph A₁' B₁' hA₁'H hA₁'sq hA₁'tr hB₁'H hB₁'sq hB₁'tr
  have ha₀_u := (traceless_involution_bloch A₀' hA₀'H hA₀'sq hA₀'tr).1
  have ha₁_u := (traceless_involution_bloch A₁' hA₁'H hA₁'sq hA₁'tr).1
  have hb₀_u := (traceless_involution_bloch B₀' hB₀'H hB₀'sq hB₀'tr).1
  have hb₁_u := (traceless_involution_bloch B₁' hB₁'H hB₁'sq hB₁'tr).1
  have hbound_p := two_qubit_chsh_bound p hp0 hph
    (A₀' 0 1).re (-(A₀' 0 1).im) (A₀' 0 0).re
    (A₁' 0 1).re (-(A₁' 0 1).im) (A₁' 0 0).re
    (B₀' 0 1).re (B₀' 0 1).im (B₀' 0 0).re
    (B₁' 0 1).re (B₁' 0 1).im (B₁' 0 0).re
    (le_of_eq ha₀_u) (le_of_eq ha₁_u)
    (by linarith [hb₀_u]) (by linarith [hb₁_u])
  have hS_eq :
      (Matrix.trace (Dᴴ * A₀' * D * B₀')).re + (Matrix.trace (Dᴴ * A₀' * D * B₁')).re +
      (Matrix.trace (Dᴴ * A₁' * D * B₀')).re - (Matrix.trace (Dᴴ * A₁' * D * B₁')).re =
      ((A₀' 0 1).re * (2 * Real.sqrt (p * (1 - p)) * ((B₀' 0 1).re + (B₁' 0 1).re)) +
       -(A₀' 0 1).im * (-(2 * Real.sqrt (p * (1 - p))) * ((B₀' 0 1).im + (B₁' 0 1).im)) +
       (A₀' 0 0).re * ((B₀' 0 0).re + (B₁' 0 0).re)) +
      ((A₁' 0 1).re * (2 * Real.sqrt (p * (1 - p)) * ((B₀' 0 1).re - (B₁' 0 1).re)) +
       -(A₁' 0 1).im * (-(2 * Real.sqrt (p * (1 - p))) * ((B₀' 0 1).im - (B₁' 0 1).im)) +
       (A₁' 0 0).re * ((B₀' 0 0).re - (B₁' 0 0).re)) := by
    rw [hc00, hc01, hc10, hc11]; ring
  rw [hS_eq]
  exact le_trans hbound_p (chshCeil_mono hp0 hp_le_q)

end BellCeilings.TwoQubit
