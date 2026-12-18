import BellCeilings.QuantumStrategyCHSH
import BellCeilings.MultipartiteMABK
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Mixed-State CHSH Ceiling

For a density matrix `ρ` on `ℂ^{dA} ⊗ ℂ^{dB}` (positive semidefinite, trace one) whose overlap with
a unit product vector `u ⊗ v` is `⟨u ⊗ v| ρ |u ⊗ v⟩ ≥ 1 - p`, every CHSH expression built from
Hermitian contractions (in particular from ±1 observables or binary POVMs) obeys
`|Tr(ρ · CHSH)| ≤ chshCeil p = 2 √(1 + 4 p (1 - p))` (extended by `2 √2` above `p = 1/2`).

Proof: diagonalise `ρ = ∑ₖ λₖ |eₖ⟩⟨eₖ|` (Mathlib's spectral theorem), reshape each eigenvector into
a `dA × dB` state matrix, apply the pure-state ceiling `arbitrary_dim_contraction_chsh_bound` to each
with its own infidelity `pₖ = 1 - |⟨u ⊗ v, eₖ⟩|²`, and combine with Jensen
(`chsh_mixed_state_lift`) using `∑ₖ λₖ pₖ = 1 - ⟨u ⊗ v| ρ |u ⊗ v⟩ ≤ p`.

This covers mixed states with a known overlap to a *pure* product state. Fidelity to a *mixed*
product state `σ_A ⊗ σ_B` needs Uhlmann's theorem and is not formalized here.
-/

namespace BellCeilings.Mixed

open scoped BigOperators Matrix ComplexOrder Kronecker
open BellCeilings.CHSH BellCeilings.Strategy

variable {dA dB : ℕ}

/-- Real expectation value `Re Tr(ρ M)` on the joint index type `Fin dA × Fin dB`. -/
noncomputable def expectρ (ρ M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : ℝ :=
  (Matrix.trace (ρ * M)).re

/-- Mixed-state CHSH value `⟨A₀ B₀⟩ + ⟨A₀ B₁⟩ + ⟨A₁ B₀⟩ - ⟨A₁ B₁⟩` with `⟨X⟩ = Re Tr(ρ X)`. -/
noncomputable def mixedChsh (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (A₀ A₁ : Matrix (Fin dA) (Fin dA) ℂ) (B₀ B₁ : Matrix (Fin dB) (Fin dB) ℂ) : ℝ :=
  expectρ ρ (A₀ ⊗ₖ B₀) + expectρ ρ (A₀ ⊗ₖ B₁) + expectρ ρ (A₁ ⊗ₖ B₀) - expectρ ρ (A₁ ⊗ₖ B₁)

/-- Reshape a joint vector into a `dA × dB` state matrix. -/
def toMat (w : Fin dA × Fin dB → ℂ) : Matrix (Fin dA) (Fin dB) ℂ := Matrix.of fun i j => w (i, j)

/-- The product vector `u ⊗ v` on the joint index type. -/
def prodVec (u : Fin dA → ℂ) (v : Fin dB → ℂ) : Fin dA × Fin dB → ℂ := fun x => u x.1 * v x.2

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Tr(ρ M) = ∑ₖ λₖ ⟨eₖ, M eₖ⟩` (spectral theorem plus cyclicity of the trace). -/
lemma trace_decomp {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    (M : Matrix ι ι ℂ) :
    Matrix.trace (ρ * M) = ∑ k, (hρ.eigenvalues k : ℂ) *
      (star ⇑(hρ.eigenvectorBasis k) ⬝ᵥ (M *ᵥ ⇑(hρ.eigenvectorBasis k))) := by
  set U : Matrix ι ι ℂ := hρ.eigenvectorUnitary.1
  have hρU : ρ = U * Matrix.diagonal (RCLike.ofReal ∘ hρ.eigenvalues) * star U := by
    conv_lhs => rw [hρ.spectral_theorem]
    rfl
  have h1 : Matrix.trace (ρ * M) =
      Matrix.trace (Matrix.diagonal (RCLike.ofReal ∘ hρ.eigenvalues) * (star U * (M * U))) := by
    conv_lhs => rw [hρU, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1

omit [DecidableEq ι] in
/-- `⟨x| ρ |x⟩ = Tr(ρ |x⟩⟨x|)`. -/
lemma quad_eq_trace (ρ : Matrix ι ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ (ρ *ᵥ x) = Matrix.trace (ρ * Matrix.vecMulVec x (star x)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

omit [DecidableEq ι] in
/-- `⟨e| (|x⟩⟨x|) |e⟩ = ⟨e, x⟩ ⟨x, e⟩`. -/
lemma rank_one_expect (e x : ι → ℂ) :
    star e ⬝ᵥ (Matrix.vecMulVec x (star x) *ᵥ e) = (star e ⬝ᵥ x) * (star x ⬝ᵥ e) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [DecidableEq ι] in
lemma star_dot_swap (e x : ι → ℂ) : star x ⬝ᵥ e = star (star e ⬝ᵥ x) := by
  simp [dotProduct, mul_comm]

/-- `⟨x| ρ |x⟩ = ∑ₖ λₖ |⟨eₖ, x⟩|²`. -/
lemma quad_decomp {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    (x : ι → ℂ) :
    (star x ⬝ᵥ (ρ *ᵥ x)).re = ∑ k, hρ.eigenvalues k *
      ‖star ⇑(hρ.eigenvectorBasis k) ⬝ᵥ x‖ ^ 2 := by
  rw [quad_eq_trace, trace_decomp hρ, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rank_one_expect, star_dot_swap _ x]
  set z := star ⇑(hρ.eigenvectorBasis k) ⬝ᵥ x
  have hz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hz, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- An orthonormal-basis vector has coordinate norms summing to one. -/
lemma onb_sum_norm_sq' {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (k : ι) :
    ∑ x, ‖(hρ.eigenvectorBasis k) x‖ ^ 2 = 1 := by
  have h := hρ.eigenvectorBasis.orthonormal.1 k
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa using h

omit [DecidableEq ι] in
/-- Cauchy–Schwarz: `|⟨w, ψ⟩|² ≤ 1` for unit vectors `w`, `ψ`. -/
lemma overlap_le_one_unit (w ψ : ι → ℂ) (hw : ∑ x, ‖w x‖ ^ 2 = 1) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ‖star w ⬝ᵥ ψ‖ ^ 2 ≤ 1 := by
  let W : EuclideanSpace ℂ ι := WithLp.toLp 2 w
  let Ψ : EuclideanSpace ℂ ι := WithLp.toLp 2 ψ
  have hin : inner ℂ W Ψ = star w ⬝ᵥ ψ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hW : ‖W‖ = 1 := by rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]; simpa [W] using hw
  have hΨ : ‖Ψ‖ = 1 := by rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]; simpa [Ψ] using hψ
  have hcs := norm_inner_le_norm (𝕜 := ℂ) W Ψ
  rw [hin, hW, hΨ, one_mul] at hcs
  have h0 : 0 ≤ ‖star w ⬝ᵥ ψ‖ := norm_nonneg _
  nlinarith

/-- Cauchy–Schwarz: `|⟨w, e⟩|² ≤ 1` for a unit vector `w` and an eigenvector `e` of `ρ`. -/
lemma overlap_le_one' {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (w : ι → ℂ)
    (hw : ∑ x, ‖w x‖ ^ 2 = 1) (k : ι) :
    ‖star w ⬝ᵥ ⇑(hρ.eigenvectorBasis k)‖ ^ 2 ≤ 1 := by
  set e := hρ.eigenvectorBasis k
  let W : EuclideanSpace ℂ ι := WithLp.toLp 2 w
  have hin : inner ℂ W e = star w ⬝ᵥ ⇑e := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hW : ‖W‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]; simpa [W] using hw
  have he : ‖e‖ = 1 := hρ.eigenvectorBasis.orthonormal.1 k
  have hcs := norm_inner_le_norm (𝕜 := ℂ) W e
  rw [hin, hW, he, one_mul] at hcs
  have h0 : 0 ≤ ‖star w ⬝ᵥ ⇑e‖ := norm_nonneg _
  nlinarith

/-- Eigenvalues of a density matrix sum to one. -/
lemma eigenvalues_sum_eq_one {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    ∑ k, hρ.eigenvalues k = 1 := by
  have hdot : ∀ k, star ⇑(hρ.eigenvectorBasis k) ⬝ᵥ ⇑(hρ.eigenvectorBasis k) = 1 := fun k => by
    have h1 : inner ℂ (hρ.eigenvectorBasis k) (hρ.eigenvectorBasis k) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hρ.eigenvectorBasis.orthonormal.1 k]; norm_num
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    exact h1
  have h1 := trace_decomp hρ 1
  simp only [Matrix.one_mulVec, hdot, mul_one] at h1
  rw [htr] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.re_sum] at h2
  simpa using h2.symm

/-- **Generic mixed-state lift.** If every unit vector `ψ` obeys
`|Re ⟨ψ|M|ψ⟩| ≤ c · chshCeil (1 - |⟨w, ψ⟩|²)`, then every density matrix `ρ` with
`⟨w|ρ|w⟩ ≥ 1 - p` obeys `|Re Tr(ρ M)| ≤ c · chshCeil p`. -/
theorem mixed_lift (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (M : Matrix ι ι ℂ) (w : ι → ℂ) (hw : ∑ x, ‖w x‖ ^ 2 = 1) (c : ℝ) (hc : 0 ≤ c)
    (hpure : ∀ ψ : ι → ℂ, ∑ x, ‖ψ x‖ ^ 2 = 1 →
      |(star ψ ⬝ᵥ (M *ᵥ ψ)).re| ≤ c * chshCeil (1 - ‖star w ⬝ᵥ ψ‖ ^ 2))
    (p : ℝ) (hfid : 1 - p ≤ (star w ⬝ᵥ (ρ *ᵥ w)).re) :
    |(Matrix.trace (ρ * M)).re| ≤ c * chshCeil p := by
  set hH := hρ.isHermitian
  let pk : ι → ℝ := fun k => 1 - ‖star w ⬝ᵥ ⇑(hH.eigenvectorBasis k)‖ ^ 2
  let Sk : ι → ℝ := fun k => (star ⇑(hH.eigenvectorBasis k) ⬝ᵥ (M *ᵥ ⇑(hH.eigenvectorBasis k))).re
  have hlam_nn : ∀ k ∈ Finset.univ, 0 ≤ hH.eigenvalues k := fun k _ => hρ.eigenvalues_nonneg k
  have hlam_sum : ∑ k ∈ Finset.univ, hH.eigenvalues k = 1 := eigenvalues_sum_eq_one hH htr
  have hpk_nn : ∀ k ∈ Finset.univ, 0 ≤ pk k := fun k _ => by
    have := overlap_le_one' hH w hw k; simp only [pk]; linarith
  have hpk_sum : ∑ k ∈ Finset.univ, hH.eigenvalues k * pk k ≤ p := by
    have hq := quad_decomp hH w
    have hconj : ∀ k, ‖star ⇑(hH.eigenvectorBasis k) ⬝ᵥ w‖ = ‖star w ⬝ᵥ ⇑(hH.eigenvectorBasis k)‖ := by
      intro k; rw [star_dot_swap w ⇑(hH.eigenvectorBasis k)]; exact norm_star _
    simp only [hconj] at hq
    have : ∑ k ∈ Finset.univ, hH.eigenvalues k * pk k =
        ∑ k, hH.eigenvalues k - ∑ k, hH.eigenvalues k * ‖star w ⬝ᵥ ⇑(hH.eigenvectorBasis k)‖ ^ 2 := by
      simp only [pk, mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [this, hlam_sum]; linarith
  have hsplit : (Matrix.trace (ρ * M)).re = ∑ k, hH.eigenvalues k * Sk k := by
    rw [trace_decomp hH, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => Complex.re_ofReal_mul _ _
  have hpure_k : ∀ k ∈ Finset.univ, |Sk k| ≤ c * chshCeil (pk k) := fun k _ =>
    hpure _ (onb_sum_norm_sq' hH k)
  rw [hsplit]
  calc |∑ k, hH.eigenvalues k * Sk k|
      ≤ ∑ k, hH.eigenvalues k * |Sk k| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
        rw [abs_mul, abs_of_nonneg (hρ.eigenvalues_nonneg k)]
    _ ≤ ∑ k, hH.eigenvalues k * (c * chshCeil (pk k)) :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hpure_k k hk) (hlam_nn k hk)
    _ = c * ∑ k, hH.eigenvalues k * chshCeil (pk k) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ c * chshCeil (∑ k, hH.eigenvalues k * pk k) :=
        mul_le_mul_of_nonneg_left (chshCeil_jensen _ _ _ hlam_nn hpk_nn hlam_sum) hc
    _ ≤ c * chshCeil p :=
        mul_le_mul_of_nonneg_left
          (chshCeil_mono (Finset.sum_nonneg fun k hk => mul_nonneg (hlam_nn k hk) (hpk_nn k hk)) hpk_sum) hc

end Generic

/-- `(A ⊗ B) vec(ψ) = vec(A ψ Bᵀ)`. -/
lemma kron_mulVec_toMat (w : Fin dA × Fin dB → ℂ) (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) (a : Fin dA) (b : Fin dB) :
    ((A ⊗ₖ B) *ᵥ w) (a, b) = (A * toMat w * Bᵀ) a b := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.transpose_apply, toMat, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => ?_
  ring

/-- The pure-state CHSH expectation of a reshaped vector is `Re ⟨w| A ⊗ B |w⟩`. -/
lemma bipExpect_toMat (w : Fin dA × Fin dB → ℂ) (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) :
    bipExpect (toMat w) A B = (star w ⬝ᵥ ((A ⊗ₖ B) *ᵥ w)).re := by
  unfold bipExpect
  congr 1
  have hdot : star w ⬝ᵥ ((A ⊗ₖ B) *ᵥ w) = ∑ a, ∑ b, star (w (a, b)) * (A * toMat w * Bᵀ) a b := by
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, kron_mulVec_toMat]
  rw [hdot, show (toMat w)ᴴ * A * toMat w * Bᵀ = (toMat w)ᴴ * (A * toMat w * Bᵀ) by
    simp only [Matrix.mul_assoc]]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, toMat,
    Matrix.of_apply]
  rw [Finset.sum_comm]

lemma frobSq_toMat (w : Fin dA × Fin dB → ℂ) : frobSq (toMat w) = ∑ x, ‖w x‖ ^ 2 := by
  simp [frobSq, toMat, Fintype.sum_prod_type]

lemma overlap_toMat (u : Fin dA → ℂ) (v : Fin dB → ℂ) (w : Fin dA × Fin dB → ℂ) :
    ∑ i : Fin dA, ∑ j : Fin dB, star (u i * v j) * toMat w i j = star (prodVec u v) ⬝ᵥ w := by
  simp [toMat, prodVec, dotProduct, Fintype.sum_prod_type]

/-- Squared norm of an orthonormal-basis vector, as a sum over coordinates. -/
lemma onb_sum_norm_sq {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.IsHermitian)
    (k : Fin dA × Fin dB) : ∑ x, ‖(hρ.eigenvectorBasis k) x‖ ^ 2 = 1 := by
  have h := hρ.eigenvectorBasis.orthonormal.1 k
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa using h

/-- Cauchy–Schwarz: `|⟨u ⊗ v, e⟩|² ≤ 1` for unit `u`, `v` and a unit eigenvector `e`. -/
lemma overlap_le_one {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.IsHermitian)
    (u : Fin dA → ℂ) (v : Fin dB → ℂ)
    (hu : ∑ i : Fin dA, ‖u i‖ ^ 2 = 1) (hv : ∑ j : Fin dB, ‖v j‖ ^ 2 = 1) (k : Fin dA × Fin dB) :
    ‖star (prodVec u v) ⬝ᵥ ⇑(hρ.eigenvectorBasis k)‖ ^ 2 ≤ 1 := by
  set e := hρ.eigenvectorBasis k
  let U : EuclideanSpace ℂ (Fin dA × Fin dB) := WithLp.toLp 2 (prodVec u v)
  have hin : inner ℂ U e = star (prodVec u v) ⬝ᵥ ⇑e := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hU : ‖U‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    have : ∑ x : Fin dA × Fin dB, ‖prodVec u v x‖ ^ 2 = (∑ i, ‖u i‖ ^ 2) * (∑ j, ‖v j‖ ^ 2) := by
      rw [Finset.sum_mul_sum]
      simp [prodVec, Fintype.sum_prod_type, mul_pow]
    simpa [U] using this.trans (by rw [hu, hv, one_mul])
  have he : ‖e‖ = 1 := hρ.eigenvectorBasis.orthonormal.1 k
  have hcs := norm_inner_le_norm (𝕜 := ℂ) U e
  rw [hin, hU, he, one_mul] at hcs
  have h0 : 0 ≤ ‖star (prodVec u v) ⬝ᵥ ⇑e‖ := norm_nonneg _
  nlinarith

/-- **Mixed-State CHSH Ceiling.** For a density matrix `ρ` with `⟨u ⊗ v| ρ |u ⊗ v⟩ ≥ 1 - p` and
Hermitian contractions `A₀, A₁, B₀, B₁`, `|Tr(ρ · CHSH)| ≤ chshCeil p`. -/
theorem mixed_contraction_chsh_bound
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (A₀ A₁ : Matrix (Fin dA) (Fin dA) ℂ) (B₀ B₁ : Matrix (Fin dB) (Fin dB) ℂ)
    (hA₀H : A₀.IsHermitian) (hA₀e : ∀ i, -1 ≤ hA₀H.eigenvalues i ∧ hA₀H.eigenvalues i ≤ 1)
    (hA₁H : A₁.IsHermitian) (hA₁e : ∀ i, -1 ≤ hA₁H.eigenvalues i ∧ hA₁H.eigenvalues i ≤ 1)
    (hB₀H : B₀.IsHermitian) (hB₀e : ∀ j, -1 ≤ hB₀H.eigenvalues j ∧ hB₀H.eigenvalues j ≤ 1)
    (hB₁H : B₁.IsHermitian) (hB₁e : ∀ j, -1 ≤ hB₁H.eigenvalues j ∧ hB₁H.eigenvalues j ≤ 1)
    (p : ℝ) (u : Fin dA → ℂ) (v : Fin dB → ℂ)
    (hu : ∑ i : Fin dA, ‖u i‖ ^ 2 = 1) (hv : ∑ j : Fin dB, ‖v j‖ ^ 2 = 1)
    (hfid : 1 - p ≤ (star (prodVec u v) ⬝ᵥ (ρ *ᵥ prodVec u v)).re) :
    |mixedChsh ρ A₀ A₁ B₀ B₁| ≤ chshCeil p := by
  set hH := hρ.isHermitian
  let ov : Fin dA × Fin dB → ℝ := fun k => ‖star (prodVec u v) ⬝ᵥ ⇑(hH.eigenvectorBasis k)‖ ^ 2
  let pk : Fin dA × Fin dB → ℝ := fun k => 1 - ov k
  let Sk : Fin dA × Fin dB → ℝ := fun k => chshExpect (toMat ⇑(hH.eigenvectorBasis k)) A₀ A₁ B₀ B₁
  have hlam_nn : ∀ k ∈ Finset.univ, 0 ≤ hH.eigenvalues k := fun k _ => hρ.eigenvalues_nonneg k
  have hlam_sum : ∑ k ∈ Finset.univ, hH.eigenvalues k = 1 := by
    have hdot : ∀ k, star ⇑(hH.eigenvectorBasis k) ⬝ᵥ ⇑(hH.eigenvectorBasis k) = 1 := fun k => by
      have h1 : inner ℂ (hH.eigenvectorBasis k) (hH.eigenvectorBasis k) = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 k]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      exact h1
    have h1 := trace_decomp hH 1
    simp only [Matrix.one_mulVec, hdot, mul_one] at h1
    rw [htr] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.re_sum] at h2
    simpa using h2.symm
  have hpk_nn : ∀ k ∈ Finset.univ, 0 ≤ pk k := fun k _ => by
    have := overlap_le_one hH u v hu hv k; simp only [pk, ov]; linarith
  have hpk_sum : ∑ k ∈ Finset.univ, hH.eigenvalues k * pk k ≤ p := by
    have hq := quad_decomp hH (prodVec u v)
    have hconj : ∀ k, ‖star ⇑(hH.eigenvectorBasis k) ⬝ᵥ prodVec u v‖ = ‖star (prodVec u v) ⬝ᵥ ⇑(hH.eigenvectorBasis k)‖ := by
      intro k
      rw [star_dot_swap (prodVec u v) ⇑(hH.eigenvectorBasis k)]
      exact norm_star _
    simp only [hconj] at hq
    have : ∑ k ∈ Finset.univ, hH.eigenvalues k * pk k = ∑ k, hH.eigenvalues k - ∑ k, hH.eigenvalues k * ov k := by
      simp only [pk, mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [this, hlam_sum]
    have hq' : ∑ k, hH.eigenvalues k * ov k = (star (prodVec u v) ⬝ᵥ (ρ *ᵥ prodVec u v)).re := hq.symm
    linarith
  have hpure : ∀ k ∈ Finset.univ, |Sk k| ≤ chshCeil (pk k) := fun k hk => by
    refine arbitrary_dim_contraction_chsh_bound (toMat ⇑(hH.eigenvectorBasis k)) ?_ A₀ A₁ B₀ B₁
      hA₀H hA₀e hA₁H hA₁e hB₀H hB₀e hB₁H hB₁e (pk k) (hpk_nn k hk) u v hu hv ?_
    · rw [frobSq_toMat]; exact onb_sum_norm_sq hH k
    · rw [overlap_toMat]; simp only [pk, ov]; linarith
  have hsplit : mixedChsh ρ A₀ A₁ B₀ B₁ = ∑ k ∈ Finset.univ, hH.eigenvalues k * Sk k := by
    have hterm : ∀ (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ),
        expectρ ρ (A ⊗ₖ B) = ∑ k, hH.eigenvalues k * bipExpect (toMat ⇑(hH.eigenvectorBasis k)) A B := by
      intro A B
      unfold expectρ
      rw [trace_decomp hH, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [bipExpect_toMat, Complex.re_ofReal_mul]
    unfold mixedChsh
    rw [hterm, hterm, hterm, hterm]
    simp only [Sk, chshExpect, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit]
  exact chsh_mixed_state_lift Finset.univ hH.eigenvalues pk Sk p hlam_nn hpk_nn hlam_sum hpk_sum hpure

/-- `Tr(|w⟩⟨w| M) = ⟨w| M |w⟩`. -/
lemma trace_rank_one_mul (w : Fin dA × Fin dB → ℂ) (M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    Matrix.trace (Matrix.vecMulVec w (star w) * M) = star w ⬝ᵥ (M *ᵥ w) := by
  rw [Matrix.trace_mul_comm, quad_eq_trace]

/-- **Ensemble (convex-roof) form.** For any decomposition `ρ = ∑ₖ rₖ |wₖ⟩⟨wₖ|` into unit vectors,
each with its own unit product state `uₖ ⊗ vₖ` at infidelity `pₖ`,
`|Tr(ρ · CHSH)| ≤ chshCeil (∑ₖ rₖ pₖ)`. With `pₖ = E_G(wₖ)` (best product state per component),
minimising over decompositions gives the bound in terms of the convex-roof geometric measure. -/
theorem ensemble_contraction_chsh_bound {κ : Type*} (s : Finset κ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (r : κ → ℝ) (w : κ → Fin dA × Fin dB → ℂ)
    (hr : ∀ k ∈ s, 0 ≤ r k) (hrsum : ∑ k ∈ s, r k = 1)
    (hρ : ρ = ∑ k ∈ s, (r k : ℂ) • Matrix.vecMulVec (w k) (star (w k)))
    (hw : ∀ k ∈ s, ∑ x, ‖w k x‖ ^ 2 = 1)
    (A₀ A₁ : Matrix (Fin dA) (Fin dA) ℂ) (B₀ B₁ : Matrix (Fin dB) (Fin dB) ℂ)
    (hA₀H : A₀.IsHermitian) (hA₀e : ∀ i, -1 ≤ hA₀H.eigenvalues i ∧ hA₀H.eigenvalues i ≤ 1)
    (hA₁H : A₁.IsHermitian) (hA₁e : ∀ i, -1 ≤ hA₁H.eigenvalues i ∧ hA₁H.eigenvalues i ≤ 1)
    (hB₀H : B₀.IsHermitian) (hB₀e : ∀ j, -1 ≤ hB₀H.eigenvalues j ∧ hB₀H.eigenvalues j ≤ 1)
    (hB₁H : B₁.IsHermitian) (hB₁e : ∀ j, -1 ≤ hB₁H.eigenvalues j ∧ hB₁H.eigenvalues j ≤ 1)
    (u : κ → Fin dA → ℂ) (v : κ → Fin dB → ℂ)
    (hu : ∀ k ∈ s, ∑ i : Fin dA, ‖u k i‖ ^ 2 = 1) (hv : ∀ k ∈ s, ∑ j : Fin dB, ‖v k j‖ ^ 2 = 1)
    (p : κ → ℝ) (hp : ∀ k ∈ s, 0 ≤ p k)
    (hov : ∀ k ∈ s, 1 - p k ≤ ‖star (prodVec (u k) (v k)) ⬝ᵥ w k‖ ^ 2) :
    |mixedChsh ρ A₀ A₁ B₀ B₁| ≤ chshCeil (∑ k ∈ s, r k * p k) := by
  let Sk : κ → ℝ := fun k => chshExpect (toMat (w k)) A₀ A₁ B₀ B₁
  have hterm : ∀ (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ),
      expectρ ρ (A ⊗ₖ B) = ∑ k ∈ s, r k * bipExpect (toMat (w k)) A B := by
    intro A B
    unfold expectρ
    rw [hρ, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_rank_one_mul, Complex.re_ofReal_mul,
      bipExpect_toMat]
  have hsplit : mixedChsh ρ A₀ A₁ B₀ B₁ = ∑ k ∈ s, r k * Sk k := by
    unfold mixedChsh
    rw [hterm, hterm, hterm, hterm]
    simp only [Sk, chshExpect, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hpure : ∀ k ∈ s, |Sk k| ≤ chshCeil (p k) := fun k hk => by
    refine arbitrary_dim_contraction_chsh_bound (toMat (w k)) ?_ A₀ A₁ B₀ B₁
      hA₀H hA₀e hA₁H hA₁e hB₀H hB₀e hB₁H hB₁e (p k) (hp k hk) (u k) (v k) (hu k hk) (hv k hk) ?_
    · rw [frobSq_toMat]; exact hw k hk
    · rw [overlap_toMat]; exact hov k hk
  rw [hsplit]
  exact chsh_mixed_state_lift s r p Sk _ hr hp hrsum le_rfl hpure

section Multipartite

open BellCeilings.Multipartite

/-- The product vector `u ⊗ v` across the split `gS | gT`, on the joint index of `gS.append gT`. -/
def splitProdVec (gS gT : PartyGroup) (u : Fin gS.dim → ℂ) (v : Fin gT.dim → ℂ) :
    Fin (gS.append gT).dim → ℂ := fun q =>
  u (finProdFinEquiv.symm (PartyGroup.appendEquiv gS gT q)).1 *
    v (finProdFinEquiv.symm (PartyGroup.appendEquiv gS gT q)).2

/-- Reindexing a joint sum over the split `(i, j) ↦ appendEquiv.symm (finProdFinEquiv (i, j))`. -/
lemma sum_split {R : Type*} [AddCommMonoid R] (gS gT : PartyGroup) (f : Fin (gS.append gT).dim → R) :
    ∑ q, f q = ∑ i : Fin gS.dim, ∑ j : Fin gT.dim,
      f ((PartyGroup.appendEquiv gS gT).symm (finProdFinEquiv (i, j))) := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (finProdFinEquiv.trans (PartyGroup.appendEquiv gS gT).symm)]
  rfl

lemma splitProdVec_overlap (gS gT : PartyGroup) (u : Fin gS.dim → ℂ) (v : Fin gT.dim → ℂ)
    (ψ : Fin (gS.append gT).dim → ℂ) :
    ∑ i : Fin gS.dim, ∑ j : Fin gT.dim,
      star (u i * v j) * ψ ((PartyGroup.appendEquiv gS gT).symm (finProdFinEquiv (i, j))) =
      star (splitProdVec gS gT u v) ⬝ᵥ ψ := by
  rw [dotProduct, sum_split gS gT]
  simp [splitProdVec]

lemma splitProdVec_norm (gS gT : PartyGroup) (u : Fin gS.dim → ℂ) (v : Fin gT.dim → ℂ)
    (hu : ∑ i : Fin gS.dim, ‖u i‖ ^ 2 = 1) (hv : ∑ j : Fin gT.dim, ‖v j‖ ^ 2 = 1) :
    ∑ q, ‖splitProdVec gS gT u v q‖ ^ 2 = 1 := by
  have h' : ∑ q, ‖splitProdVec gS gT u v q‖ ^ 2 = ∑ i : Fin gS.dim, ∑ j : Fin gT.dim, ‖u i‖ ^ 2 * ‖v j‖ ^ 2 := by
    rw [sum_split gS gT (fun q => ‖splitProdVec gS gT u v q‖ ^ 2)]
    simp [splitProdVec, mul_pow]
  rw [h', ← Finset.sum_mul_sum, hu, hv, one_mul]

/-- `√(2^n) · √2 = 2 · √(2^(n-1))` for `n ≥ 1`. -/
lemma sqrt_pow_two_identity (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt ((2 : ℝ) ^ n) / 2 * (2 * Real.sqrt 2) = 2 * Real.sqrt ((2 : ℝ) ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show Real.sqrt ((2 : ℝ) ^ (m + 1)) / 2 * (2 * Real.sqrt 2) = Real.sqrt ((2 : ℝ) ^ (m + 1)) * Real.sqrt 2 by ring,
    ← Real.sqrt_mul (by positivity), show (2 : ℝ) ^ (m + 1) * 2 = 2 ^ 2 * 2 ^ m by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- **Mixed-State MABK GME Ceiling.** For a density matrix `ρ` on `gS.append gT` with
`⟨u ⊗ v| ρ |u ⊗ v⟩ ≥ 1 - p` across the split: `|Tr(ρ M_n)| ≤ (√(2^n)/2) · chshCeil p`, i.e.
`√(2^n) √(1 + 4p(1-p))` for `p ≤ 1/2`. -/
theorem mixed_kronecker_mabk_gme_ceiling (gS gT : PartyGroup)
    (ρ : Matrix (Fin (gS.append gT).dim) (Fin (gS.append gT).dim) ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (u : Fin gS.dim → ℂ) (v : Fin gT.dim → ℂ)
    (hu : ∑ i : Fin gS.dim, ‖u i‖ ^ 2 = 1) (hv : ∑ j : Fin gT.dim, ‖v j‖ ^ 2 = 1) (p : ℝ)
    (hfid : 1 - p ≤ (star (splitProdVec gS gT u v) ⬝ᵥ (ρ *ᵥ splitProdVec gS gT u v)).re) :
    |(Matrix.trace (ρ * mabkOp (gS.append gT))).re| ≤
      Real.sqrt ((2 : ℝ) ^ (gS.append gT).len) / 2 * chshCeil p := by
  refine mixed_lift ρ hρ htr _ _ (splitProdVec_norm gS gT u v hu hv) _ (by positivity) ?_ p hfid
  intro ψ hψ
  have hψ' : vecNormSq ψ = 1 := hψ
  set q := 1 - ‖star (splitProdVec gS gT u v) ⬝ᵥ ψ‖ ^ 2 with hq_def
  have hq0 : 0 ≤ q := by
    have := overlap_le_one_unit _ ψ (splitProdVec_norm gS gT u v hu hv) hψ; linarith
  show |expect ψ (mabkOp (gS.append gT))| ≤ _
  by_cases hq : q ≤ 1 / 2
  · have h := kronecker_mabk_gme_ceiling gS gT ψ hψ' q hq0 hq u v hu hv
      (by rw [splitProdVec_overlap]; linarith)
    rw [show chshCeil q = 2 * Real.sqrt (1 + 4 * q * (1 - q)) by simp only [chshCeil, hq, ↓reduceIte]]
    linarith
  · rw [show chshCeil q = 2 * Real.sqrt 2 by simp only [chshCeil, hq, ↓reduceIte],
      sqrt_pow_two_identity _ (PartyGroup.len_pos _)]
    have hK := (mabk_norm_bound (gS.append gT)).1 ψ hψ'
    unfold mabkOp
    rw [expect_real_smul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith

/-- **Mixed-State Svetlichny GME Ceiling** (`|gS| ≥ 2`): `|Tr(ρ S_n)| ≤ (√(2^(n+1))/2) · chshCeil p`. -/
theorem mixed_kronecker_svetlichny_gme_ceiling (gS gT : PartyGroup) (hgS : 2 ≤ gS.len)
    (ρ : Matrix (Fin (gS.append gT).dim) (Fin (gS.append gT).dim) ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (u : Fin gS.dim → ℂ) (v : Fin gT.dim → ℂ)
    (hu : ∑ i : Fin gS.dim, ‖u i‖ ^ 2 = 1) (hv : ∑ j : Fin gT.dim, ‖v j‖ ^ 2 = 1) (p : ℝ)
    (hfid : 1 - p ≤ (star (splitProdVec gS gT u v) ⬝ᵥ (ρ *ᵥ splitProdVec gS gT u v)).re) :
    |(Matrix.trace (ρ * svetlichnyOp (gS.append gT))).re| ≤
      Real.sqrt ((2 : ℝ) ^ ((gS.append gT).len + 1)) / 2 * chshCeil p := by
  refine mixed_lift ρ hρ htr _ _ (splitProdVec_norm gS gT u v hu hv) _ (by positivity) ?_ p hfid
  intro ψ hψ
  have hψ' : vecNormSq ψ = 1 := hψ
  set q := 1 - ‖star (splitProdVec gS gT u v) ⬝ᵥ ψ‖ ^ 2 with hq_def
  have hq0 : 0 ≤ q := by
    have := overlap_le_one_unit _ ψ (splitProdVec_norm gS gT u v hu hv) hψ; linarith
  show |expect ψ (svetlichnyOp (gS.append gT))| ≤ _
  by_cases hq : q ≤ 1 / 2
  · have h := kronecker_svetlichny_gme_ceiling gS gT hgS ψ hψ' q hq0 hq u v hu hv
      (by rw [splitProdVec_overlap]; linarith)
    rw [show chshCeil q = 2 * Real.sqrt (1 + 4 * q * (1 - q)) by simp only [chshCeil, hq, ↓reduceIte]]
    linarith
  · rw [show chshCeil q = 2 * Real.sqrt 2 by simp only [chshCeil, hq, ↓reduceIte]]
    have hlen : 2 ≤ (gS.append gT).len := by
      rw [PartyGroup.len_append]; have := gT.len_pos; omega
    obtain ⟨hUpH, -, hUpe, -⟩ := svetlichny_rescaled_contractions (gS.append gT) hlen
    set cm := Real.sqrt ((2 : ℝ) ^ (gS.append gT).len)
    have hcm : 0 < cm := Real.sqrt_pos.mpr (by positivity)
    have hUp := abs_expect_le_of_eigenvalues hUpH (by norm_num) hUpe ψ
    rw [hψ', mul_one, expect_real_smul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hcm.le)] at hUp
    have hKK : |expect ψ (mabkK (gS.append gT) + mabkK' (gS.append gT))| ≤ cm := by
      have := mul_le_mul_of_nonneg_left hUp hcm.le
      rwa [← mul_assoc, mul_inv_cancel₀ hcm.ne', one_mul, mul_one] at this
    have hid : Real.sqrt ((2 : ℝ) ^ ((gS.append gT).len + 1)) / 2 * (2 * Real.sqrt 2) = 2 * cm := by
      rw [show Real.sqrt ((2 : ℝ) ^ ((gS.append gT).len + 1)) / 2 * (2 * Real.sqrt 2) =
          Real.sqrt ((2 : ℝ) ^ ((gS.append gT).len + 1)) * Real.sqrt 2 by ring,
        ← Real.sqrt_mul (by positivity), show (2 : ℝ) ^ ((gS.append gT).len + 1) * 2 =
          2 ^ 2 * 2 ^ (gS.append gT).len by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [hid]
    unfold svetlichnyOp
    rw [expect_real_smul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith

end Multipartite

end BellCeilings.Mixed
