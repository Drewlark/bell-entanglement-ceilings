/-
Copyright (c) 2026. Released under the MIT license.

# The local entropy price of a mixed-state CHSH violation

For a mixed state `ρ` on `ℂ^dA ⊗ ℂ^dB` (any finite dimensions) and Hermitian contractions, a CHSH value above
`chshCeil q` (`0 ≤ q ≤ 1/2`) caps every eigenvalue of the reduced state `ρ_A = Tr_B ρ` at `1 - q`, so

  `h(q) ≤ S(ρ_A)`                                              (`mixed_marginal_entropy_price`).

This is Theorem 3.1 of `notes/NOTE_mixed_quantum_price.md` (Neon). By symmetry the same holds for `ρ_B`.

Proof: let `u` be an eigenvector of `ρ_A` with eigenvalue `μ`, and diagonalize `ρ = ∑ₖ λₖ |eₖ⟩⟨eₖ|`. With
`gₖ = ‖(⟨u| ⊗ 1) eₖ‖²`, `μ = ∑ₖ λₖ gₖ`, and `eₖ` has overlap `gₖ` with a unit product vector `u ⊗ vₖ`. The pure-state
ceiling bounds each component's CHSH value by `chshCeil (1 - gₖ)`, and Jensen gives `|CHSH| ≤ chshCeil (1 - μ)`.
With `μ = λ_max(ρ_A)` this is `|CHSH| ≤ chshCeil (1 - λ_max(ρ_A))` (`mixed_eigen_ceiling`). Since `chshCeil` is constant
at `2√2` on `[1/2, 1]`, the ceiling constrains only states whose marginal has an eigenvalue above `1/2`: it is a purity
bound, and says nothing when `ρ_A` is maximally mixed. Entropies are in nats.
-/
import BellCeilings.EntanglementPrice

namespace BellCeilings.Price

open Real Finset
open scoped BigOperators Matrix ComplexOrder ComplexConjugate Kronecker
open BellCeilings.CHSH BellCeilings.Strategy BellCeilings.Mixed CorrelationBudget

variable {dA dB : ℕ}

/-- Partial trace over `B`: `ρ_A (i, i') = ∑_j ρ ((i, j), (i', j))`. -/
def ptraceB (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Matrix (Fin dA) (Fin dA) ℂ :=
  Matrix.of fun i i' => ∑ j, ρ (i, j) (i', j)

lemma ptraceB_herm (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hρ : ρ.IsHermitian) :
    (ptraceB ρ).IsHermitian := by
  ext i i'
  simp only [Matrix.conjTranspose_apply, ptraceB, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h := congrFun (congrFun hρ (i, j)) (i', j)
  rw [Matrix.conjTranspose_apply] at h
  exact h

lemma ptraceB_trace (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : (ptraceB ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, ptraceB, Matrix.of_apply]
  rw [Fintype.sum_prod_type]

/-- The slice vector `x_j (i, j') = u i` if `j' = j`, and `0` otherwise. -/
def sliceVec (u : Fin dA → ℂ) (j : Fin dB) : Fin dA × Fin dB → ℂ := fun p => if p.2 = j then u p.1 else 0

lemma slice_dot (u : Fin dA → ℂ) (j : Fin dB) (e : Fin dA × Fin dB → ℂ) :
    star (sliceVec u j) ⬝ᵥ e = ∑ i, star (u i) * e (i, j) := by
  simp only [dotProduct, sliceVec, Pi.star_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [hj']
  · intro h; exact absurd (Finset.mem_univ j) h

lemma slice_mulVec (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (u : Fin dA → ℂ) (j : Fin dB)
    (p : Fin dA × Fin dB) : (ρ *ᵥ sliceVec u j) p = ∑ i', ρ p (i', j) * u i' := by
  simp only [Matrix.mulVec, dotProduct, sliceVec, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i' _ => ?_)
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [hj']
  · intro h; exact absurd (Finset.mem_univ j) h

lemma ptraceB_quad (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (u : Fin dA → ℂ) :
    star u ⬝ᵥ (ptraceB ρ *ᵥ u) = ∑ j, star (sliceVec u j) ⬝ᵥ (ρ *ᵥ sliceVec u j) := by
  have hR : ∀ j, star (sliceVec u j) ⬝ᵥ (ρ *ᵥ sliceVec u j) =
      ∑ i, star (u i) * ∑ i', ρ (i, j) (i', j) * u i' := by
    intro j; rw [slice_dot]; simp_rw [slice_mulVec]
  simp_rw [hR]
  have hL : star u ⬝ᵥ (ptraceB ρ *ᵥ u) = ∑ i, ∑ j, star (u i) * ∑ i', ρ (i, j) (i', j) * u i' := by
    simp only [dotProduct, Matrix.mulVec, ptraceB, Matrix.of_apply, Pi.star_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum]; congr 1
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [hL]; exact Finset.sum_comm

/-- `⟨u ⊗ v | e⟩ = ∑_j conj(v_j) ⟨x_j | e⟩`. -/
lemma prod_dot_slice (u : Fin dA → ℂ) (v : Fin dB → ℂ) (e : Fin dA × Fin dB → ℂ) :
    star (prodVec u v) ⬝ᵥ e = ∑ j, star (v j) * (star (sliceVec u j) ⬝ᵥ e) := by
  simp_rw [slice_dot]
  simp only [dotProduct, prodVec, Pi.star_apply, star_mul', Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

/-- A unit vector `e` has overlap `g = ∑_j ‖⟨x_j | e⟩‖²` with a unit product vector `u ⊗ v` (when `g > 0`). -/
lemma exists_prod_overlap (u : Fin dA → ℂ) (e : Fin dA × Fin dB → ℂ)
    (hg : 0 < ∑ j, ‖star (sliceVec u j) ⬝ᵥ e‖ ^ 2) :
    ∃ v : Fin dB → ℂ, ∑ j, ‖v j‖ ^ 2 = 1 ∧
      ‖star (prodVec u v) ⬝ᵥ e‖ ^ 2 = ∑ j, ‖star (sliceVec u j) ⬝ᵥ e‖ ^ 2 := by
  set b : Fin dB → ℂ := fun j => star (sliceVec u j) ⬝ᵥ e
  set g := ∑ j, ‖b j‖ ^ 2
  set s := Real.sqrt g
  have hs : 0 < s := Real.sqrt_pos.mpr hg
  have hs2 : s ^ 2 = g := Real.sq_sqrt hg.le
  refine ⟨fun j => b j / (s : ℂ), ?_, ?_⟩
  · have : ∀ j, ‖b j / (s : ℂ)‖ ^ 2 = ‖b j‖ ^ 2 / g := by
      intro j; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_pow, hs2]
    simp_rw [this]; rw [← Finset.sum_div, div_self hg.ne']
  · rw [prod_dot_slice]
    have h2 : ∀ j, star (b j / (s : ℂ)) * (star (sliceVec u j) ⬝ᵥ e) = ((‖b j‖ ^ 2 / s : ℝ) : ℂ) := by
      intro j
      show star (b j / (s : ℂ)) * b j = _
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
      push_cast; ring
    simp_rw [h2]
    rw [← Complex.ofReal_sum, ← Finset.sum_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Finset.sum_nonneg (fun j _ => by positivity)) hs.le), div_pow]
    rw [show (∑ x, ‖b x‖ ^ 2) = g from rfl, ← hs2]
    field_simp

/-- `⟨u | ρ_A | u⟩ = ∑ₖ λₖ gₖ`, with `gₖ = ∑_j ‖⟨x_j | eₖ⟩‖²` for the eigenvectors `eₖ` of `ρ`. -/
lemma quad_ptraceB (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hH : ρ.IsHermitian) (u : Fin dA → ℂ) :
    (star u ⬝ᵥ (ptraceB ρ *ᵥ u)).re =
      ∑ k, hH.eigenvalues k * ∑ j, ‖star (sliceVec u j) ⬝ᵥ ⇑(hH.eigenvectorBasis k)‖ ^ 2 := by
  rw [ptraceB_quad, Complex.re_sum]
  simp_rw [quad_decomp hH]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [star_dot_swap (sliceVec u j) _, norm_star]

/-- For unit `u` and a unit eigenvector of `ρ`, the slice weight `g` is at most `1`. -/
lemma slice_weight_le_one (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hH : ρ.IsHermitian)
    (u : Fin dA → ℂ) (hu : ∑ i, ‖u i‖ ^ 2 = 1) (k : Fin dA × Fin dB) :
    ∑ j, ‖star (sliceVec u j) ⬝ᵥ ⇑(hH.eigenvectorBasis k)‖ ^ 2 ≤ 1 := by
  have hnn0 : 0 ≤ ∑ j, ‖star (sliceVec u j) ⬝ᵥ ⇑(hH.eigenvectorBasis k)‖ ^ 2 :=
    Finset.sum_nonneg (fun j _ => by positivity)
  rcases hnn0.lt_or_eq with hk | hk
  · obtain ⟨v, hv, hov⟩ := exists_prod_overlap u _ hk
    have := overlap_le_one hH u v hu hv k
    linarith
  · rw [← hk]; norm_num

/-- **Local purity ceiling.** For a mixed state, Hermitian contractions and any unit vector `u`,
`|CHSH| ≤ chshCeil (1 - ⟨u | ρ_A | u⟩)`. As `chshCeil` is `2√2` on `[1/2, 1]`, only `⟨u | ρ_A | u⟩ > 1/2` gives a
constraint; the best `u` is a top eigenvector of `ρ_A` (`mixed_eigen_ceiling`). -/
theorem mixed_local_ceiling
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (A₀ A₁ : Matrix (Fin dA) (Fin dA) ℂ) (B₀ B₁ : Matrix (Fin dB) (Fin dB) ℂ)
    (hA₀H : A₀.IsHermitian) (hA₀e : ∀ i, -1 ≤ hA₀H.eigenvalues i ∧ hA₀H.eigenvalues i ≤ 1)
    (hA₁H : A₁.IsHermitian) (hA₁e : ∀ i, -1 ≤ hA₁H.eigenvalues i ∧ hA₁H.eigenvalues i ≤ 1)
    (hB₀H : B₀.IsHermitian) (hB₀e : ∀ j, -1 ≤ hB₀H.eigenvalues j ∧ hB₀H.eigenvalues j ≤ 1)
    (hB₁H : B₁.IsHermitian) (hB₁e : ∀ j, -1 ≤ hB₁H.eigenvalues j ∧ hB₁H.eigenvalues j ≤ 1)
    (u : Fin dA → ℂ) (hu : ∑ i, ‖u i‖ ^ 2 = 1) :
    |mixedChsh ρ A₀ A₁ B₀ B₁| ≤ chshCeil (1 - (star u ⬝ᵥ (ptraceB ρ *ᵥ u)).re) := by
  set hH := hρ.isHermitian
  have hlam_nn : ∀ k ∈ Finset.univ, 0 ≤ hH.eigenvalues k := fun k _ => hρ.eigenvalues_nonneg k
  have hlam_sum : ∑ k ∈ Finset.univ, hH.eigenvalues k = 1 := eigenvalues_sum_eq_one hH htr
  have hne : Nonempty (Fin dA × Fin dB) := by
    by_contra h; rw [not_nonempty_iff] at h
    have : ρ.trace = 0 := by simp [Matrix.trace]
    rw [htr] at this; exact one_ne_zero this
  obtain ⟨⟨_, j0⟩⟩ := hne
  have hgle := slice_weight_le_one ρ hH u hu
  have hpure : ∀ k ∈ Finset.univ, |chshExpect (toMat ⇑(hH.eigenvectorBasis k)) A₀ A₁ B₀ B₁| ≤
      chshCeil (1 - ∑ j, ‖star (sliceVec u j) ⬝ᵥ ⇑(hH.eigenvectorBasis k)‖ ^ 2) := by
    intro k _
    have hnn0 : 0 ≤ ∑ j, ‖star (sliceVec u j) ⬝ᵥ ⇑(hH.eigenvectorBasis k)‖ ^ 2 :=
      Finset.sum_nonneg (fun j _ => by positivity)
    rcases hnn0.lt_or_eq with hk | hk
    · obtain ⟨v, hv, hov⟩ := exists_prod_overlap u _ hk
      refine arbitrary_dim_contraction_chsh_bound _ ?_ A₀ A₁ B₀ B₁
        hA₀H hA₀e hA₁H hA₁e hB₀H hB₀e hB₁H hB₁e _ (by linarith [hgle k]) u v hu hv ?_
      · rw [frobSq_toMat]; exact onb_sum_norm_sq hH k
      · rw [overlap_toMat, hov]; linarith
    · have hv : ∑ j, ‖(Pi.single j0 (1 : ℂ) : Fin dB → ℂ) j‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single j0]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ j0) h
      refine arbitrary_dim_contraction_chsh_bound _ ?_ A₀ A₁ B₀ B₁
        hA₀H hA₀e hA₁H hA₁e hB₀H hB₀e hB₁H hB₁e _ (by linarith [hgle k]) u _ hu hv ?_
      · rw [frobSq_toMat]; exact onb_sum_norm_sq hH k
      · rw [← hk]; simp only [sub_zero, sub_self]; positivity
  have hsplit : mixedChsh ρ A₀ A₁ B₀ B₁ = ∑ k ∈ Finset.univ, hH.eigenvalues k *
      chshExpect (toMat ⇑(hH.eigenvectorBasis k)) A₀ A₁ B₀ B₁ := by
    have hterm : ∀ (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ),
        expectρ ρ (A ⊗ₖ B) = ∑ k, hH.eigenvalues k * bipExpect (toMat ⇑(hH.eigenvectorBasis k)) A B := by
      intro A B
      unfold expectρ
      rw [trace_decomp hH, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [bipExpect_toMat, Complex.re_ofReal_mul]
    unfold mixedChsh
    rw [hterm, hterm, hterm, hterm]
    simp only [chshExpect, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsum : ∑ k ∈ Finset.univ, hH.eigenvalues k *
      (1 - ∑ j, ‖star (sliceVec u j) ⬝ᵥ ⇑(hH.eigenvectorBasis k)‖ ^ 2) =
      1 - (star u ⬝ᵥ (ptraceB ρ *ᵥ u)).re := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hlam_sum]
    rw [quad_ptraceB ρ hH u]
  rw [← hsum, hsplit]
  calc |∑ k ∈ Finset.univ, hH.eigenvalues k * chshExpect (toMat ⇑(hH.eigenvectorBasis k)) A₀ A₁ B₀ B₁|
      ≤ ∑ k ∈ Finset.univ, |hH.eigenvalues k * chshExpect (toMat ⇑(hH.eigenvectorBasis k)) A₀ A₁ B₀ B₁| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.univ, hH.eigenvalues k *
          chshCeil (1 - ∑ j, ‖star (sliceVec u j) ⬝ᵥ ⇑(hH.eigenvectorBasis k)‖ ^ 2) := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        rw [abs_mul, abs_of_nonneg (hlam_nn k hk)]
        exact mul_le_mul_of_nonneg_left (hpure k hk) (hlam_nn k hk)
    _ ≤ _ := chshCeil_jensen Finset.univ hH.eigenvalues _ hlam_nn
          (fun k _ => by linarith [hgle k]) hlam_sum

/-- At an eigenvector of a Hermitian matrix, the quadratic form is the eigenvalue. -/
lemma quad_eigenvector {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) (i : Fin n) :
    (star ⇑(hM.eigenvectorBasis i) ⬝ᵥ (M *ᵥ ⇑(hM.eigenvectorBasis i))).re = hM.eigenvalues i := by
  have hev : M *ᵥ ⇑(hM.eigenvectorBasis i) = hM.eigenvalues i • ⇑(hM.eigenvectorBasis i) :=
    hM.mulVec_eigenvectorBasis i
  have hdot : star ⇑(hM.eigenvectorBasis i) ⬝ᵥ ⇑(hM.eigenvectorBasis i) = 1 := by
    have h1 : inner ℂ (hM.eigenvectorBasis i) (hM.eigenvectorBasis i) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hM.eigenvectorBasis.orthonormal.1 i]; norm_num
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    exact h1
  rw [hev, dotProduct_smul, hdot, Complex.real_smul, mul_one, Complex.ofReal_re]

/-- **The purity ceiling in eigenvalue form**: `|CHSH| ≤ chshCeil (1 - λᵢ(ρ_A))` for every eigenvalue of `ρ_A`, so
`|CHSH| ≤ chshCeil (1 - λ_max(ρ_A))`. This constrains `S` only when `λ_max(ρ_A) > 1/2`. -/
theorem mixed_eigen_ceiling
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (A₀ A₁ : Matrix (Fin dA) (Fin dA) ℂ) (B₀ B₁ : Matrix (Fin dB) (Fin dB) ℂ)
    (hA₀H : A₀.IsHermitian) (hA₀e : ∀ i, -1 ≤ hA₀H.eigenvalues i ∧ hA₀H.eigenvalues i ≤ 1)
    (hA₁H : A₁.IsHermitian) (hA₁e : ∀ i, -1 ≤ hA₁H.eigenvalues i ∧ hA₁H.eigenvalues i ≤ 1)
    (hB₀H : B₀.IsHermitian) (hB₀e : ∀ j, -1 ≤ hB₀H.eigenvalues j ∧ hB₀H.eigenvalues j ≤ 1)
    (hB₁H : B₁.IsHermitian) (hB₁e : ∀ j, -1 ≤ hB₁H.eigenvalues j ∧ hB₁H.eigenvalues j ≤ 1) (i : Fin dA) :
    |mixedChsh ρ A₀ A₁ B₀ B₁| ≤ chshCeil (1 - (ptraceB_herm ρ hρ.isHermitian).eigenvalues i) := by
  have h := mixed_local_ceiling ρ hρ htr A₀ A₁ B₀ B₁ hA₀H hA₀e hA₁H hA₁e hB₀H hB₀e hB₁H hB₁e
    ⇑((ptraceB_herm ρ hρ.isHermitian).eigenvectorBasis i) (onb_sum_norm_sq' (ptraceB_herm ρ hρ.isHermitian) i)
  rwa [quad_eigenvector] at h

/-- **The local entropy price of a mixed-state CHSH violation**, any dimension: a CHSH value above `chshCeil q`
(`0 ≤ q ≤ 1/2`) forces `h(q) ≤ S(ρ_A)`. -/
theorem mixed_marginal_entropy_price
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (A₀ A₁ : Matrix (Fin dA) (Fin dA) ℂ) (B₀ B₁ : Matrix (Fin dB) (Fin dB) ℂ)
    (hA₀H : A₀.IsHermitian) (hA₀e : ∀ i, -1 ≤ hA₀H.eigenvalues i ∧ hA₀H.eigenvalues i ≤ 1)
    (hA₁H : A₁.IsHermitian) (hA₁e : ∀ i, -1 ≤ hA₁H.eigenvalues i ∧ hA₁H.eigenvalues i ≤ 1)
    (hB₀H : B₀.IsHermitian) (hB₀e : ∀ j, -1 ≤ hB₀H.eigenvalues j ∧ hB₀H.eigenvalues j ≤ 1)
    (hB₁H : B₁.IsHermitian) (hB₁e : ∀ j, -1 ≤ hB₁H.eigenvalues j ∧ hB₁H.eigenvalues j ≤ 1)
    (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (hS : chshCeil q < |mixedChsh ρ A₀ A₁ B₀ B₁|) :
    binEntropy q ≤ entropy (ptraceB_herm ρ hρ.isHermitian).eigenvalues := by
  have hA := ptraceB_herm ρ hρ.isHermitian
  have hval : ∀ i, (star ⇑(hA.eigenvectorBasis i) ⬝ᵥ (ptraceB ρ *ᵥ ⇑(hA.eigenvectorBasis i))).re =
      hA.eigenvalues i := quad_eigenvector _ hA
  have hnn : ∀ i, 0 ≤ hA.eigenvalues i := by
    intro i
    rw [← hval i, quad_ptraceB ρ hρ.isHermitian]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hρ.eigenvalues_nonneg k)
      (Finset.sum_nonneg (fun j _ => by positivity)))
  have hdist : IsDist hA.eigenvalues :=
    ⟨hnn, eigenvalues_sum_eq_one hA (by rw [ptraceB_trace, htr])⟩
  have hcap : ∀ i, hA.eigenvalues i ≤ 1 - q := by
    intro i
    have hceil := mixed_eigen_ceiling ρ hρ htr A₀ A₁ B₀ B₁ hA₀H hA₀e hA₁H hA₁e hB₀H hB₀e hB₁H hB₁e i
    by_contra hbig
    push Not at hbig
    have hle1 : hA.eigenvalues i ≤ 1 := by
      have := Finset.single_le_sum (f := hA.eigenvalues) (fun j _ => hnn j) (Finset.mem_univ i)
      linarith [hdist.2]
    have hmono := chshCeil_mono (by linarith : (0 : ℝ) ≤ 1 - hA.eigenvalues i)
      (by linarith : 1 - hA.eigenvalues i ≤ q)
    linarith
  have h := binEntropy_le_entropy _ hdist (by linarith) (by linarith) hcap
  rwa [Real.binEntropy_one_sub] at h

end BellCeilings.Price
