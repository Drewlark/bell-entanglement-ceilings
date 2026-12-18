/-
Copyright (c) 2026. Released under the MIT license.

# The entanglement price of a CHSH violation

For a normalized pure state `ψ` on `ℂ^dA ⊗ ℂ^dB` (any finite dimensions) and Hermitian contractions, a CHSH value
above `chshCeil q` forces the entanglement entropy of `ψ` to be at least the binary entropy `h(q)`:

  `chshCeil q < |⟨CHSH⟩_ψ|,  0 ≤ q ≤ 1/2   ⟹   h(q) ≤ S(ρ_A)`,   `ρ_A = ψ ψᴴ`.

So the pair's quantum mutual information `I(A:B) = 2 S(ρ_A)` is at least `2 h(p_min(S))`, with
`p_min(S) = (1 - √(2 - S²/4))/2`: 2 bits at Tsirelson's bound. This is the quantum entry of the price list in
`notes/NOTE_bell_trial_prices.md`, to set against the superdeterministic minimum `I_min(S)` of
`CorrelationBudget.lean`.

Proof: every positive eigenvalue of `ρ_A` is the squared overlap of `ψ` with a unit product vector, so the CHSH
ceiling (`Strategy.arbitrary_dim_contraction_chsh_bound`) caps every eigenvalue at `1 - q`; and a distribution whose
weights are all at most `t ∈ [1/2, 1]` has Shannon entropy at least `h(t)`. Entropies are in nats.
-/
import BellCeilings.MixedStateCHSH
import BellCeilings.CorrelationBudget

namespace BellCeilings.Price

open Real Finset
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
open BellCeilings.CHSH BellCeilings.Strategy CorrelationBudget

/-! ## Shannon entropy of a distribution with a capped largest weight -/

section Shannon

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma weight_le_one_sub (w : ι → ℝ) (hw : IsDist w) {i k : ι} (hik : i ≠ k) : w i ≤ 1 - w k := by
  have hpair : w i + w k = ∑ j ∈ ({i, k} : Finset ι), w j := by rw [Finset.sum_pair hik]
  have hsub : ∑ j ∈ ({i, k} : Finset ι), w j ≤ ∑ j, w j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hw.1 j)
  linarith [hw.2]

/-- `negMulLog x ≥ x · (-log y)` whenever `0 ≤ x ≤ y`. -/
lemma negMulLog_ge_mul_neg_log {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x * (-log y) ≤ negMulLog x := by
  rcases hx.lt_or_eq with hx | hx
  · have := Real.log_le_log hx hxy
    rw [negMulLog]; nlinarith
  · rw [← hx]; simp

omit [DecidableEq ι] in
/-- Min-entropy bound: if every weight is at most `t > 0`, then `H(w) ≥ -log t`. -/
lemma neg_log_le_entropy (w : ι → ℝ) (hw : IsDist w) {t : ℝ} (hle : ∀ i, w i ≤ t) :
    -log t ≤ entropy w := by
  have h : ∑ i, w i * (-log t) ≤ ∑ i, negMulLog (w i) :=
    Finset.sum_le_sum (fun i _ => negMulLog_ge_mul_neg_log (hw.1 i) (hle i))
  rw [← Finset.sum_mul, hw.2, one_mul] at h
  exact h

/-- Grouping: the entropy is at least the binary entropy of any single weight. -/
lemma binEntropy_weight_le_entropy (w : ι → ℝ) (hw : IsDist w) (k : ι) :
    binEntropy (w k) ≤ entropy w := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, entropy, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hrest : ∑ i ∈ Finset.univ.erase k, w i = 1 - w k := by
    rw [← hw.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; ring
  have h : ∑ i ∈ Finset.univ.erase k, w i * (-log (1 - w k)) ≤ ∑ i ∈ Finset.univ.erase k, negMulLog (w i) :=
    Finset.sum_le_sum (fun i hi => negMulLog_ge_mul_neg_log (hw.1 i)
      (weight_le_one_sub w hw (Finset.ne_of_mem_erase hi)))
  rw [← Finset.sum_mul, hrest] at h
  have : negMulLog (1 - w k) = (1 - w k) * (-log (1 - w k)) := by rw [negMulLog]; ring
  linarith

/-- If every weight is at most `t ∈ [1/2, 1]`, the entropy is at least `h(t)`. -/
theorem binEntropy_le_entropy (w : ι → ℝ) (hw : IsDist w) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1)
    (hle : ∀ i, w i ≤ t) : binEntropy t ≤ entropy w := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hw.2; rw [h] at this; simp at this
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ w hne
  by_cases hbig : 1 / 2 ≤ w k
  · have hanti := Real.binEntropy_strictAntiOn.antitoneOn
    have h1 : binEntropy t ≤ binEntropy (w k) :=
      hanti ⟨by norm_num at hbig ⊢; linarith, le_trans (hle k) ht1⟩ ⟨by norm_num at ht0 ⊢; linarith, ht1⟩ (hle k)
    exact h1.trans (binEntropy_weight_le_entropy w hw k)
  · push Not at hbig
    have hpos : 0 < w k := by
      by_contra hk0
      push Not at hk0
      have : ∑ i, w i ≤ 0 := Finset.sum_nonpos (fun i _ => (hk i (Finset.mem_univ i)).trans hk0)
      linarith [hw.2]
    have hmin := neg_log_le_entropy w hw (fun i => hk i (Finset.mem_univ i))
    have hlog : log 2 ≤ -log (w k) := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by rw [le_inv_comm₀ (by norm_num) hpos]; linarith)
    linarith [Real.binEntropy_le_log_two (p := t)]

end Shannon

/-! ## Eigenvalues of the reduced state are product overlaps -/

section Quantum

variable {dA dB : ℕ}

/-- `ρ_A = ψ ψᴴ` is Hermitian. -/
lemma rhoA_herm (ψ : Matrix (Fin dA) (Fin dB) ℂ) : (ψ * ψᴴ).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self ψ

/-- The eigenvalues of `ρ_A` form a probability distribution. -/
lemma rhoA_isDist (ψ : Matrix (Fin dA) (Fin dB) ℂ) (hψ : frobSq ψ = 1) :
    IsDist (rhoA_herm ψ).eigenvalues := by
  refine ⟨fun k => (Matrix.posSemidef_self_mul_conjTranspose ψ).eigenvalues_nonneg k, ?_⟩
  have htr := (rhoA_herm ψ).trace_eq_sum_eigenvalues
  rw [Matrix.trace_mul_comm] at htr
  have h1 : (Matrix.trace (ψᴴ * ψ)).re = 1 := by rw [← frobSq_eq_trace, hψ]
  have h2 := congrArg Complex.re htr
  rw [h1, Complex.re_sum] at h2
  simpa using h2.symm

/-- The overlap coefficients `a_j = ∑ᵢ conj(eᵢ) ψᵢⱼ` of an eigenvector `e` of `ρ_A` have `∑ |a_j|² = λ`. -/
lemma sum_norm_sq_coeff (ψ : Matrix (Fin dA) (Fin dB) ℂ) (k : Fin dA) :
    ∑ j, ‖∑ i, star ((⇑((rhoA_herm ψ).eigenvectorBasis k) : Fin dA → ℂ) i) * ψ i j‖ ^ 2 =
      (rhoA_herm ψ).eigenvalues k := by
  set h := rhoA_herm ψ
  set e : Fin dA → ℂ := ⇑(h.eigenvectorBasis k)
  set a : Fin dB → ℂ := fun j => ∑ i, star (e i) * ψ i j
  have hev : (ψ * ψᴴ) *ᵥ e = h.eigenvalues k • e := h.mulVec_eigenvectorBasis k
  -- star e ⬝ᵥ (ρ_A e) computed two ways
  have hleft : star e ⬝ᵥ ((ψ * ψᴴ) *ᵥ e) = ∑ j, star (a j) * a j := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Matrix.conjTranspose_apply, a, Pi.star_apply,
      star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hright : star e ⬝ᵥ ((ψ * ψᴴ) *ᵥ e) = (h.eigenvalues k : ℂ) := by
    rw [hev]
    have hdot : star e ⬝ᵥ e = 1 := by
      have h1 : inner ℂ (h.eigenvectorBasis k) (h.eigenvectorBasis k) = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, h.eigenvectorBasis.orthonormal.1 k]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa [e, dotProduct_comm] using h1
    rw [dotProduct_smul, hdot, Complex.real_smul, mul_one]
  have hsum : (∑ j, star (a j) * a j) = ((∑ j, ‖a j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.conj_mul']
  have := hleft.symm.trans hright
  rw [hsum] at this
  exact_mod_cast this

/-- Every positive eigenvalue of `ρ_A` is the squared overlap of `ψ` with a unit product vector. -/
lemma eigenvalue_eq_overlap (ψ : Matrix (Fin dA) (Fin dB) ℂ) (k : Fin dA)
    (hk : 0 < (rhoA_herm ψ).eigenvalues k) :
    ∃ (u : Fin dA → ℂ) (v : Fin dB → ℂ), ∑ i, ‖u i‖ ^ 2 = 1 ∧ ∑ j, ‖v j‖ ^ 2 = 1 ∧
      ‖∑ i, ∑ j, star (u i * v j) * ψ i j‖ ^ 2 = (rhoA_herm ψ).eigenvalues k := by
  set h := rhoA_herm ψ
  set lam := h.eigenvalues k
  set e : Fin dA → ℂ := ⇑(h.eigenvectorBasis k)
  set a : Fin dB → ℂ := fun j => ∑ i, star (e i) * ψ i j
  have ha : ∑ j, ‖a j‖ ^ 2 = lam := sum_norm_sq_coeff ψ k
  set s : ℝ := Real.sqrt lam
  have hs : 0 < s := Real.sqrt_pos.mpr hk
  have hs2 : s ^ 2 = lam := Real.sq_sqrt hk.le
  refine ⟨e, fun j => a j / (s : ℂ), Mixed.onb_sum_norm_sq' h k, ?_, ?_⟩
  · have : ∀ j, ‖a j / (s : ℂ)‖ ^ 2 = ‖a j‖ ^ 2 / lam := by
      intro j; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_pow, hs2]
    simp_rw [this]; rw [← Finset.sum_div, ha, div_self hk.ne']
  · have hov : ∑ i, ∑ j, star (e i * (a j / (s : ℂ))) * ψ i j = (s : ℂ) := by
      have h1 : ∑ i, ∑ j, star (e i * (a j / (s : ℂ))) * ψ i j
          = ∑ j, star (a j / (s : ℂ)) * a j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [a, Finset.mul_sum, star_mul']
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      have h2 : ∀ j, star (a j / (s : ℂ)) * a j = ((‖a j‖ ^ 2 / s : ℝ) : ℂ) := by
        intro j
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
        push_cast; ring
      rw [h1]; simp_rw [h2]
      rw [← Complex.ofReal_sum, ← Finset.sum_div, ha, ← hs2]
      congr 1; field_simp
    rw [hov, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, hs2]

/-- **The entanglement price of a CHSH violation.** For a normalized pure state in any finite dimension and
Hermitian contractions, a CHSH value above `chshCeil q` (`0 ≤ q ≤ 1/2`) forces the entanglement entropy
`S(ρ_A)` (nats) to be at least the binary entropy `h(q)`. -/
theorem entanglement_entropy_price (ψ : Matrix (Fin dA) (Fin dB) ℂ) (hψ : frobSq ψ = 1)
    (A₀ A₁ : Matrix (Fin dA) (Fin dA) ℂ) (B₀ B₁ : Matrix (Fin dB) (Fin dB) ℂ)
    (hA₀H : A₀.IsHermitian) (hA₀e : ∀ i, -1 ≤ hA₀H.eigenvalues i ∧ hA₀H.eigenvalues i ≤ 1)
    (hA₁H : A₁.IsHermitian) (hA₁e : ∀ i, -1 ≤ hA₁H.eigenvalues i ∧ hA₁H.eigenvalues i ≤ 1)
    (hB₀H : B₀.IsHermitian) (hB₀e : ∀ j, -1 ≤ hB₀H.eigenvalues j ∧ hB₀H.eigenvalues j ≤ 1)
    (hB₁H : B₁.IsHermitian) (hB₁e : ∀ j, -1 ≤ hB₁H.eigenvalues j ∧ hB₁H.eigenvalues j ≤ 1)
    (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (hS : chshCeil q < |chshExpect ψ A₀ A₁ B₀ B₁|) :
    binEntropy q ≤ entropy (rhoA_herm ψ).eigenvalues := by
  have hcap : ∀ k, (rhoA_herm ψ).eigenvalues k ≤ 1 - q := by
    intro k
    by_contra hk
    push Not at hk
    have hpos : 0 < (rhoA_herm ψ).eigenvalues k := by linarith
    obtain ⟨u, v, hu, hv, hov⟩ := eigenvalue_eq_overlap ψ k hpos
    have := arbitrary_dim_contraction_chsh_bound ψ hψ A₀ A₁ B₀ B₁ hA₀H hA₀e hA₁H hA₁e hB₀H hB₀e hB₁H hB₁e
      q hq0 u v hu hv (by rw [hov]; exact hk.le)
    linarith
  have h := binEntropy_le_entropy _ (rhoA_isDist ψ hψ) (by linarith) (by linarith) hcap
  rwa [Real.binEntropy_one_sub] at h

end Quantum

end BellCeilings.Price
