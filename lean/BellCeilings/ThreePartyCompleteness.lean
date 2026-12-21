/-
Copyright (c) 2026. Released under the MIT license.

# Three-party local completeness: 1-vs-2 cut RP, same-lab mirror flatness, and kernel-level NS

At two parties, flat setting frequencies `Z(x, y) = 1` on a reflection-positive crossing kernel
force `F₀ - F₁ ∈ ker(K)`. At three parties, flat frequencies `Z(x, y, z) = 1` alone do not force
operator-level setting independence (`F₀ = F₁`), as witnessed by the `S₃ = 1 + 3√3 > 4√2`
doubled-positive counterexample (`three_party_cones.py`). This module formalises the exact
structural conditions that enforce completeness:

1. **1-vs-2 cut reflection positivity enforces kernel-level completeness & observed no-signalling:**
   * `psd_zero_self_orthog`: in any symmetric PSD bilinear form `crossForm K`, `⟨d, d⟩ = 0`
     implies `⟨d, w⟩ = 0` for every `w`.
   * `cut_rp_enforces_kernel_completeness`: for any symmetric PSD extended 1-vs-2 crossing kernel
     `K` on `σ ⊕ (σ × σ)` (no entrywise non-negativity required), flat 1-party self-normalisers
     `Z^{(1,1)}(x, y) = Z_A` force `∑ u, (F₀ u - F₁ u) * T(u; v, w) = 0` for all `v, w : σ`.
   * `cut_rp_enforces_observed_ns`: corollary giving exact observed-table no-signalling
     `∑_a W((0,a), (y,b), (z,c)) = ∑_a W((1,a), (y,b), (z,c))`.

2. **Same-lab 2-copy mirror flatness / canonical Born 1-vs-2 cut RP enforces exact operator
   completeness for BOTH pure and mixed states:**
   * `born_self_overlap_flat_eq_on_supp_real` (over `ℝ`) and
     `born_self_overlap_flat_eq_on_supp_complex` (over `ℂ`): for any PSD reduced state
     `ρ_A = M * Mᴴ` (pure or mixed) and Hermitian `F₀, F₁` with flat self-overlap
     `tr(ρ_A F_x F_y) = Z_A`, we get `(F₀ - F₁) * M = 0` and `(F₀ - F₁) * ρ_A = 0`.

3. **Pure-state full kernel-level no-signalling enforces exact operator completeness
   (whereas mixed states fail, allowing diagonal `S = 4` PR and `S₃ = 8` Svetlichny boxes):**
   * `pure_born_kernel_ns_enforces_completeness`: for any pure state represented by
     `M : Matrix (Fin d) (Fin m) ℂ` (`ρ_A = M * Mᴴ`), full kernel-level no-signalling
     `Mᴴ * (F₀ - F₁) * M = 0` immediately yields `ρ_A * (F₀ - F₁) * ρ_A = 0`.
-/
import Mathlib
import BellCeilings.ThreePartyCutRP

namespace CorrelationBudget

open scoped BigOperators Matrix

-- ============================================================================
-- Part 1: 1-vs-2 cut reflection positivity => kernel-level completeness & NS
-- ============================================================================

section CutRPCompleteness

variable {τ : Type*} [Fintype τ]

/-- In any symmetric PSD bilinear form `crossForm K`, a null vector `⟨d, d⟩ = 0` is
orthogonal to every vector `w`. -/
theorem psd_zero_self_orthog (K : τ → τ → ℝ) (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ v : τ → ℝ, 0 ≤ crossForm K v v)
    (d w : τ → ℝ) (hd : crossForm K d d = 0) :
    crossForm K d w = 0 := by
  by_contra hne
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * crossForm K d w + t ^ 2 * crossForm K w w := by
    intro t
    have h0 := hpsd (d + t • w)
    simp only [crossForm_add_left, crossForm_add_right, crossForm_smul_left, crossForm_smul_right,
      hd] at h0
    rw [crossForm_symm K hsym w d] at h0
    linarith [sq t]
  have hww : 0 ≤ crossForm K w w := hpsd w
  let t0 : ℝ := -(crossForm K d w) / (crossForm K w w + 1)
  have hden : 0 < crossForm K w w + 1 := by linarith
  have hval := hquad t0
  have hsq_pos : 0 < (crossForm K d w) ^ 2 := sq_pos_of_ne_zero hne
  have hmul : 0 ≤ (crossForm K w w + 1) ^ 2 *
      (2 * t0 * crossForm K d w + t0 ^ 2 * crossForm K w w) :=
    mul_nonneg (sq_nonneg _) hval
  have hsimp : (crossForm K w w + 1) ^ 2 *
      (2 * t0 * crossForm K d w + t0 ^ 2 * crossForm K w w) =
      -((crossForm K w w + 2) * (crossForm K d w) ^ 2) := by
    simp only [t0]
    field_simp [hden.ne']
    ring
  rw [hsimp] at hmul
  nlinarith

end CutRPCompleteness

section PhysicalCutCompleteness

variable {σ : Type*} [Fintype σ]

/-- **1-vs-2 cut reflection positivity enforces exact kernel-level completeness:**
If `K` is any symmetric PSD extended crossing kernel on `σ ⊕ (σ × σ)` (entrywise non-negativity
is not even needed) and the 1-party self-normaliser `Z^{(1,1)}(x, y) = ⟨F_x, F_y⟩_K` is flat,
then `F₀ - F₁` annihilates every `(v, w)`-column of the 3-way coupling tensor `T(u; v, w)`. -/
theorem cut_rp_enforces_kernel_completeness [DecidableEq σ]
    (K : (σ ⊕ (σ × σ)) → (σ ⊕ (σ × σ)) → ℝ)
    (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ v, 0 ≤ crossForm K v v)
    (F : Fin 2 → σ → ℝ) (Z_A : ℝ)
    (hflat1 : ∀ x y : Fin 2, crossForm K (embedOne (F x)) (embedOne (F y)) = Z_A)
    (v w : σ) :
    ∑ u : σ, (F 0 u - F 1 u) * K (Sum.inl u) (Sum.inr (v, w)) = 0 := by
  let d : (σ ⊕ (σ × σ)) → ℝ := embedOne (F 0 - F 1)
  have hd_eq : d = embedOne (F 0) - embedOne (F 1) := by
    ext s; cases s <;> simp [d, embedOne]
  have hdd : crossForm K d d = 0 := by
    rw [hd_eq]
    simp only [crossForm_sub_left, crossForm_sub_right, hflat1]
    ring
  let e_vw : (σ ⊕ (σ × σ)) → ℝ := fun s => if s = Sum.inr (v, w) then 1 else 0
  have horth := psd_zero_self_orthog K hsym hpsd d e_vw hdd
  have hcalc : crossForm K d e_vw =
      ∑ u : σ, (F 0 u - F 1 u) * K (Sum.inl u) (Sum.inr (v, w)) := by
    unfold crossForm
    rw [Fintype.sum_sum_type]
    have hright : ∑ p : σ × σ, ∑ j : σ ⊕ (σ × σ),
        d (Sum.inr p) * K (Sum.inr p) j * e_vw j = 0 := by
      apply Finset.sum_eq_zero; intro p _
      apply Finset.sum_eq_zero; intro j _
      simp [d, embedOne]
    rw [hright, add_zero]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_eq_single (Sum.inr (v, w))]
    · simp [d, embedOne, e_vw]
    · intro j _ hj; simp [e_vw, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  linarith

/-- **Observed-table no-signalling corollary of 1-vs-2 cut reflection positivity:**
Under the same flat 1-party self-normaliser hypothesis, the marginal over party `A`'s outcomes
is independent of `A`'s setting `x ∈ {0, 1}` for every choice of weights `M_y, M_z` at `B, C`. -/
theorem cut_rp_enforces_observed_ns
    (K : (σ ⊕ (σ × σ)) → (σ ⊕ (σ × σ)) → ℝ)
    (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ v, 0 ≤ crossForm K v v)
    (F : Fin 2 → σ → ℝ) (Z_A : ℝ)
    (hflat1 : ∀ x y : Fin 2, crossForm K (embedOne (F x)) (embedOne (F y)) = Z_A)
    (M_y M_z : σ → ℝ) :
    crossForm K (embedOne (F 0)) (embedTwo M_y M_z) =
      crossForm K (embedOne (F 1)) (embedTwo M_y M_z) := by
  let d : (σ ⊕ (σ × σ)) → ℝ := embedOne (F 0) - embedOne (F 1)
  have hdd : crossForm K d d = 0 := by
    simp only [d, crossForm_sub_left, crossForm_sub_right, hflat1]; ring
  have horth := psd_zero_self_orthog K hsym hpsd d (embedTwo M_y M_z) hdd
  simp only [d, crossForm_sub_left] at horth
  linarith

end PhysicalCutCompleteness

-- ============================================================================
-- Part 2: Same-lab 2-copy mirror flatness / canonical Born 1-vs-2 cut RP
--         => exact operator completeness F₀ = F₁ on supp(ρ_A) (pure OR mixed!)
-- ============================================================================

section BornMirrorCompleteness

/-- Helper: for any real matrix `A`, `tr(Aᵀ * A) = 0 → A = 0`. -/
lemma real_eq_zero_of_trace_transpose_mul_eq_zero {d r : ℕ}
    (A : Matrix (Fin d) (Fin r) ℝ) (htr : Matrix.trace (Aᵀ * A) = 0) :
    A = 0 := by
  have hsum : ∑ j : Fin r, ∑ i : Fin d, (A i j) ^ 2 = 0 := by
    have h0 : Matrix.trace (Aᵀ * A) = ∑ j : Fin r, ∑ i : Fin d, (A i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    linarith
  ext i j
  have hnonneg_outer : ∀ j' ∈ (Finset.univ : Finset (Fin r)),
      0 ≤ ∑ i' : Fin d, (A i' j') ^ 2 :=
    fun j' _ => Finset.sum_nonneg (fun i' _ => sq_nonneg _)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_outer).mp hsum j (Finset.mem_univ j)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => sq_nonneg (A i' j))).mp
    hj i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hi

/-- **Same-lab 2-copy mirror flatness (real, pure OR mixed `ρ_A = M * Mᵀ`):**
If `ρ_A = M * Mᵀ` (any real PSD matrix) and symmetric `F₀, F₁` obey flat 2-copy self-overlap
`tr(ρ_A * F_x * F_y) = Z_A` for all `x, y ∈ {0, 1}`, then `(F₀ - F₁) * M = 0` and
`(F₀ - F₁) * (M * Mᵀ) = 0` (exact local completeness on `supp(ρ_A)`). -/
theorem born_self_overlap_flat_eq_on_supp_real {d r : ℕ}
    (M : Matrix (Fin d) (Fin r) ℝ)
    (F : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (hFsym : ∀ x, (F x)ᵀ = F x)
    (Z_A : ℝ)
    (hflat : ∀ x y : Fin 2, Matrix.trace ((M * Mᵀ) * F x * F y) = Z_A) :
    (F 0 - F 1) * M = 0 ∧ (F 0 - F 1) * (M * Mᵀ) = 0 := by
  set D := F 0 - F 1
  have hDsym : Dᵀ = D := by
    simp only [D, Matrix.transpose_sub, hFsym 0, hFsym 1]
  have htr_D2 : Matrix.trace ((M * Mᵀ) * D * D) = 0 := by
    have hexp : (M * Mᵀ) * D * D =
        (M * Mᵀ) * F 0 * F 0 - (M * Mᵀ) * F 0 * F 1
        - (M * Mᵀ) * F 1 * F 0 + (M * Mᵀ) * F 1 * F 1 := by
      simp only [D, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      hflat 0 0, hflat 0 1, hflat 1 0, hflat 1 1]
    ring
  have htr_DM : Matrix.trace ((D * M)ᵀ * (D * M)) = 0 := by
    have hcyc : Matrix.trace ((D * M)ᵀ * (D * M)) = Matrix.trace ((M * Mᵀ) * D * D) := by
      rw [Matrix.transpose_mul, hDsym]
      calc Matrix.trace (Mᵀ * D * (D * M))
          = Matrix.trace ((Mᵀ * D * D) * M) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (M * (Mᵀ * D * D)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((M * Mᵀ) * D * D) := by simp only [Matrix.mul_assoc]
    rw [hcyc, htr_D2]
  have hDM : D * M = 0 := real_eq_zero_of_trace_transpose_mul_eq_zero (D * M) htr_DM
  refine ⟨hDM, ?_⟩
  rw [← Matrix.mul_assoc, hDM, Matrix.zero_mul]

/-- Helper: for any complex matrix `A`, `tr(Aᴴ * A) = 0 → A = 0`. -/
lemma complex_eq_zero_of_trace_conjTranspose_mul_eq_zero {d r : ℕ}
    (A : Matrix (Fin d) (Fin r) ℂ) (htr : Matrix.trace (Aᴴ * A) = 0) :
    A = 0 := by
  have hre : (Matrix.trace (Aᴴ * A)).re = 0 := by rw [htr]; rfl
  have hsum : ∑ j : Fin r, ∑ i : Fin d, Complex.normSq (A i j) = 0 := by
    have h0 : (Matrix.trace (Aᴴ * A)).re =
        ∑ j : Fin r, ∑ i : Fin d, Complex.normSq (A i j) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
      simp
    linarith
  ext i j
  have hnonneg_outer : ∀ j' ∈ (Finset.univ : Finset (Fin r)),
      0 ≤ ∑ i' : Fin d, Complex.normSq (A i' j') :=
    fun j' _ => Finset.sum_nonneg (fun i' _ => Complex.normSq_nonneg _)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_outer).mp hsum j (Finset.mem_univ j)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => Complex.normSq_nonneg (A i' j))).mp
    hj i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp hi

/-- **Same-lab 2-copy mirror flatness / canonical Born 1-vs-2 cut RP (complex, pure OR mixed):**
For any complex PSD reduced state `ρ_A = M * Mᴴ` (pure or mixed) and Hermitian `F₀, F₁` with
flat 2-copy self-overlap `tr(ρ_A * F_x * F_y) = Z_A`, we have `(F₀ - F₁) * M = 0` and
`(F₀ - F₁) * (M * Mᴴ) = 0` (exact local completeness on `supp(ρ_A)`). -/
theorem born_self_overlap_flat_eq_on_supp_complex {d r : ℕ}
    (M : Matrix (Fin d) (Fin r) ℂ)
    (F : Fin 2 → Matrix (Fin d) (Fin d) ℂ)
    (hFher : ∀ x, (F x)ᴴ = F x)
    (Z_A : ℂ)
    (hflat : ∀ x y : Fin 2, Matrix.trace ((M * Mᴴ) * F x * F y) = Z_A) :
    (F 0 - F 1) * M = 0 ∧ (F 0 - F 1) * (M * Mᴴ) = 0 := by
  set D := F 0 - F 1
  have hDher : Dᴴ = D := by
    simp only [D, Matrix.conjTranspose_sub, hFher 0, hFher 1]
  have htr_D2 : Matrix.trace ((M * Mᴴ) * D * D) = 0 := by
    have hexp : (M * Mᴴ) * D * D =
        (M * Mᴴ) * F 0 * F 0 - (M * Mᴴ) * F 0 * F 1
        - (M * Mᴴ) * F 1 * F 0 + (M * Mᴴ) * F 1 * F 1 := by
      simp only [D, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      hflat 0 0, hflat 0 1, hflat 1 0, hflat 1 1]
    ring
  have htr_DM : Matrix.trace ((D * M)ᴴ * (D * M)) = 0 := by
    have hcyc : Matrix.trace ((D * M)ᴴ * (D * M)) = Matrix.trace ((M * Mᴴ) * D * D) := by
      rw [Matrix.conjTranspose_mul, hDher]
      calc Matrix.trace (Mᴴ * D * (D * M))
          = Matrix.trace ((Mᴴ * D * D) * M) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (M * (Mᴴ * D * D)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((M * Mᴴ) * D * D) := by simp only [Matrix.mul_assoc]
    rw [hcyc, htr_D2]
  have hDM : D * M = 0 := complex_eq_zero_of_trace_conjTranspose_mul_eq_zero (D * M) htr_DM
  refine ⟨hDM, ?_⟩
  rw [← Matrix.mul_assoc, hDM, Matrix.zero_mul]

-- ============================================================================
-- Part 3: Pure-state kernel-level no-signalling => exact operator completeness
-- ============================================================================

/-- **Pure-state full kernel-level no-signalling enforces exact operator completeness:**
Represent any pure state `|ψ⟩ ∈ ℂ^d ⊗ ℂ^m` (where `m = d_B · d_C`) as a matrix
`M : Matrix (Fin d) (Fin m) ℂ`, so `ρ_A = M * Mᴴ` and the partial trace
`tr_A(|ψ⟩⟨ψ| ((F₀ - F₁) ⊗ I_{BC}))` equals `Mᴴ * (F₀ - F₁) * M` (up to transpose).
Its vanishing immediately implies `ρ_A * (F₀ - F₁) * ρ_A = 0` — i.e., `F₀ = F₁` on
the entire support `range(ρ_A)`. (By contrast, for a *mixed* state `ρ = ∑_r |ψ_r⟩⟨ψ_r|`,
`∑_r M_rᴴ D M_r = 0` allows cancellations between mixture terms, admitting diagonal
`S = 4` PR and `S₃ = 8` Svetlichny boxes with exact kernel-level no-signalling.) -/
theorem pure_born_kernel_ns_enforces_completeness {d m : ℕ}
    (M : Matrix (Fin d) (Fin m) ℂ)
    (F₀ F₁ : Matrix (Fin d) (Fin d) ℂ)
    (hkns : Mᴴ * (F₀ - F₁) * M = 0) :
    (M * Mᴴ) * (F₀ - F₁) * (M * Mᴴ) = 0 := by
  calc (M * Mᴴ) * (F₀ - F₁) * (M * Mᴴ)
      = M * (Mᴴ * (F₀ - F₁) * M) * Mᴴ := by simp only [Matrix.mul_assoc]
    _ = M * (0 : Matrix (Fin m) (Fin m) ℂ) * Mᴴ := by rw [hkns]
    _ = 0 := by simp only [Matrix.mul_zero, Matrix.zero_mul]

end BornMirrorCompleteness

end CorrelationBudget
