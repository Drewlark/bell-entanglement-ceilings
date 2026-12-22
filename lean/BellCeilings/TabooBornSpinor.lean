/-
Copyright (c) 2026. Released under the MIT license.

# Born-Crossing Theorem, 3D Spin Twist Average, and Wide-Zone Failure

For a hard-exclusion taboo source, the long-time coupling is `K(u, v) = φ(u, v)^2`, where `φ` is the
top eigenvector as a function of the two boundary labels `(u, v)`. This module proves:

1. **Born-crossing theorem (`born_crossing_of_signed_gram`, `born_crossing_of_signed_posSemidef`,
   `flat_born_readout_is_quantum`):**
   If some sign choice `s(u, v) ∈ {-1, +1}` makes `Φ(u, v) = s(u, v) φ(u, v)` positive semidefinite,
   then `K(u, v) = tr(X_u X_v)` with `X_u ⪰ 0` (`IsBornCrossing K`). Every non-negative mirror readout
   with flat setting-pair normaliser `Z > 0` then yields a **genuine quantum table**: an explicit pure
   state `Ψ` (`‖Ψ‖₂ = 1`) and symmetric PSD POVMs `E x a` (`∑_a E x a = 1`) satisfying Born's rule
   `P(a, b | x, y) = ⟨Ψ | (E x a ⊗ E y b) | Ψ⟩` (handling singular reduced states `S₀` via spectral
   projection onto `range(S₀)`).
2. **PSD necessity and wide-zone failure (`born_crossing_quadForm_nonneg`,
   `not_signed_psd_of_neg_quadForm`, `wide_zone_n8_w1_not_signed_psd`):**
   Every Born-crossing kernel is PSD; the wide-zone coupling at `N = 8, w = 1` (`W = [1, 3/4, 1/4, 0,
   0, 0, 1/4, 3/4]`) has a strictly negative quadratic form `4 - 3√2 < 0` and therefore admits no sign
   choice making `s ∘ φ` PSD.
3. **Applications (`circle_taboo_born_crossing`, `so3_taboo_born_crossing`,
   `partly_entangled_born_crossing`, `partly_entangled_flat_Z`):**
   * Circle: `K(u, v) = (1 + cos(θ u - θ v)) / 2 = tr(X_u X_v)` with rank-1 `2×2` PSD `X_u`.
   * `SO(3)`: `K(u, v) = (q_u · q_v)^2 = tr(X_u X_v)` with rank-1 `4×4` PSD `X_u` for unit quaternions.
   * Partly entangled states `|ψ_γ⟩ = cos γ |00⟩ + sin γ |11⟩`: `K_γ(x, y) = (cos γ cos(x/2) cos(y/2)
     + sin γ sin(x/2) sin(y/2))^2` is a `2×2` Born crossing with exact flat `Z = 1`.
4. **3D spin from `SO(3)` twist averaging (`so3_twist_average_two_point`,
   `so3_twist_average_integral`):**
   For any two unit quaternions `qA, qB ∈ S³`, averaging `4 (qTwist qA α · qTwist qB β)^2` over each
   lab's twist angle `α, β ∈ [0, 2π)` (or discretely over `{0, π}`) equals `1 + qRotZ qA · qRotZ qB`.
-/
import Mathlib
import BellCeilings.PairwiseTriangleNoGo

namespace CorrelationBudget

open scoped BigOperators
open Matrix Finset

-- ============================================================================
-- Part 1: Born-crossing theorem & flat readouts give quantum tables
-- ============================================================================

section BornCrossing

/-- Rank-1 real outer product `v vᵀ` is symmetric positive semidefinite. -/
lemma posSemidef_vecMulVec_self {n : Type*} [Fintype n] (v : n → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · intro x
    have h : dotProduct (star x) ((Matrix.vecMulVec v v).mulVec x) = (dotProduct v x) ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum,
        Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [h]
    exact sq_nonneg _

/-- Trace of the product of two rank-1 outer products equals the squared inner product:
`tr((u uᵀ)(v vᵀ)) = (u · v)^2`. -/
lemma trace_vecMulVec_mul_vecMulVec {n : Type*} [Fintype n] (u v : n → ℝ) :
    Matrix.trace (Matrix.vecMulVec u u * Matrix.vecMulVec v v) = (dotProduct u v) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, sq,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

/-- A kernel `K : σ → σ → ℝ` is a **Born crossing** (completely positive semidefinite) if
`K u v = tr(X_u X_v)` for symmetric positive semidefinite matrices `X_u` of some finite size `d`. -/
def IsBornCrossing {σ : Type*} (K : σ → σ → ℝ) : Prop :=
  ∃ (d : ℕ) (X : σ → Matrix (Fin d) (Fin d) ℝ),
    (∀ u, (X u).PosSemidef) ∧ ∀ u v, K u v = Matrix.trace (X u * X v)

/-- **Born-crossing theorem (Gram form):**
If `K u v = (φ u v)^2` and some choice of signs `s u v ∈ {-1, +1}` makes `s u v * φ u v` a
finite-dimensional Gram matrix `⟨ψ u, ψ v⟩`, then `K u v = tr(X_u X_v)` with rank-1 PSD
`X_u = ψ_u ψ_uᵀ`. -/
theorem born_crossing_of_signed_gram {σ : Type*} {d : ℕ}
    (K φ s : σ → σ → ℝ) (ψ : σ → Fin d → ℝ)
    (hK : ∀ u v, K u v = (φ u v) ^ 2)
    (hs : ∀ u v, s u v = 1 ∨ s u v = -1)
    (hgram : ∀ u v, s u v * φ u v = dotProduct (ψ u) (ψ v)) :
    IsBornCrossing K := by
  refine ⟨d, fun u => Matrix.vecMulVec (ψ u) (ψ u), fun u => posSemidef_vecMulVec_self (ψ u), ?_⟩
  intro u v
  rw [trace_vecMulVec_mul_vecMulVec, ← hgram u v, hK u v]
  rcases hs u v with h | h <;> simp [h]

/-- **Born-crossing theorem (Mathlib `Matrix.PosSemidef` form):**
On any finite index type `σ`, if `K u v = (φ u v)^2` and some choice of signs `s u v ∈ {-1, +1}`
makes the matrix `Φ u v = s u v * φ u v` positive semidefinite, then `K` is a Born crossing
`K u v = tr(X_u X_v)` with `X_u ⪰ 0`. -/
theorem born_crossing_of_signed_posSemidef {σ : Type*} [Fintype σ] [DecidableEq σ]
    (K φ s : σ → σ → ℝ)
    (hK : ∀ u v, K u v = (φ u v) ^ 2)
    (hs : ∀ u v, s u v = 1 ∨ s u v = -1)
    (hΦ : (Matrix.of (fun u v => s u v * φ u v)).PosSemidef) :
    IsBornCrossing K := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let R : Matrix σ σ ℝ := psdSqrt hΦ
  have hR_sym : Rᵀ = R := psdSqrt_transpose hΦ
  have hRR : R * R = Matrix.of (fun u v => s u v * φ u v) := psdSqrt_mul_self hΦ
  let ψ : σ → Fin (Fintype.card σ) → ℝ := fun u k => R u (e.symm k)
  refine born_crossing_of_signed_gram K φ s ψ hK hs ?_
  intro u v
  have hent := congrFun (congrFun hRR u) v
  simp only [Matrix.mul_apply, Matrix.of_apply] at hent
  rw [← hent]
  simp only [dotProduct, ψ]
  rw [Equiv.sum_comp e.symm (fun k => R u k * R v k)]
  apply Finset.sum_congr rfl; intro k _
  have hkt := congrFun (congrFun hR_sym k) v
  simp only [Matrix.transpose_apply] at hkt
  rw [← hkt]

/-- **Every Born-crossing kernel is positive semidefinite:**
`∑ u, ∑ v, h u * K u v * h v = tr((∑ u, h u • X_u)^2) ≥ 0`. -/
theorem born_crossing_quadForm_nonneg {σ : Type*} [Fintype σ]
    (K : σ → σ → ℝ) (hB : IsBornCrossing K) (h : σ → ℝ) :
    0 ≤ ∑ u : σ, ∑ v : σ, h u * K u v * h v := by
  rcases hB with ⟨d, X, hX, hK⟩
  let M : Matrix (Fin d) (Fin d) ℝ := ∑ u : σ, h u • X u
  have hM_sym : Mᵀ = M := by
    simp only [M, Matrix.transpose_sum, Matrix.transpose_smul]
    apply Finset.sum_congr rfl; intro u _
    rw [transpose_eq_of_isHermitian (hX u).isHermitian]
  have hsum_eq : ∑ u : σ, ∑ v : σ, h u * K u v * h v = Matrix.trace (Mᵀ * M) := by
    rw [hM_sym]
    simp only [M, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    rw [hK v u]; ring
  rw [hsum_eq, trace_transpose_mul_self]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

/-- **Contrapositive (obstruction to signed-PSD):**
If `K u v = (φ u v)^2` has a strictly negative quadratic form `∑ u, ∑ v, h u * K u v * h v < 0`,
then **no** choice of signs `s u v ∈ {-1, +1}` can make `s ∘ φ` positive semidefinite. -/
theorem not_signed_psd_of_neg_quadForm {σ : Type*} [Fintype σ] [DecidableEq σ]
    (K φ : σ → σ → ℝ) (h : σ → ℝ)
    (hK : ∀ u v, K u v = (φ u v) ^ 2)
    (hneg : ∑ u : σ, ∑ v : σ, h u * K u v * h v < 0) :
    ¬ ∃ s : σ → σ → ℝ, (∀ u v, s u v = 1 ∨ s u v = -1) ∧
        (Matrix.of (fun u v => s u v * φ u v)).PosSemidef := by
  rintro ⟨s, hs, hΦ⟩
  have hB := born_crossing_of_signed_posSemidef K φ s hK hs hΦ
  linarith [born_crossing_quadForm_nonneg K hB h]

/-- Non-negative linear combinations of PSD matrices are PSD. -/
lemma posSemidef_sum_smul {d : ℕ} {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (A : ι → Matrix (Fin d) (Fin d) ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, w i • A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using Matrix.PosSemidef.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hA a (Finset.mem_insert_self a t)).smul (hw a (Finset.mem_insert_self a t))).add
      (ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
          (fun i hi => hA i (Finset.mem_insert_of_mem hi)))

/-- If `A` and `B` are real symmetric PSD with `A + B = S` and `S *ᵥ v = 0`, then `A *ᵥ v = 0`. -/
lemma psd_mulVec_zero_of_add_eq {d : ℕ} {A B S : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hadd : A + B = S)
    {v : Fin d → ℝ} (hv : S.mulVec v = 0) : A.mulVec v = 0 := by
  have hqA : 0 ≤ dotProduct v (A.mulVec v) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v
  have hqB : 0 ≤ dotProduct v (B.mulVec v) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 v
  have hqS : dotProduct v (A.mulVec v) + dotProduct v (B.mulVec v) = 0 := by
    calc dotProduct v (A.mulVec v) + dotProduct v (B.mulVec v)
        = dotProduct v ((A + B).mulVec v) := by rw [Matrix.add_mulVec, dotProduct_add]
      _ = dotProduct v (S.mulVec v) := by rw [hadd]
      _ = 0 := by rw [hv, dotProduct_zero]
  have hqA0 : dotProduct v (A.mulVec v) = 0 := by linarith
  let R := psdSqrt hA
  have hR_sym : Rᵀ = R := psdSqrt_transpose hA
  have hRR : R * R = A := psdSqrt_mul_self hA
  have hnorm : dotProduct (R.mulVec v) (R.mulVec v) = 0 := by
    calc dotProduct (R.mulVec v) (R.mulVec v)
        = dotProduct (vecMul (R.mulVec v) R) v := by rw [dotProduct_mulVec]
      _ = dotProduct (Rᵀ.mulVec (R.mulVec v)) v := by rw [mulVec_transpose]
      _ = dotProduct ((R * R).mulVec v) v := by rw [hR_sym, Matrix.mulVec_mulVec]
      _ = dotProduct v (A.mulVec v) := by rw [hRR, dotProduct_comm]
      _ = 0 := hqA0
  have hRv0 : R.mulVec v = 0 := by
    ext i
    have hsum : ∑ k : Fin d, (R.mulVec v k) ^ 2 = 0 := by simpa [dotProduct, sq] using hnorm
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (R.mulVec v k)).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  calc A.mulVec v = (R * R).mulVec v := by rw [hRR]
    _ = R.mulVec (R.mulVec v) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hRv0, Matrix.mulVec_zero]

/-- **Flatness forces constant operator sum:**
If symmetric matrices `F : X_set → Matrix (Fin d) (Fin d) ℝ` satisfy `tr(F x * F y) = Z` for all
`x, y`, then `F x = F y` for all `x, y`. -/
theorem flat_born_sum_eq {X_set : Type*} {d : ℕ}
    (F : X_set → Matrix (Fin d) (Fin d) ℝ) (Z : ℝ)
    (hsym : ∀ x, (F x)ᵀ = F x)
    (hflat : ∀ x y, Matrix.trace (F x * F y) = Z) :
    ∀ x y, F x = F y := by
  intro x y
  let D : Matrix (Fin d) (Fin d) ℝ := F x - F y
  have hD_sym : Dᵀ = D := by simp [D, hsym x, hsym y]
  have htr : Matrix.trace (Dᵀ * D) = 0 := by
    rw [hD_sym]
    have hexp : D * D = F x * F x - F x * F y - F y * F x + F y * F y := by
      simp only [D, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hflat, hflat, hflat, hflat]
    ring
  have hD0 : D = 0 := eq_zero_of_trace_transpose_mul_self_eq_zero htr
  exact sub_eq_zero.mp hD0

/-- **Flat Born-crossing readouts give genuine quantum tables (Sikora–Varvitsiotis Theorem 3.7 direction):**
Given a Born-crossing kernel `K u v = tr(X_u X_v)` (`X_u ⪰ 0`), any non-negative mirror readout
`M : X_set → A_set → σ → ℝ` with flat setting-pair normaliser `Z > 0` admits:
- a normalised pure bipartite state `Ψ : Fin d × Fin d → ℝ` (`∑ p, (Ψ p)^2 = 1`), and
- symmetric PSD POVMs `E : X_set → A_set → Matrix (Fin d) (Fin d) ℝ` (`∀ x, ∑ a, E x a = 1`),
reproducing the exact observed table `P(a, b | x, y) = W((x, a), (y, b)) / Z` by Born's rule
`∑ i j i' j', Ψ (i, j) * E x a i i' * E y b j j' * Ψ (i', j')`. -/
theorem flat_born_readout_is_quantum
    {σ X_set A_set : Type*} [Fintype σ] [Fintype A_set] [Nonempty X_set] [Nonempty A_set]
    [DecidableEq A_set]
    (K : σ → σ → ℝ) (hB : IsBornCrossing K)
    (M : X_set → A_set → σ → ℝ) (hM : ∀ x a u, 0 ≤ M x a u)
    (Z : ℝ) (hZ : 0 < Z)
    (hflat : ∀ x y : X_set,
      ∑ u : σ, ∑ v : σ, (∑ a : A_set, M x a u) * K u v * (∑ b : A_set, M y b v) = Z) :
    ∃ (d : ℕ) (Ψ : Fin d × Fin d → ℝ) (E : X_set → A_set → Matrix (Fin d) (Fin d) ℝ),
      (∑ p : Fin d × Fin d, (Ψ p) ^ 2 = 1) ∧
      (∀ x a, (E x a).PosSemidef) ∧
      (∀ x, ∑ a : A_set, E x a = 1) ∧
      ∀ (x y : X_set) (a b : A_set),
        (∑ u : σ, ∑ v : σ, M x a u * K u v * M y b v) / Z =
          ∑ i : Fin d, ∑ j : Fin d, ∑ i' : Fin d, ∑ j' : Fin d,
            Ψ (i, j) * E x a i i' * E y b j j' * Ψ (i', j') := by
  rcases hB with ⟨d, X, hX, hK⟩
  let Y : X_set → A_set → Matrix (Fin d) (Fin d) ℝ := fun x a => ∑ u : σ, M x a u • X u
  let F : X_set → Matrix (Fin d) (Fin d) ℝ := fun x => ∑ a : A_set, Y x a
  have hY_psd : ∀ x a, (Y x a).PosSemidef := fun x a =>
    posSemidef_sum_smul Finset.univ (fun u => M x a u) X (fun u _ => hM x a u) (fun u _ => hX u)
  have hF_psd : ∀ x, (F x).PosSemidef := fun x => by
    simpa [F] using posSemidef_sum_smul Finset.univ (fun _ => (1 : ℝ)) (Y x)
      (fun _ _ => zero_le_one) (fun a _ => hY_psd x a)
  have hW_tr : ∀ x y a b,
      ∑ u : σ, ∑ v : σ, M x a u * K u v * M y b v = Matrix.trace (Y x a * Y y b) := by
    intro x y a b
    simp only [Y, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    rw [hK v u]; ring
  have hF_tr : ∀ x y, Matrix.trace (F x * F y) = Z := by
    intro x y
    calc Matrix.trace (F x * F y)
        = ∑ a : A_set, ∑ b : A_set, Matrix.trace (Y x a * Y y b) := by
          simp only [F, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
          rw [Finset.sum_comm]
      _ = ∑ a : A_set, ∑ b : A_set, ∑ u : σ, ∑ v : σ, M x a u * K u v * M y b v := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          rw [hW_tr]
      _ = ∑ u : σ, ∑ v : σ, (∑ a : A_set, M x a u) * K u v * (∑ b : A_set, M y b v) := by
          rw [Finset.sum_comm]
          have h1 : ∀ b : A_set, ∑ a : A_set, ∑ u : σ, ∑ v : σ, M x a u * K u v * M y b v =
              ∑ u : σ, ∑ v : σ, (∑ a : A_set, M x a u) * K u v * M y b v := by
            intro b
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro v _
            rw [← Finset.sum_mul, ← Finset.sum_mul]
          simp_rw [h1]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro v _
          rw [← Finset.mul_sum]
      _ = Z := hflat x y
  let x₀ : X_set := Classical.arbitrary X_set
  let S₀ : Matrix (Fin d) (Fin d) ℝ := F x₀
  have hF_eq : ∀ x, F x = S₀ := fun x =>
    flat_born_sum_eq F Z (fun z => transpose_eq_of_isHermitian (hF_psd z).isHermitian) hF_tr x x₀
  have hS₀_psd : S₀.PosSemidef := hF_psd x₀
  have hS₀_sym : S₀ᵀ = S₀ := transpose_eq_of_isHermitian hS₀_psd.isHermitian
  -- Spectral decomposition of S₀: S₀ = U * diag(lam) * Uᵀ
  let U : Matrix (Fin d) (Fin d) ℝ := hS₀_psd.isHermitian.eigenvectorUnitary.1
  let lam : Fin d → ℝ := hS₀_psd.isHermitian.eigenvalues
  have hstarU : star U = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hUtU : Uᵀ * U = 1 := by
    rw [← hstarU]; exact Matrix.mem_unitaryGroup_iff'.mp hS₀_psd.isHermitian.eigenvectorUnitary.2
  have hUUt : U * Uᵀ = 1 := by
    rw [← hstarU]; exact Matrix.mem_unitaryGroup_iff.mp hS₀_psd.isHermitian.eigenvectorUnitary.2
  have hS₀_spec : S₀ = U * Matrix.diagonal lam * Uᵀ := by
    have h := hS₀_psd.isHermitian.spectral_theorem
    simpa [U, lam, hstarU, RCLike.ofReal_real_eq_id, Function.comp_id] using h
  have hlam_nn : ∀ k, 0 ≤ lam k := hS₀_psd.eigenvalues_nonneg
  let d_pinv : Fin d → ℝ := fun k => if lam k = 0 then 0 else 1 / Real.sqrt (lam k)
  let d_ker : Fin d → ℝ := fun k => if lam k = 0 then 1 else 0
  let d_rng : Fin d → ℝ := fun k => if lam k = 0 then 0 else 1
  let Pinv : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal d_pinv * Uᵀ
  let Pker : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal d_ker * Uᵀ
  let Prng : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal d_rng * Uᵀ
  have hPinv_sym : Pinvᵀ = Pinv := by
    simp only [Pinv, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hPker_psd : Pker.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Pker,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
    · let w := Uᵀ.mulVec v
      have hq : dotProduct (star v) (Pker.mulVec v) = ∑ k : Fin d, d_ker k * (w k) ^ 2 := by
        simp only [star_trivial, Pker, w]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          dotProduct_mulVec, ← mulVec_transpose]
        simp only [dotProduct, Matrix.mulVec_diagonal, sq]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hq]
      refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (sq_nonneg _)
      simp only [d_ker]; split_ifs <;> norm_num
  -- Key support property: Pker * Y x a = 0 and Prng * Y x a = Y x a = Y x a * Prng
  have hPker_Y : ∀ x a, Pker * Y x a = 0 := by
    intro x a
    have hY_sym : (Y x a)ᵀ = Y x a := transpose_eq_of_isHermitian (hY_psd x a).isHermitian
    -- Every column of Pker is in ker(S₀), so Y x a * Pker = 0; transpose gives Pker * Y x a = 0!
    have hS₀_Pker : S₀ * Pker = 0 := by
      rw [hS₀_spec]
      calc (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal d_ker * Uᵀ)
          = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal d_ker * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lam * Matrix.diagonal d_ker) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by
            have hd : Matrix.diagonal lam * Matrix.diagonal d_ker = 0 := by
              rw [Matrix.diagonal_mul_diagonal]
              ext i j; simp only [Matrix.diagonal_apply, Matrix.zero_apply, d_ker]
              by_cases h1 : i = j
              · subst h1; by_cases h2 : lam i = 0 <;> simp [h2]
              · simp [h1]
            rw [hd, Matrix.mul_zero, Matrix.zero_mul]
    have hY_Pker : Y x a * Pker = 0 := by
      -- Express F x = Y x a + B with B = ∑_{a' ≠ a} Y x a' PSD
      let B : Matrix (Fin d) (Fin d) ℝ := ∑ a' ∈ Finset.univ.erase a, Y x a'
      have hB_psd : B.PosSemidef := by
        simpa [B] using posSemidef_sum_smul (Finset.univ.erase a) (fun _ => (1 : ℝ)) (Y x)
          (fun _ _ => zero_le_one) (fun a' _ => hY_psd x a')
      have hadd : Y x a + B = S₀ := by
        rw [← hF_eq x]; exact Finset.add_sum_erase Finset.univ (Y x) (Finset.mem_univ a)
      ext i j
      have hcol : S₀.mulVec (fun k => Pker k j) = 0 := by
        ext r
        have := congrFun (congrFun hS₀_Pker r) j
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hYcol := psd_mulVec_zero_of_add_eq (hY_psd x a) hB_psd hadd hcol
      have := congrFun hYcol i
      simpa [Matrix.mul_apply, mulVec, dotProduct] using this
    have hPker_sym : Pkerᵀ = Pker := by
      simp only [Pker, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    calc Pker * Y x a = (Y x a * Pker)ᵀ := by rw [Matrix.transpose_mul, hPker_sym, hY_sym]
      _ = 0 := by rw [hY_Pker, Matrix.transpose_zero]
  have hPrng_add_Pker : Prng + Pker = 1 := by
    calc Prng + Pker
        = U * (Matrix.diagonal d_rng + Matrix.diagonal d_ker) * Uᵀ := by
          simp only [Prng, Pker, Matrix.mul_add, Matrix.add_mul]
      _ = U * (1 : Matrix (Fin d) (Fin d) ℝ) * Uᵀ := by
          congr 2; ext i j
          simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply, d_rng, d_ker]
          split_ifs <;> norm_num
      _ = 1 := by rw [Matrix.mul_one, hUUt]
  have hPrng_Y : ∀ x a, Prng * Y x a = Y x a := by
    intro x a
    calc Prng * Y x a = (Prng + Pker) * Y x a := by rw [Matrix.add_mul, hPker_Y, add_zero]
      _ = Y x a := by rw [hPrng_add_Pker, Matrix.one_mul]
  have hY_Prng : ∀ x a, Y x a * Prng = Y x a := by
    intro x a
    have hY_sym : (Y x a)ᵀ = Y x a := transpose_eq_of_isHermitian (hY_psd x a).isHermitian
    have hPrng_sym : Prngᵀ = Prng := by
      simp only [Prng, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    calc Y x a * Prng = (Prng * Y x a)ᵀ := by rw [Matrix.transpose_mul, hPrng_sym, hY_sym]
      _ = Y x a := by rw [hPrng_Y, hY_sym]
  -- Define pure state Ψ and POVMs E x a
  let Ψ : Fin d × Fin d → ℝ := fun p => S₀ p.1 p.2 / Real.sqrt Z
  let E : X_set → A_set → Matrix (Fin d) (Fin d) ℝ :=
    fun x a => Pinv * Y x a * Pinv + (1 / (Fintype.card A_set : ℝ)) • Pker
  refine ⟨d, Ψ, E, ?_, ?_, ?_, ?_⟩
  · -- (i) Unit norm of Ψ
    have hnorm : ∑ p : Fin d × Fin d, (Ψ p) ^ 2 = Matrix.trace (S₀ᵀ * S₀) / Z := by
      rw [Fintype.sum_prod_type, trace_transpose_mul_self, Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro j _
      simp only [Ψ, div_pow, Real.sq_sqrt hZ.le]
      have hsym_ij := congrFun (congrFun hS₀_sym j) i
      simp only [Matrix.transpose_apply] at hsym_ij
      rw [hsym_ij]
    rw [hnorm, hS₀_sym, hF_tr x₀ x₀, div_self hZ.ne']
  · -- (ii) Every E x a is PSD
    intro x a
    have hconj : (Pinv * Y x a * Pinv).PosSemidef := by
      have h1 := (hY_psd x a).mul_mul_conjTranspose_same Pinv
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hPinv_sym] using h1
    have hcard_pos : (0 : ℝ) ≤ 1 / (Fintype.card A_set : ℝ) := by positivity
    exact hconj.add (hPker_psd.smul hcard_pos)
  · -- (iii) ∑ a, E x a = 1
    intro x
    have hcard_ne : (Fintype.card A_set : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    calc ∑ a : A_set, E x a
        = ∑ a : A_set, (Pinv * Y x a * Pinv) +
            ∑ _a : A_set, (1 / (Fintype.card A_set : ℝ)) • Pker := by
          simp only [E, Finset.sum_add_distrib]
      _ = Pinv * (∑ a : A_set, Y x a) * Pinv + Pker := by
          rw [← Matrix.sum_mul, ← Matrix.mul_sum, Finset.sum_const, Finset.card_univ,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hcard_ne, one_smul]
      _ = Pinv * S₀ * Pinv + Pker := by
          change Pinv * F x * Pinv + Pker = _; rw [hF_eq x]
      _ = Prng + Pker := by
          congr 1
          rw [hS₀_spec]
          calc (U * Matrix.diagonal d_pinv * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) *
                (U * Matrix.diagonal d_pinv * Uᵀ)
              = U * (Matrix.diagonal d_pinv * (Uᵀ * U) * Matrix.diagonal lam *
                  (Uᵀ * U) * Matrix.diagonal d_pinv) * Uᵀ := by simp only [Matrix.mul_assoc]
            _ = U * (Matrix.diagonal d_pinv * Matrix.diagonal lam * Matrix.diagonal d_pinv) * Uᵀ := by
                rw [hUtU, Matrix.mul_one, Matrix.mul_one]
            _ = U * Matrix.diagonal d_rng * Uᵀ := by
                congr 2
                rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
                congr 1; ext k
                simp only [d_pinv, d_rng]
                by_cases hk : lam k = 0
                · simp [hk]
                · have hk_pos : 0 < lam k := lt_of_le_of_ne (hlam_nn k) (Ne.symm hk)
                  simp only [hk, ↓reduceIte]
                  have hsq : Real.sqrt (lam k) * Real.sqrt (lam k) = lam k := Real.mul_self_sqrt hk_pos.le
                  field_simp [(Real.sqrt_pos.mpr hk_pos).ne']
                  linarith
      _ = 1 := hPrng_add_Pker
  · -- (iv) Exact Born rule
    intro x y a b
    rw [hW_tr x y a b]
    -- Helper: S₀ * E z c = S₀ * Pinv * Y z c * Pinv
    have hS₀_Pker_0 : S₀ * Pker = 0 := by
      rw [hS₀_spec]
      calc (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal d_ker * Uᵀ)
          = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal d_ker * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lam * Matrix.diagonal d_ker) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by
            have hd : Matrix.diagonal lam * Matrix.diagonal d_ker = 0 := by
              rw [Matrix.diagonal_mul_diagonal]; ext i j
              simp only [Matrix.diagonal_apply, Matrix.zero_apply, d_ker]
              by_cases h1 : i = j
              · subst h1; by_cases h2 : lam i = 0 <;> simp [h2]
              · simp [h1]
            rw [hd, Matrix.mul_zero, Matrix.zero_mul]
    have hPinv_S₀_Pinv : Pinv * S₀ * Pinv = Prng := by
      rw [hS₀_spec]
      calc (U * Matrix.diagonal d_pinv * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) *
            (U * Matrix.diagonal d_pinv * Uᵀ)
          = U * (Matrix.diagonal d_pinv * (Uᵀ * U) * Matrix.diagonal lam *
              (Uᵀ * U) * Matrix.diagonal d_pinv) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal d_pinv * Matrix.diagonal lam * Matrix.diagonal d_pinv) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.mul_one]
        _ = U * Matrix.diagonal d_rng * Uᵀ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            congr 1; ext k
            simp only [d_pinv, d_rng]
            by_cases hk : lam k = 0
            · simp [hk]
            · have hk_pos : 0 < lam k := lt_of_le_of_ne (hlam_nn k) (Ne.symm hk)
              simp only [hk, ↓reduceIte]
              have hsq : Real.sqrt (lam k) * Real.sqrt (lam k) = lam k := Real.mul_self_sqrt hk_pos.le
              field_simp [(Real.sqrt_pos.mpr hk_pos).ne']
              linarith
    have hSE : ∀ z c, S₀ * E z c = S₀ * Pinv * Y z c * Pinv := by
      intro z c
      simp only [E, Matrix.mul_add, Matrix.mul_smul, hS₀_Pker_0, smul_zero, add_zero,
        Matrix.mul_assoc]
    have htr_born : Matrix.trace (S₀ * E x a * S₀ * E y b) = Matrix.trace (Y x a * Y y b) := by
      calc Matrix.trace (S₀ * E x a * S₀ * E y b)
          = Matrix.trace ((S₀ * E x a) * (S₀ * E y b)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((S₀ * Pinv * Y x a * Pinv) * (S₀ * Pinv * Y y b * Pinv)) := by
            rw [hSE, hSE]
        _ = Matrix.trace (((S₀ * Pinv) * (Y x a * (Pinv * S₀ * Pinv) * Y y b)) * Pinv) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Pinv * ((S₀ * Pinv) * (Y x a * (Pinv * S₀ * Pinv) * Y y b))) := by
            rw [Matrix.trace_mul_comm]
        _ = Matrix.trace ((Pinv * S₀ * Pinv) * Y x a * (Pinv * S₀ * Pinv) * Y y b) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Prng * Y x a * Prng * Y y b) := by rw [hPinv_S₀_Pinv]
        _ = Matrix.trace (Y x a * Y y b) := by rw [hPrng_Y, hY_Prng]
    -- Expand ⟨Ψ | (E x a ⊗ E y b) | Ψ⟩ = tr(S₀ * E x a * S₀ * E y b) / Z
    have hexpand :
        ∑ i : Fin d, ∑ j : Fin d, ∑ i' : Fin d, ∑ j' : Fin d,
          Ψ (i, j) * E x a i i' * E y b j j' * Ψ (i', j') =
        Matrix.trace (S₀ * E x a * S₀ * E y b) / Z := by
      have hEyb_sym : (E y b)ᵀ = E y b := by
        have hpsd := ((hY_psd y b).mul_mul_conjTranspose_same Pinv).add
          (hPker_psd.smul (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card A_set : ℝ)))
        have hEq : E y b = Pinv * Y y b * Pinvᴴ + (1 / (Fintype.card A_set : ℝ)) • Pker := by
          simp [E, Matrix.conjTranspose_eq_transpose_of_trivial, hPinv_sym]
        rw [hEq]
        exact transpose_eq_of_isHermitian hpsd.isHermitian
      have htr_exp : Matrix.trace (S₀ * E x a * S₀ * E y b) =
          ∑ i : Fin d, ∑ j : Fin d, ∑ i' : Fin d, ∑ j' : Fin d,
            S₀ i j * E x a i i' * E y b j j' * S₀ i' j' := by
        have hraw : Matrix.trace (S₀ * E x a * S₀ * E y b) =
            ∑ j : Fin d, ∑ j' : Fin d, ∑ i' : Fin d, ∑ i : Fin d,
              S₀ i j * E x a i i' * E y b j j' * S₀ i' j' := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro j' _
          apply Finset.sum_congr rfl; intro i' _
          apply Finset.sum_congr rfl; intro i _
          have hsij : S₀ j i = S₀ i j := by
            have := congrFun (congrFun hS₀_sym j) i
            simpa [Matrix.transpose_apply] using this.symm
          have hejj : E y b j' j = E y b j j' := by
            have := congrFun (congrFun hEyb_sym j') j
            simpa [Matrix.transpose_apply] using this.symm
          rw [hsij, hejj]; ring
        rw [hraw]
        -- Move ∑ i from position 4 to position 1
        conv_lhs =>
          enter [2, j, 2, j']
          rw [Finset.sum_comm]
        conv_lhs =>
          enter [2, j]
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_comm]
      rw [htr_exp, Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro i' _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro j' _
      simp only [Ψ]
      field_simp [(Real.sqrt_pos.mpr hZ).ne']
      rw [Real.sq_sqrt hZ.le]; ring
    rw [hexpand, htr_born]

end BornCrossing

-- ============================================================================
-- Part 2: Applications (Circle, SO(3), Partly Entangled) & Wide-Zone Failure
-- ============================================================================

section Applications

/-- **Circle taboo coupling is a `2×2` Born crossing:**
`K(u, v) = (1 + cos(θ u - θ v)) / 2 = tr(X_u X_v)` with rank-1 PSD `X_u`. -/
theorem circle_taboo_born_crossing {σ : Type*} (θ : σ → ℝ) :
    IsBornCrossing (fun u v => (1 + Real.cos (θ u - θ v)) / 2) := by
  let ψ : σ → Fin 2 → ℝ := fun u => ![Real.cos (θ u / 2), Real.sin (θ u / 2)]
  refine born_crossing_of_signed_gram
    (fun u v => (1 + Real.cos (θ u - θ v)) / 2)
    (fun u v => Real.cos ((θ u - θ v) / 2))
    (fun _ _ => 1) ψ ?_ (fun _ _ => Or.inl rfl) ?_
  · intro u v
    have h2 : 2 * ((θ u - θ v) / 2) = θ u - θ v := by ring
    have h := Real.cos_two_mul ((θ u - θ v) / 2)
    rw [h2] at h; linarith
  · intro u v
    simp only [one_mul, dotProduct, Fin.sum_univ_two, ψ, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsub : (θ u - θ v) / 2 = θ u / 2 - θ v / 2 := by ring
    rw [hsub, Real.cos_sub]

/-- **`SO(3)` taboo coupling is a `4×4` Born crossing:**
For any unit-quaternion lift `q : σ → Fin 4 → ℝ`, `K(u, v) = (q_u · q_v)^2 = tr(X_u X_v)`
with rank-1 PSD `X_u = q_u q_uᵀ`. -/
theorem so3_taboo_born_crossing {σ : Type*} (q : σ → Fin 4 → ℝ) :
    IsBornCrossing (fun u v => (dotProduct (q u) (q v)) ^ 2) :=
  born_crossing_of_signed_gram
    (fun u v => (dotProduct (q u) (q v)) ^ 2)
    (fun u v => dotProduct (q u) (q v))
    (fun _ _ => 1) q (fun _ _ => rfl) (fun _ _ => Or.inl rfl) (fun _ _ => by ring)

/-- Partly entangled two-qubit amplitude `Φ_γ(x, y) = cos γ cos(x/2) cos(y/2) + sin γ sin(x/2) sin(y/2)`. -/
noncomputable def partlyEntangledAmp (γ x y : ℝ) : ℝ :=
  Real.cos γ * Real.cos (x / 2) * Real.cos (y / 2) +
  Real.sin γ * Real.sin (x / 2) * Real.sin (y / 2)

/-- **Partly entangled states `|ψ_γ⟩ = cos γ |00⟩ + sin γ |11⟩` are `2×2` Born crossings:**
`K_γ(u, v) = Φ_γ(θ u, θ v)^2 = tr(X_u X_v)` with rank-1 PSD `X_u` whenever `0 ≤ cos γ` and `0 ≤ sin γ`
(i.e. `γ ∈ [0, π/2]`). -/
theorem partly_entangled_born_crossing {σ : Type*} (γ : ℝ) (hc : 0 ≤ Real.cos γ) (hs : 0 ≤ Real.sin γ)
    (θ : σ → ℝ) :
    IsBornCrossing (fun u v => (partlyEntangledAmp γ (θ u) (θ v)) ^ 2) := by
  let ψ : σ → Fin 2 → ℝ := fun u =>
    ![Real.sqrt (Real.cos γ) * Real.cos (θ u / 2), Real.sqrt (Real.sin γ) * Real.sin (θ u / 2)]
  refine born_crossing_of_signed_gram
    (fun u v => (partlyEntangledAmp γ (θ u) (θ v)) ^ 2)
    (fun u v => partlyEntangledAmp γ (θ u) (θ v))
    (fun _ _ => 1) ψ (fun _ _ => rfl) (fun _ _ => Or.inl rfl) ?_
  intro u v
  simp only [one_mul, dotProduct, Fin.sum_univ_two, ψ, Matrix.cons_val_zero, Matrix.cons_val_one,
    partlyEntangledAmp]
  have h1 : Real.sqrt (Real.cos γ) * Real.sqrt (Real.cos γ) = Real.cos γ := Real.mul_self_sqrt hc
  have h2 : Real.sqrt (Real.sin γ) * Real.sqrt (Real.sin γ) = Real.sin γ := Real.mul_self_sqrt hs
  calc Real.cos γ * Real.cos (θ u / 2) * Real.cos (θ v / 2) +
        Real.sin γ * Real.sin (θ u / 2) * Real.sin (θ v / 2)
      = (Real.sqrt (Real.cos γ) * Real.sqrt (Real.cos γ)) * Real.cos (θ u / 2) * Real.cos (θ v / 2) +
        (Real.sqrt (Real.sin γ) * Real.sqrt (Real.sin γ)) * Real.sin (θ u / 2) * Real.sin (θ v / 2) := by
          rw [h1, h2]
    _ = Real.sqrt (Real.cos γ) * Real.cos (θ u / 2) * (Real.sqrt (Real.cos γ) * Real.cos (θ v / 2)) +
        Real.sqrt (Real.sin γ) * Real.sin (θ u / 2) * (Real.sqrt (Real.sin γ) * Real.sin (θ v / 2)) := by
          ring

/-- **Partly entangled states have exact flat setting-pair normaliser `Z(x, y) = 1`:**
Summing `Φ_γ^2` over the four outcome shifts `(0, 0), (0, π), (π, 0), (π, π)` equals `1` identically. -/
theorem partly_entangled_flat_Z (γ x y : ℝ) :
    (partlyEntangledAmp γ x y) ^ 2 +
    (partlyEntangledAmp γ x (y + Real.pi)) ^ 2 +
    (partlyEntangledAmp γ (x + Real.pi) y) ^ 2 +
    (partlyEntangledAmp γ (x + Real.pi) (y + Real.pi)) ^ 2 = 1 := by
  unfold partlyEntangledAmp
  have hx : (x + Real.pi) / 2 = x / 2 + Real.pi / 2 := by ring
  have hy : (y + Real.pi) / 2 = y / 2 + Real.pi / 2 := by ring
  simp only [hx, hy, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have h1 : Real.sin (x / 2) ^ 2 = 1 - Real.cos (x / 2) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have h2 : Real.sin (y / 2) ^ 2 = 1 - Real.cos (y / 2) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (y / 2)]
  have h3 : Real.sin γ ^ 2 = 1 - Real.cos γ ^ 2 := by linarith [Real.sin_sq_add_cos_sq γ]
  calc (Real.cos γ * Real.cos (x / 2) * Real.cos (y / 2) + Real.sin γ * Real.sin (x / 2) * Real.sin (y / 2)) ^ 2 +
        (Real.cos γ * Real.cos (x / 2) * -Real.sin (y / 2) + Real.sin γ * Real.sin (x / 2) * Real.cos (y / 2)) ^ 2 +
        (Real.cos γ * -Real.sin (x / 2) * Real.cos (y / 2) + Real.sin γ * Real.cos (x / 2) * Real.sin (y / 2)) ^ 2 +
        (Real.cos γ * -Real.sin (x / 2) * -Real.sin (y / 2) + Real.sin γ * Real.cos (x / 2) * Real.cos (y / 2)) ^ 2
      = (Real.cos γ ^ 2 + Real.sin γ ^ 2) *
          (Real.cos (x / 2) ^ 2 + Real.sin (x / 2) ^ 2) *
          (Real.cos (y / 2) ^ 2 + Real.sin (y / 2) ^ 2) := by ring
    _ = 1 := by rw [h1, h2, h3]; ring

/-- **Wide forbidden zone fails signed-PSD (`N = 8, w = 1`):**
Deleting 3 consecutive sites around the antipode of the `8`-cycle leaves the 5-site path `P_5`,
whose squared top eigenvector gives circulant coupling `W = [1, 3/4, 1/4, 0, 0, 0, 1/4, 3/4]`.
Its `k = 3` Fourier quadratic form is `4 (1 - 3√2 / 4) < 0`, so **no** sign matrix `s ∈ {±1}^{8×8}`
can make `s ∘ φ` positive semidefinite. -/
theorem wide_zone_n8_w1_not_signed_psd :
    let W : Fin 8 → ℝ := ![1, 3 / 4, 1 / 4, 0, 0, 0, 1 / 4, 3 / 4]
    let K : Fin 8 → Fin 8 → ℝ := fun i j => W (i - j)
    let φ : Fin 8 → Fin 8 → ℝ := fun i j => Real.sqrt (K i j)
    ¬ ∃ s : Fin 8 → Fin 8 → ℝ, (∀ u v, s u v = 1 ∨ s u v = -1) ∧
        (Matrix.of (fun u v => s u v * φ u v)).PosSemidef := by
  intro W K φ
  have hW_nn : ∀ k : Fin 8, 0 ≤ W k := by
    intro k; fin_cases k <;> norm_num [W]
  have hK_eq : ∀ u v : Fin 8, K u v = (φ u v) ^ 2 := fun u v =>
    (Real.sq_sqrt (hW_nn (u - v))).symm
  -- Explicit real k = 3 Fourier vector h = ![1, -√2/2, 0, √2/2, -1, √2/2, 0, -√2/2]
  set r : ℝ := Real.sqrt 2
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let h : Fin 8 → ℝ := ![1, -r / 2, 0, r / 2, -1, r / 2, 0, -r / 2]
  have hquad : ∑ u : Fin 8, ∑ v : Fin 8, h u * K u v * h v = 4 - 3 * r := by
    simp only [Fin.sum_univ_eight, K, W, h, Fin.sub_def]
    norm_num
    nlinarith [hr2]
  have hneg : ∑ u : Fin 8, ∑ v : Fin 8, h u * K u v * h v < 0 := by
    rw [hquad]
    have hlt : (4 : ℝ) < 3 * r := by
      have : (4 : ℝ) ^ 2 < (3 * r) ^ 2 := by nlinarith [hr2]
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  exact not_signed_psd_of_neg_quadForm K φ h hK_eq hneg

end Applications

-- ============================================================================
-- Part 3: 3D Spin from SO(3) Twist Averaging: E[4 (q_A · q_B)^2] = 1 + a · b
-- ============================================================================

section ThreeDSpinTwist

/-- Quaternion multiplication on `Fin 4 → ℝ` (`![w, x, y, z]`). -/
def qMul (p q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2,
    p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1,
    p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0]

/-- Image of the reference axis `ẑ = (0, 0, 1)` under the `SO(3)` rotation of unit quaternion `q`:
`q · k · q̄ = (2(xz + wy), 2(yz - wx), w² - x² - y² + z²)`. -/
def qRotZ (q : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![2 * (q 1 * q 3 + q 0 * q 2),
    2 * (q 2 * q 3 - q 0 * q 1),
    q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2]

/-- Pure-`k` unit quaternion `(0, 0, 0, 1)` (half-turn about `ẑ`). -/
def qK : Fin 4 → ℝ := ![0, 0, 0, 1]

/-- Lab quaternion with twist angle `α` about its measurement axis:
`qTwist q α = q · (cos(α/2) + sin(α/2) k)`. -/
noncomputable def qTwist (q : Fin 4 → ℝ) (α : ℝ) : Fin 4 → ℝ :=
  qMul q ![Real.cos (α / 2), 0, 0, Real.sin (α / 2)]

lemma qTwist_eq_linear (q : Fin 4 → ℝ) (α : ℝ) :
    qTwist q α = Real.cos (α / 2) • q + Real.sin (α / 2) • qMul q qK := by
  ext i
  fin_cases i <;>
    simp [qTwist, qMul, qK, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- **3D spin from `SO(3)` 2-point twist average (exact algebraic identity):**
For any two unit quaternions `qA, qB ∈ S³`, averaging `4 (q_A · q_B)^2` over the two twists
`α, β ∈ {0, π}` (i.e. `q` and `q · k`) equals `1 + qRotZ qA · qRotZ qB` identically. -/
theorem so3_twist_average_two_point (qA qB : Fin 4 → ℝ)
    (hA : dotProduct qA qA = 1) (hB : dotProduct qB qB = 1) :
    (dotProduct qA qB) ^ 2 +
    (dotProduct qA (qMul qB qK)) ^ 2 +
    (dotProduct (qMul qA qK) qB) ^ 2 +
    (dotProduct (qMul qA qK) (qMul qB qK)) ^ 2 =
      1 + dotProduct (qRotZ qA) (qRotZ qB) := by
  simp only [dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, qMul, qK, qRotZ,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA hB ⊢
  have hAB : (qA 0 * qA 0 + qA 1 * qA 1 + qA 2 * qA 2 + qA 3 * qA 3) *
      (qB 0 * qB 0 + qB 1 * qB 1 + qB 2 * qB 2 + qB 3 * qB 3) = 1 := by
    rw [hA, hB, one_mul]
  calc (qA 0 * qB 0 + qA 1 * qB 1 + qA 2 * qB 2 + qA 3 * qB 3) ^ 2 +
        (qA 0 * (qB 0 * 0 - qB 1 * 0 - qB 2 * 0 - qB 3 * 1) +
         qA 1 * (qB 0 * 0 + qB 1 * 0 + qB 2 * 1 - qB 3 * 0) +
         qA 2 * (qB 0 * 0 - qB 1 * 1 + qB 2 * 0 + qB 3 * 0) +
         qA 3 * (qB 0 * 1 + qB 1 * 0 - qB 2 * 0 + qB 3 * 0)) ^ 2 +
        ((qA 0 * 0 - qA 1 * 0 - qA 2 * 0 - qA 3 * 1) * qB 0 +
         (qA 0 * 0 + qA 1 * 0 + qA 2 * 1 - qA 3 * 0) * qB 1 +
         (qA 0 * 0 - qA 1 * 1 + qA 2 * 0 + qA 3 * 0) * qB 2 +
         (qA 0 * 1 + qA 1 * 0 - qA 2 * 0 + qA 3 * 0) * qB 3) ^ 2 +
        ((qA 0 * 0 - qA 1 * 0 - qA 2 * 0 - qA 3 * 1) * (qB 0 * 0 - qB 1 * 0 - qB 2 * 0 - qB 3 * 1) +
         (qA 0 * 0 + qA 1 * 0 + qA 2 * 1 - qA 3 * 0) * (qB 0 * 0 + qB 1 * 0 + qB 2 * 1 - qB 3 * 0) +
         (qA 0 * 0 - qA 1 * 1 + qA 2 * 0 + qA 3 * 0) * (qB 0 * 0 - qB 1 * 1 + qB 2 * 0 + qB 3 * 0) +
         (qA 0 * 1 + qA 1 * 0 - qA 2 * 0 + qA 3 * 0) * (qB 0 * 1 + qB 1 * 0 - qB 2 * 0 + qB 3 * 0)) ^ 2
      = (qA 0 * qA 0 + qA 1 * qA 1 + qA 2 * qA 2 + qA 3 * qA 3) *
          (qB 0 * qB 0 + qB 1 * qB 1 + qB 2 * qB 2 + qB 3 * qB 3) +
        (2 * (qA 1 * qA 3 + qA 0 * qA 2) * (2 * (qB 1 * qB 3 + qB 0 * qB 2)) +
         2 * (qA 2 * qA 3 - qA 0 * qA 1) * (2 * (qB 2 * qB 3 - qB 0 * qB 1)) +
         (qA 0 ^ 2 - qA 1 ^ 2 - qA 2 ^ 2 + qA 3 ^ 2) *
           (qB 0 ^ 2 - qB 1 ^ 2 - qB 2 ^ 2 + qB 3 ^ 2)) := by ring
    _ = 1 + (2 * (qA 1 * qA 3 + qA 0 * qA 2) * (2 * (qB 1 * qB 3 + qB 0 * qB 2)) +
         2 * (qA 2 * qA 3 - qA 0 * qA 1) * (2 * (qB 2 * qB 3 - qB 0 * qB 1)) +
         (qA 0 ^ 2 - qA 1 ^ 2 - qA 2 ^ 2 + qA 3 ^ 2) *
           (qB 0 ^ 2 - qB 1 ^ 2 - qB 2 ^ 2 + qB 3 ^ 2)) := by rw [hAB]

/-- Elementary twist integral: `∫_0^{2π} (A cos(t/2) + B sin(t/2))^2 dt = π (A^2 + B^2)`. -/
lemma integral_half_angle_linear_sq (A B : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), (A * Real.cos (t / 2) + B * Real.sin (t / 2)) ^ 2 =
      Real.pi * (A ^ 2 + B ^ 2) := by
  have hsub : ∫ t in (0 : ℝ)..(2 * Real.pi), (A * Real.cos (t / 2) + B * Real.sin (t / 2)) ^ 2 =
      2 * ∫ u in (0 : ℝ)..Real.pi, (A * Real.cos u + B * Real.sin u) ^ 2 := by
    have h := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun u => (A * Real.cos u + B * Real.sin u) ^ 2) (c := 2)
    have h0 : (0 : ℝ) / 2 = 0 := by norm_num
    have h2 : 2 * Real.pi / 2 = Real.pi := by ring
    rw [h0, h2] at h
    simpa [smul_eq_mul] using h
  rw [hsub]
  have hexp : ∀ u : ℝ, (A * Real.cos u + B * Real.sin u) ^ 2 =
      A ^ 2 * Real.cos u ^ 2 + (2 * A * B) * (Real.sin u * Real.cos u) + B ^ 2 * Real.sin u ^ 2 := by
    intro u; ring
  simp_rw [hexp]
  have hc1 : IntervalIntegrable (fun u => A ^ 2 * Real.cos u ^ 2) MeasureTheory.volume 0 Real.pi :=
    ((Real.continuous_cos.pow 2).const_mul _).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun u => (2 * A * B) * (Real.sin u * Real.cos u)) MeasureTheory.volume 0 Real.pi :=
    ((Real.continuous_sin.mul Real.continuous_cos).const_mul _).intervalIntegrable _ _
  have hc3 : IntervalIntegrable (fun u => B ^ 2 * Real.sin u ^ 2) MeasureTheory.volume 0 Real.pi :=
    ((Real.continuous_sin.pow 2).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hc1.add hc2) hc3, intervalIntegral.integral_add hc1 hc2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_mul_cos₁, integral_sin_sq]
  simp only [Real.sin_zero, Real.sin_pi, Real.cos_zero, Real.cos_pi]
  ring

/-- **3D spin from continuous `SO(3)` twist averaging:**
For any two unit quaternions `qA, qB ∈ S³`, averaging `4 (qTwist qA α · qTwist qB β)^2`
over both labs' twists `(α, β) ∈ [0, 2π)²` equals `1 + qRotZ qA · qRotZ qB`. -/
theorem so3_twist_average_integral (qA qB : Fin 4 → ℝ)
    (hA : dotProduct qA qA = 1) (hB : dotProduct qB qB = 1) :
    (1 / (2 * Real.pi) ^ 2) *
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        ∫ β in (0 : ℝ)..(2 * Real.pi),
          4 * (dotProduct (qTwist qA α) (qTwist qB β)) ^ 2 =
      1 + dotProduct (qRotZ qA) (qRotZ qB) := by
  have hinner : ∀ α : ℝ,
      ∫ β in (0 : ℝ)..(2 * Real.pi), 4 * (dotProduct (qTwist qA α) (qTwist qB β)) ^ 2 =
        4 * Real.pi * ((dotProduct (qTwist qA α) qB) ^ 2 +
          (dotProduct (qTwist qA α) (qMul qB qK)) ^ 2) := by
    intro α
    rw [intervalIntegral.integral_const_mul]
    have hdot : ∀ β : ℝ, dotProduct (qTwist qA α) (qTwist qB β) =
        dotProduct (qTwist qA α) qB * Real.cos (β / 2) +
        dotProduct (qTwist qA α) (qMul qB qK) * Real.sin (β / 2) := by
      intro β
      rw [qTwist_eq_linear qB β, dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [hdot]
    rw [integral_half_angle_linear_sq]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul]
  have hdot1 : ∀ α : ℝ, dotProduct (qTwist qA α) qB =
      dotProduct qA qB * Real.cos (α / 2) + dotProduct (qMul qA qK) qB * Real.sin (α / 2) := by
    intro α
    rw [qTwist_eq_linear qA α, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul]
    ring
  have hdot2 : ∀ α : ℝ, dotProduct (qTwist qA α) (qMul qB qK) =
      dotProduct qA (qMul qB qK) * Real.cos (α / 2) +
      dotProduct (qMul qA qK) (qMul qB qK) * Real.sin (α / 2) := by
    intro α
    rw [qTwist_eq_linear qA α, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [hdot1, hdot2]
  have hi1 : IntervalIntegrable
      (fun α => (dotProduct qA qB * Real.cos (α / 2) + dotProduct (qMul qA qK) qB * Real.sin (α / 2)) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((((Real.continuous_cos.comp (continuous_id.div_const 2)).const_mul _).add
      ((Real.continuous_sin.comp (continuous_id.div_const 2)).const_mul _)).pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun α => (dotProduct qA (qMul qB qK) * Real.cos (α / 2) +
        dotProduct (qMul qA qK) (qMul qB qK) * Real.sin (α / 2)) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((((Real.continuous_cos.comp (continuous_id.div_const 2)).const_mul _).add
      ((Real.continuous_sin.comp (continuous_id.div_const 2)).const_mul _)).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, integral_half_angle_linear_sq,
    integral_half_angle_linear_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsum := so3_twist_average_two_point qA qB hA hB
  field_simp [hpi]
  linarith

end ThreeDSpinTwist

-- ============================================================================
-- Part 4: Sharp-readout rigidity on the circle taboo source (E(x, x) = 1)
-- ============================================================================

section SharpReadoutRigidity

/-- **Sharp-readout rigidity on the circle taboo source:**
Let `K u v = 1 + cos(θ u - θ v)` and let `p, q : σ → ℝ` be non-negative readout weights
(`M(x, +)` and `M(x, -)`) at a setting `x`. Then
`⟨p + q, K (p + q)⟩ - ⟨p - q, K (p - q)⟩ = 4 ∑ u, ∑ v, p u * q v * (1 + cos(θ u - θ v))`.
Consequently, whenever `E(x, x) = 1` (i.e. `⟨p - q, K (p - q)⟩ = ⟨p + q, K (p + q)⟩`, which is
forced for every CHSH setting at `S = 2√2` and for every angle of the exact cosine table) and both
outcomes have nonzero weight (`∃ u₀, 0 < p u₀` and `∃ v₀, 0 < q v₀`), **every `u ∈ supp(p)` has
the exact same unit direction `(cos(θ u), sin(θ u)) = -(cos(θ v₀), sin(θ v₀))`** and **every
`v ∈ supp(q)` has the exact antipodal direction `(cos(θ v), sin(θ v)) = -(cos(θ u₀), sin(θ u₀))`**.
Thus no smearing is possible at `V = 1` / `S = 2√2`: every readout must be a single sharp direction
and its antipode. -/
theorem circle_sharp_readout_rigidity {σ : Type*} [Fintype σ]
    (θ : σ → ℝ) (p q : σ → ℝ) (hp : ∀ u, 0 ≤ p u) (hq : ∀ u, 0 ≤ q u)
    (hp_pos : ∃ u₀ : σ, 0 < p u₀) (hq_pos : ∃ v₀ : σ, 0 < q v₀)
    (hself : ∑ u : σ, ∑ v : σ, (p u - q u) * (1 + Real.cos (θ u - θ v)) * (p v - q v) =
             ∑ u : σ, ∑ v : σ, (p u + q u) * (1 + Real.cos (θ u - θ v)) * (p v + q v)) :
    (∀ u₁ u₂ : σ, 0 < p u₁ → 0 < p u₂ →
      Real.cos (θ u₁) = Real.cos (θ u₂) ∧ Real.sin (θ u₁) = Real.sin (θ u₂)) ∧
    (∀ u v : σ, 0 < p u → 0 < q v →
      Real.cos (θ u) = -Real.cos (θ v) ∧ Real.sin (θ u) = -Real.sin (θ v)) := by
  have hdiff : 4 * ∑ u : σ, ∑ v : σ, p u * q v * (1 + Real.cos (θ u - θ v)) = 0 := by
    have hident :
        ∑ u : σ, ∑ v : σ, (p u + q u) * (1 + Real.cos (θ u - θ v)) * (p v + q v) -
        ∑ u : σ, ∑ v : σ, (p u - q u) * (1 + Real.cos (θ u - θ v)) * (p v - q v) =
        4 * ∑ u : σ, ∑ v : σ, p u * q v * (1 + Real.cos (θ u - θ v)) := by
      have hsym : ∑ u : σ, ∑ v : σ, q u * p v * (1 + Real.cos (θ u - θ v)) =
          ∑ u : σ, ∑ v : σ, p u * q v * (1 + Real.cos (θ u - θ v)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _
        have hcos : Real.cos (θ v - θ u) = Real.cos (θ u - θ v) := by
          rw [← Real.cos_neg]; congr 1; ring
        rw [hcos]; ring
      have hcomb :
          ∑ u : σ, ∑ v : σ, (p u + q u) * (1 + Real.cos (θ u - θ v)) * (p v + q v) -
          ∑ u : σ, ∑ v : σ, (p u - q u) * (1 + Real.cos (θ u - θ v)) * (p v - q v) =
          2 * ∑ u : σ, ∑ v : σ, p u * q v * (1 + Real.cos (θ u - θ v)) +
          2 * ∑ u : σ, ∑ v : σ, q u * p v * (1 + Real.cos (θ u - θ v)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro v _
        ring
      rw [hcomb, hsym]; ring
    linarith
  have hsum0 : ∑ u : σ, ∑ v : σ, p u * q v * (1 + Real.cos (θ u - θ v)) = 0 := by linarith
  have hterm_nn : ∀ u v : σ, 0 ≤ p u * q v * (1 + Real.cos (θ u - θ v)) := fun u v =>
    mul_nonneg (mul_nonneg (hp u) (hq v)) (by linarith [Real.neg_one_le_cos (θ u - θ v)])
  have hantipode : ∀ u v : σ, 0 < p u → 0 < q v →
      Real.cos (θ u) = -Real.cos (θ v) ∧ Real.sin (θ u) = -Real.sin (θ v) := by
    intro u v hpu hqv
    have hu0 : ∑ w : σ, p u * q w * (1 + Real.cos (θ u - θ w)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
        Finset.sum_nonneg fun z _ => hterm_nn w z).mp hsum0 u (Finset.mem_univ u)
    have huv0 : p u * q v * (1 + Real.cos (θ u - θ v)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hterm_nn u w).mp hu0 v (Finset.mem_univ v)
    have hcos_neg1 : Real.cos (θ u - θ v) = -1 := by
      have hpq_pos : 0 < p u * q v := mul_pos hpu hqv
      have h1 : 1 + Real.cos (θ u - θ v) = 0 := (mul_eq_zero.mp huv0).resolve_left hpq_pos.ne'
      linarith
    have hsq_sum : (Real.cos (θ u) + Real.cos (θ v)) ^ 2 + (Real.sin (θ u) + Real.sin (θ v)) ^ 2 = 0 := by
      have hc := Real.cos_sub (θ u) (θ v)
      have h1 := Real.sin_sq_add_cos_sq (θ u)
      have h2 := Real.sin_sq_add_cos_sq (θ v)
      nlinarith
    have hc0 : Real.cos (θ u) + Real.cos (θ v) = 0 := by
      have : (Real.cos (θ u) + Real.cos (θ v)) ^ 2 = 0 := by nlinarith [sq_nonneg (Real.sin (θ u) + Real.sin (θ v))]
      exact sq_eq_zero_iff.mp this
    have hs0 : Real.sin (θ u) + Real.sin (θ v) = 0 := by
      have : (Real.sin (θ u) + Real.sin (θ v)) ^ 2 = 0 := by nlinarith [sq_nonneg (Real.cos (θ u) + Real.cos (θ v))]
      exact sq_eq_zero_iff.mp this
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, hantipode⟩
  intro u₁ u₂ hu₁ hu₂
  rcases hq_pos with ⟨v₀, hv₀⟩
  obtain ⟨hc1, hs1⟩ := hantipode u₁ v₀ hu₁ hv₀
  obtain ⟨hc2, hs2⟩ := hantipode u₂ v₀ hu₂ hv₀
  exact ⟨by linarith, by linarith⟩

end SharpReadoutRigidity

end CorrelationBudget
