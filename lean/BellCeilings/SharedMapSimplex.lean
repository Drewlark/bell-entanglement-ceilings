/-
Copyright (c) 2026 Bell Ceilings Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Shared Affine-Map Change of Variables for `N = d + 1` Electrons in `ℝ^d`

For `N = d + 1` identical spin-polarized electrons in a `d`-dimensional harmonic trap
(`N = 3` in `ℝ²`, `N = 4` in `ℝ³`), assign fixed reference-simplex labels
`s : Fin (d + 1) → Fin d → ℝ` forming a centered orthonormal frame:
`∑ i, s i a = 0` and `∑ i, s i a * s i b = δ_{a,b}`.

Under a shared affine map `Λ = (A, b) ∈ ℝ^{d×d} × ℝ^d` carrying labels to positions,
`r_i = A · s_i + b`:

1. **Exact orthogonal change of variables (`sharedMap_inner_eq`, `sharedMap_sum_sq_eq`):**
   `∑ i, ‖A s_i + b‖² = ‖A‖_F² + (d + 1) ‖b‖²`, and the bilinear inner product is preserved
   identically. Because `dim Aff(d) = d(d + 1) = d · N`, independent isotropic electron jitter
   transforms to constant-covariance isotropic noise on `(A, b)`.
2. **Slater / hyperplane determinant factorization (`sharedMap_slater_det_eq`,
   `sharedMap_slater_det_eq_zero_iff`):**
   `det [1 | A s + b] = det [1 | s] · det A`, with `(det [1 | s])² = d + 1 ≠ 0`.
   Thus the `(d + 1)`-electron collinearity (`d = 2`) / coplanarity (`d = 3`) wall is
   identically `det A = 0` ("the map never squashes space flat").
3. **Explicit regular simplex frames (`simplex2_isOrthonormalSimplex`,
   `simplex3_isOrthonormalSimplex`):** regular triangle in `ℝ²` and rational regular
   tetrahedron `±1/2` in `ℝ³`.
4. **Harmonicity, Euler homogeneity, and exact quantum ground-state energy
   (`det_second_partial_eq_zero`, `det_euler_homog`, `sharedMap_groundState_eigenvalue`):**
   Because `det A` is affine-linear in every matrix entry `A p q`, `Δ_A (det A) = 0` and
   `∑ p q, A p q · ∂_{p,q}(det A) = d · det A`. Hence
   `Ψ(A, b) = (det A) · exp(-½ ‖A‖_F² - ½(d + 1) ‖b‖²)` is an exact eigenfunction of the
   harmonic-oscillator Hamiltonian in `(A, b)` coordinates with energy `d(d + 3) / 2`
   (`E = 5` for `d = 2, N = 3`; `E = 9` for `d = 3, N = 4`).

As noted in `notes/NOTE_reflection_positivity.md`, this construction is an exact orthogonal
change of variables specific to `N = d + 1`, where `dim Aff(d) = d N`.
-/

namespace SharedMapSimplex

open Matrix Finset Real

/-- A centered orthonormal-frame simplex of `d + 1` reference labels in `ℝ^d`:
`∑ i, s i a = 0` and `∑ i, s i a * s i b = δ_{a,b}`. -/
structure IsOrthonormalSimplex {d : ℕ} (s : Fin (d + 1) → Fin d → ℝ) : Prop where
  centered : ∀ a : Fin d, ∑ i : Fin (d + 1), s i a = 0
  frame : ∀ a b : Fin d, ∑ i : Fin (d + 1), s i a * s i b = if a = b then 1 else 0

/-- Electron positions produced by applying the shared affine map `(A, b)` to fixed labels `s`. -/
def sharedMapPos {d : ℕ} (s : Fin (d + 1) → Fin d → ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (i : Fin (d + 1)) (a : Fin d) : ℝ :=
  (∑ c : Fin d, A a c * s i c) + b a

/-- Exact bilinear inner-product isometry: under centered orthonormal-frame simplex labels,
the map `(A, √(d+1)·b) ↦ (A s_i + b)_{i}` is an orthogonal linear isometry `ℝ^{d(d+1)} → ℝ^{d(d+1)}`.
In particular, independent isotropic noise on the `d + 1` electrons is equivalent to
constant-covariance isotropic noise on `(A, b)`. -/
theorem sharedMap_inner_eq {d : ℕ} {s : Fin (d + 1) → Fin d → ℝ}
    (hs : IsOrthonormalSimplex s)
    (A₁ A₂ : Matrix (Fin d) (Fin d) ℝ) (b₁ b₂ : Fin d → ℝ) :
    ∑ i : Fin (d + 1), ∑ a : Fin d,
        sharedMapPos s A₁ b₁ i a * sharedMapPos s A₂ b₂ i a
      = (∑ a : Fin d, ∑ c : Fin d, A₁ a c * A₂ a c)
        + ((d + 1 : ℕ) : ℝ) * ∑ a : Fin d, b₁ a * b₂ a := by
  rw [Finset.sum_comm]
  have hcoord : ∀ a : Fin d,
      ∑ i : Fin (d + 1), sharedMapPos s A₁ b₁ i a * sharedMapPos s A₂ b₂ i a
        = (∑ c : Fin d, A₁ a c * A₂ a c) + ((d + 1 : ℕ) : ℝ) * (b₁ a * b₂ a) := by
    intro a
    unfold sharedMapPos
    have hexp : ∀ i : Fin (d + 1),
        ((∑ c : Fin d, A₁ a c * s i c) + b₁ a) * ((∑ c : Fin d, A₂ a c * s i c) + b₂ a)
          = (∑ c : Fin d, ∑ c' : Fin d, A₁ a c * A₂ a c' * (s i c * s i c'))
            + (∑ c : Fin d, A₁ a c * b₂ a * s i c)
            + (∑ c : Fin d, b₁ a * A₂ a c * s i c)
            + b₁ a * b₂ a := by
      intro i
      rw [add_mul, mul_add, mul_add, Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      have h1 : ∑ c : Fin d, ∑ c' : Fin d, A₁ a c * s i c * (A₂ a c' * s i c')
          = ∑ c : Fin d, ∑ c' : Fin d, A₁ a c * A₂ a c' * (s i c * s i c') := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by ring
      have h2 : ∑ c : Fin d, A₁ a c * s i c * b₂ a = ∑ c : Fin d, A₁ a c * b₂ a * s i c := by
        refine Finset.sum_congr rfl fun c _ => by ring
      have h3 : ∑ c : Fin d, b₁ a * (A₂ a c * s i c) = ∑ c : Fin d, b₁ a * A₂ a c * s i c := by
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [h1, h2, h3]
      ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have ht1 : ∑ i : Fin (d + 1), ∑ c : Fin d, ∑ c' : Fin d, A₁ a c * A₂ a c' * (s i c * s i c')
        = ∑ c : Fin d, A₁ a c * A₂ a c := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      have : ∀ c' : Fin d,
          ∑ i : Fin (d + 1), A₁ a c * A₂ a c' * (s i c * s i c')
            = if c = c' then A₁ a c * A₂ a c' else 0 := by
        intro c'
        rw [← Finset.mul_sum, hs.frame c c']
        split_ifs <;> ring
      simp_rw [this]
      simp
    have ht2 : ∑ i : Fin (d + 1), ∑ c : Fin d, A₁ a c * b₂ a * s i c = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [← Finset.mul_sum, hs.centered c, mul_zero]
    have ht3 : ∑ i : Fin (d + 1), ∑ c : Fin d, b₁ a * A₂ a c * s i c = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [← Finset.mul_sum, hs.centered c, mul_zero]
    have ht4 : ∑ _i : Fin (d + 1), b₁ a * b₂ a = ((d + 1 : ℕ) : ℝ) * (b₁ a * b₂ a) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [ht1, ht2, ht3, ht4]
    ring
  simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Exact harmonic-potential isometry: `∑_i ‖A s_i + b‖² = ‖A‖_F² + (d + 1) ‖b‖²`. -/
theorem sharedMap_sum_sq_eq {d : ℕ} {s : Fin (d + 1) → Fin d → ℝ}
    (hs : IsOrthonormalSimplex s)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    ∑ i : Fin (d + 1), ∑ a : Fin d, (sharedMapPos s A b i a) ^ 2
      = (∑ a : Fin d, ∑ c : Fin d, (A a c) ^ 2)
        + ((d + 1 : ℕ) : ℝ) * ∑ a : Fin d, (b a) ^ 2 := by
  simpa [sq] using sharedMap_inner_eq hs A A b b

/-- The `(d + 1) × (d + 1)` augmented coordinate matrix `[1 | r]`, whose determinant is the
Slater / hyperplane (collinearity in 2D, coplanarity in 3D) determinant. -/
def augMatrix {d : ℕ} (r : Fin (d + 1) → Fin d → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun i j => Fin.cases (1 : ℝ) (fun a => r i a) j

/-- The `(d + 1) × (d + 1)` block matrix `[[1, bᵀ], [0, Aᵀ]]` representing the affine map `(A, b)`
acting on `[1 | s]` from the right. -/
def affBlock {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun i j =>
    Fin.cases
      (Fin.cases (1 : ℝ) (fun a => b a) j)
      (fun c => Fin.cases (0 : ℝ) (fun a => A a c) j)
      i

lemma augMatrix_mul_affBlock {d : ℕ} (s : Fin (d + 1) → Fin d → ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    augMatrix s * affBlock A b = augMatrix (sharedMapPos s A b) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases j using Fin.cases with
  | zero =>
    simp [augMatrix, affBlock]
  | succ a =>
    simp [augMatrix, affBlock, sharedMapPos, add_comm, mul_comm]

lemma det_affBlock {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    (affBlock A b).det = A.det := by
  rw [Matrix.det_succ_column_zero]
  rw [Fin.sum_univ_succ]
  have hrest : ∑ i : Fin d, (-1 : ℝ) ^ (i.succ : ℕ) * affBlock A b i.succ 0 *
      ((affBlock A b).submatrix i.succ.succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [affBlock]
  rw [hrest, add_zero]
  have hsub : (affBlock A b).submatrix (0 : Fin (d + 1)).succAbove Fin.succ = Aᵀ := by
    ext c a
    simp [affBlock, Matrix.transpose_apply]
  rw [hsub, Matrix.det_transpose]
  simp [affBlock]

/-- **Slater / collinearity-coplanarity determinant factorization:**
`det [1 | A s + b] = det [1 | s] · det A`. -/
theorem sharedMap_slater_det_eq {d : ℕ} (s : Fin (d + 1) → Fin d → ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    (augMatrix (sharedMapPos s A b)).det = (augMatrix s).det * A.det := by
  rw [← augMatrix_mul_affBlock, Matrix.det_mul, det_affBlock]

/-- For an orthonormal-frame simplex `s`, `[1 | s]ᵀ [1 | s] = diag(d + 1, 1, …, 1)`,
so `(det [1 | s])² = d + 1 ≠ 0`. -/
theorem orthonormalSimplex_det_sq {d : ℕ} {s : Fin (d + 1) → Fin d → ℝ}
    (hs : IsOrthonormalSimplex s) :
    ((augMatrix s).det) ^ 2 = (d + 1 : ℝ) := by
  have hmul : (augMatrix s)ᵀ * augMatrix s
      = Matrix.diagonal (Fin.cases ((d + 1 : ℕ) : ℝ) (fun _ : Fin d => (1 : ℝ))) := by
    ext j k
    rw [Matrix.mul_apply]
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero =>
        simp [augMatrix, Matrix.diagonal, Finset.sum_const, nsmul_eq_mul]
      | succ b =>
        simp [augMatrix, Matrix.diagonal, hs.centered b, (Fin.succ_ne_zero b).symm]
    | succ a =>
      cases k using Fin.cases with
      | zero =>
        simp [augMatrix, Matrix.diagonal, hs.centered a, Fin.succ_ne_zero a]
      | succ b =>
        simp [augMatrix, Matrix.diagonal, hs.frame a b]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_succ] at hdet
  simpa [sq, Nat.cast_add, Nat.cast_one] using hdet

theorem orthonormalSimplex_det_ne_zero {d : ℕ} {s : Fin (d + 1) → Fin d → ℝ}
    (hs : IsOrthonormalSimplex s) :
    (augMatrix s).det ≠ 0 := by
  intro h0
  have hsq := orthonormalSimplex_det_sq hs
  rw [h0] at hsq
  linarith [Nat.cast_nonneg (α := ℝ) d]

/-- The `(d + 1)`-electron hyperplane wall (`det [1 | r] = 0`) is identically `det A = 0`. -/
theorem sharedMap_slater_det_eq_zero_iff {d : ℕ} {s : Fin (d + 1) → Fin d → ℝ}
    (hs : IsOrthonormalSimplex s)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    (augMatrix (sharedMapPos s A b)).det = 0 ↔ A.det = 0 := by
  rw [sharedMap_slater_det_eq, mul_eq_zero]
  simp [orthonormalSimplex_det_ne_zero hs]

/-! ### Explicit regular simplex frames in `d = 2` (`N = 3`) and `d = 3` (`N = 4`) -/

/-- Centered orthonormal-frame regular triangle in `ℝ²` (`N = 3` electrons). -/
noncomputable def simplex2 : Fin 3 → Fin 2 → ℝ
  | 0, 0 => Real.sqrt 2 / Real.sqrt 3
  | 0, 1 => 0
  | 1, 0 => -(1 / Real.sqrt 6)
  | 1, 1 => 1 / Real.sqrt 2
  | 2, 0 => -(1 / Real.sqrt 6)
  | 2, 1 => -(1 / Real.sqrt 2)

theorem simplex2_isOrthonormalSimplex : IsOrthonormalSimplex simplex2 where
  centered a := by
    fin_cases a
    · rw [Fin.sum_univ_three]
      simp only [simplex2]
      have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      have h3 : Real.sqrt 3 ≠ 0 := by positivity
      rw [h6]
      field_simp
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · rw [Fin.sum_univ_three]
      simp only [simplex2]
      ring
  frame a b := by
    fin_cases a <;> fin_cases b
    · rw [Fin.sum_univ_three]
      simp only [simplex2, ↓reduceIte]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have h3ne : Real.sqrt 3 ≠ 0 := by positivity
      have h6ne : Real.sqrt 6 ≠ 0 := by positivity
      field_simp
      nlinarith
    · rw [Fin.sum_univ_three]
      simp [simplex2]
    · rw [Fin.sum_univ_three]
      simp [simplex2]
    · rw [Fin.sum_univ_three]
      simp only [simplex2, ↓reduceIte]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
      linarith

/-- Centered orthonormal-frame regular tetrahedron in `ℝ³` (`N = 4` electrons, pure rationals `±1/2`). -/
noncomputable def simplex3 : Fin 4 → Fin 3 → ℝ
  | 0, 0 => 1 / 2
  | 0, 1 => 1 / 2
  | 0, 2 => 1 / 2
  | 1, 0 => 1 / 2
  | 1, 1 => -(1 / 2)
  | 1, 2 => -(1 / 2)
  | 2, 0 => -(1 / 2)
  | 2, 1 => 1 / 2
  | 2, 2 => -(1 / 2)
  | 3, 0 => -(1 / 2)
  | 3, 1 => -(1 / 2)
  | 3, 2 => 1 / 2

theorem simplex3_isOrthonormalSimplex : IsOrthonormalSimplex simplex3 where
  centered a := by
    fin_cases a <;> rw [Fin.sum_univ_four] <;> simp only [simplex3] <;> norm_num
  frame a b := by
    fin_cases a <;> fin_cases b <;> rw [Fin.sum_univ_four] <;> simp [simplex3] <;> norm_num

/-! ### Harmonicity of `det A`, Euler homogeneity, and exact ground-state PDE -/

/-- Replace the single `(p, q)` entry of `A` by `t`. -/
def matUpdate {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p q : Fin d) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => if i = p ∧ j = q then t else A i j

/-- The `(p, q)` cofactor of `A` from the Leibniz expansion: sum over permutations sending `q ↦ p`. -/
def detCofactor {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p q : Fin d) : ℝ :=
  ∑ σ : Equiv.Perm (Fin d),
    if σ q = p then
      (Equiv.Perm.sign σ : ℝ) * ∏ j ∈ Finset.univ.erase q, A (σ j) j
    else 0

/-- The `(p, q)` remainder of `det A`: sum over permutations not sending `q ↦ p`. -/
def detRemainder {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p q : Fin d) : ℝ :=
  ∑ σ : Equiv.Perm (Fin d),
    if σ q = p then 0
    else (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin d, A (σ j) j

/-- `t ↦ (matUpdate A p q t).det` is exact affine-linear in `t`: `detCofactor A p q * t + detRemainder A p q`. -/
theorem det_matUpdate_eq_affine {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p q : Fin d) (t : ℝ) :
    (matUpdate A p q t).det = detCofactor A p q * t + detRemainder A p q := by
  rw [Matrix.det_apply]
  unfold detCofactor detRemainder
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : σ q = p
  · simp only [hσ, ↓reduceIte, add_zero]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => matUpdate A p q t (σ j) j) (Finset.mem_univ q)]
    have hq : matUpdate A p q t (σ q) q = t := by simp [matUpdate, hσ]
    have hrest : ∏ j ∈ Finset.univ.erase q, matUpdate A p q t (σ j) j
        = ∏ j ∈ Finset.univ.erase q, A (σ j) j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ q := Finset.ne_of_mem_erase hj
      simp [matUpdate, hne]
    rw [hq, hrest]
    rw [Units.smul_def, zsmul_eq_mul]
    ring
  · simp only [hσ, ↓reduceIte, zero_mul, zero_add]
    have hall : ∏ j : Fin d, matUpdate A p q t (σ j) j = ∏ j : Fin d, A (σ j) j := by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = q
      · subst hj
        simp [matUpdate, hσ]
      · simp [matUpdate, hj]
    rw [hall]
    rw [Units.smul_def, zsmul_eq_mul]

/-- First partial derivative of `det A` with respect to entry `(p, q)` equals its cofactor. -/
theorem det_hasDerivAt_entry {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p q : Fin d) (t : ℝ) :
    HasDerivAt (fun x => (matUpdate A p q x).det) (detCofactor A p q) t := by
  have heq : (fun x => (matUpdate A p q x).det)
      = (fun x => detCofactor A p q * x + detRemainder A p q) :=
    funext (det_matUpdate_eq_affine A p q)
  rw [heq]
  simpa using ((hasDerivAt_id t).const_mul (detCofactor A p q)).add_const (detRemainder A p q)

/-- Every second partial derivative of `det A` vanishes identically, so `Δ_A (det A) = 0`. -/
theorem det_second_partial_eq_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p q : Fin d) (t : ℝ) :
    deriv (fun x => deriv (fun y => (matUpdate A p q y).det) x) t = 0 := by
  have h1 : (fun x => deriv (fun y => (matUpdate A p q y).det) x) = fun _ => detCofactor A p q :=
    funext fun x => (det_hasDerivAt_entry A p q x).deriv
  rw [h1, deriv_const]

/-- Column-wise cofactor expansion: `∑ p, A p q * detCofactor A p q = det A`. -/
theorem det_col_expansion {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (q : Fin d) :
    ∑ p : Fin d, A p q * detCofactor A p q = A.det := by
  unfold detCofactor
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j => A (σ j) j) (Finset.mem_univ q)]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [Units.smul_def, zsmul_eq_mul]
  ring

/-- Euler homogeneity of `det A` of degree `d`: `∑ p q, A p q * ∂_{p,q}(det A) = d * det A`. -/
theorem det_euler_homog {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ∑ p : Fin d, ∑ q : Fin d, A p q * detCofactor A p q = (d : ℝ) * A.det := by
  rw [Finset.sum_comm]
  simp_rw [det_col_expansion, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The exact 1D harmonic-oscillator identity for an affine-times-Gaussian function
`g(t) = (c * t + r) * E * exp(-t² / 2)`:
`-½ g''(t) + ½ t² g(t) = ½ g(t) + c * t * E * exp(-t² / 2)`. -/
lemma oneD_affine_gaussian_schrodinger (c r E t : ℝ) :
    -(1 / 2 : ℝ) * deriv (deriv (fun x => (c * x + r) * E * Real.exp (-(x ^ 2) / 2))) t
      + (1 / 2 : ℝ) * t ^ 2 * ((c * t + r) * E * Real.exp (-(t ^ 2) / 2))
      = (1 / 2 : ℝ) * ((c * t + r) * E * Real.exp (-(t ^ 2) / 2))
        + c * t * E * Real.exp (-(t ^ 2) / 2) := by
  set g : ℝ → ℝ := fun x => (c * x + r) * E * Real.exp (-(x ^ 2) / 2)
  have hg1 : ∀ x : ℝ, HasDerivAt g
      ((c - x * (c * x + r)) * E * Real.exp (-(x ^ 2) / 2)) x := by
    intro x
    have hpoly : HasDerivAt (fun x => (c * x + r) * E) (c * E) x := by
      have := ((hasDerivAt_id x).const_mul c).add_const r
      simpa using this.mul_const E
    have hexp : HasDerivAt (fun x => Real.exp (-(x ^ 2) / 2))
        ((-x) * Real.exp (-(x ^ 2) / 2)) x := by
      have harg : HasDerivAt (fun x => -(x ^ 2) / 2) (-x) x := by
        have := ((hasDerivAt_pow 2 x).neg).div_const 2
        convert this using 1
        ring
      simpa [mul_comm] using harg.exp
    convert hpoly.mul hexp using 1
    ring
  have hderiv1 : deriv g = fun x => (c - x * (c * x + r)) * E * Real.exp (-(x ^ 2) / 2) :=
    funext fun x => (hg1 x).deriv
  have hg2 : HasDerivAt (fun x => (c - x * (c * x + r)) * E * Real.exp (-(x ^ 2) / 2))
      (((t ^ 2 - 1) * (c * t + r) - 2 * c * t) * E * Real.exp (-(t ^ 2) / 2)) t := by
    have hpoly2 : HasDerivAt (fun x => (c - x * (c * x + r)) * E)
        ((-2 * c * t - r) * E) t := by
      have h1 : HasDerivAt (fun x => x * (c * x + r)) (2 * c * t + r) t := by
        have h : (fun x => x * (c * x + r)) = (fun x => c * x ^ 2 + r * x) := by funext x; ring
        rw [h]
        have ha := (hasDerivAt_pow 2 t).const_mul c
        have hb := (hasDerivAt_id' t).const_mul r
        convert ha.add hb using 1
        ring
      have h2 := (hasDerivAt_const t c).sub h1
      convert h2.mul_const E using 1
      ring
    have hexp2 : HasDerivAt (fun x => Real.exp (-(x ^ 2) / 2))
        ((-t) * Real.exp (-(t ^ 2) / 2)) t := by
      have harg : HasDerivAt (fun x => -(x ^ 2) / 2) (-t) t := by
        have := ((hasDerivAt_pow 2 t).neg).div_const 2
        convert this using 1
        ring
      simpa [mul_comm] using harg.exp
    convert hpoly2.mul hexp2 using 1
    ring
  change -(1 / 2 : ℝ) * deriv (deriv g) t + (1 / 2 : ℝ) * t ^ 2 * g t
    = (1 / 2 : ℝ) * g t + c * t * E * Real.exp (-(t ^ 2) / 2)
  rw [hderiv1, hg2.deriv]
  simp only [g]
  ring

/-- The exact 1D Gaussian identity for `h(u) = F * exp(-α u² / 2)` (`α > 0`):
`-1/(2α) h''(u) + (α/2) u² h(u) = ½ h(u)`. -/
lemma oneD_gaussian_schrodinger (F α u : ℝ) (hα : α ≠ 0) :
    -(1 / (2 * α)) * deriv (deriv (fun x => F * Real.exp (-(α * x ^ 2) / 2))) u
      + (α / 2) * u ^ 2 * (F * Real.exp (-(α * u ^ 2) / 2))
      = (1 / 2 : ℝ) * (F * Real.exp (-(α * u ^ 2) / 2)) := by
  set h : ℝ → ℝ := fun x => F * Real.exp (-(α * x ^ 2) / 2)
  have hh1 : ∀ x : ℝ, HasDerivAt h ((-(α * x)) * F * Real.exp (-(α * x ^ 2) / 2)) x := by
    intro x
    have harg : HasDerivAt (fun x => -(α * x ^ 2) / 2) (-(α * x)) x := by
      have := (((hasDerivAt_pow 2 x).const_mul α).neg).div_const 2
      convert this using 1
      ring
    convert (harg.exp).const_mul F using 1
    ring
  have hderiv1 : deriv h = fun x => (-(α * x)) * F * Real.exp (-(α * x ^ 2) / 2) :=
    funext fun x => (hh1 x).deriv
  have hh2 : HasDerivAt (fun x => (-(α * x)) * F * Real.exp (-(α * x ^ 2) / 2))
      ((α ^ 2 * u ^ 2 - α) * F * Real.exp (-(α * u ^ 2) / 2)) u := by
    have hlin : HasDerivAt (fun x => (-(α * x)) * F) ((-α) * F) u := by
      have h : (fun x => (-(α * x)) * F) = (fun x => ((-α) * F) * x) := by funext x; ring
      rw [h]
      simpa using (hasDerivAt_id' u).const_mul ((-α) * F)
    have hexp : HasDerivAt (fun x => Real.exp (-(α * x ^ 2) / 2))
        ((-(α * u)) * Real.exp (-(α * u ^ 2) / 2)) u := by
      have harg : HasDerivAt (fun x => -(α * x ^ 2) / 2) (-(α * u)) u := by
        have := (((hasDerivAt_pow 2 u).const_mul α).neg).div_const 2
        convert this using 1
        ring
      simpa [mul_comm] using harg.exp
    convert hlin.mul hexp using 1
    ring
  change -(1 / (2 * α)) * deriv (deriv h) u + (α / 2) * u ^ 2 * h u = (1 / 2 : ℝ) * h u
  rw [hderiv1, hh2.deriv]
  simp only [h]
  field_simp [hα]
  ring

/-- The ground-state wavefunction in shared affine-map coordinates `(A, b)`:
`Ψ(A, b) = (det A) * exp(-½ ‖A‖_F² - ½(d + 1) ‖b‖²)`. -/
noncomputable def sharedMapGroundState {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) : ℝ :=
  A.det * Real.exp (-(1 / 2 : ℝ) *
    ((∑ a : Fin d, ∑ c : Fin d, (A a c) ^ 2) + ((d + 1 : ℕ) : ℝ) * ∑ a : Fin d, (b a) ^ 2))

/-- The harmonic-oscillator Hamiltonian applied to `f(A, b)` in `(A, b)` coordinates:
`H f = (-½ Δ_A - 1/(2(d+1)) Δ_b + ½ ‖A‖_F² + ½(d+1) ‖b‖²) f`. -/
noncomputable def sharedMapHamiltonian {d : ℕ}
    (f : Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) → ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) : ℝ :=
  (∑ p : Fin d, ∑ q : Fin d,
    (-(1 / 2 : ℝ) * deriv (deriv (fun t => f (matUpdate A p q t) b)) (A p q)
      + (1 / 2 : ℝ) * (A p q) ^ 2 * f A b))
  + (∑ a : Fin d,
    (-(1 / (2 * ((d + 1 : ℕ) : ℝ))) * deriv (deriv (fun u => f A (Function.update b a u))) (b a)
      + (((d + 1 : ℕ) : ℝ) / 2) * (b a) ^ 2 * f A b))

/-- **Exact ground-state eigenvalue theorem for `N = d + 1` electrons in `ℝ^d`:**
Under the shared affine-map orthogonal change of variables,
`Ψ(A, b) = (det A) · exp(-½ ‖A‖_F² - ½(d + 1) ‖b‖²)` satisfies
`H Ψ = (d(d + 3) / 2) · Ψ` identically for every `d : ℕ`. -/
theorem sharedMap_groundState_eigenvalue {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    sharedMapHamiltonian sharedMapGroundState A b
      = ((d : ℝ) * ((d : ℝ) + 3) / 2) * sharedMapGroundState A b := by
  unfold sharedMapHamiltonian
  set expTot : ℝ := Real.exp (-(1 / 2 : ℝ) *
    ((∑ a : Fin d, ∑ c : Fin d, (A a c) ^ 2) + ((d + 1 : ℕ) : ℝ) * ∑ a : Fin d, (b a) ^ 2))
  -- Part 1: Each (p, q) term in A
  have hA_term : ∀ p q : Fin d,
      -(1 / 2 : ℝ) * deriv (deriv (fun t => sharedMapGroundState (matUpdate A p q t) b)) (A p q)
        + (1 / 2 : ℝ) * (A p q) ^ 2 * sharedMapGroundState A b
      = (1 / 2 : ℝ) * sharedMapGroundState A b + A p q * detCofactor A p q * expTot := by
    intro p q
    set S_rest : ℝ := (∑ a : Fin d, ∑ c : Fin d, (A a c) ^ 2) - (A p q) ^ 2
      + ((d + 1 : ℕ) : ℝ) * ∑ a : Fin d, (b a) ^ 2
    set E_pq : ℝ := Real.exp (-(1 / 2 : ℝ) * S_rest)
    have hfun : (fun t => sharedMapGroundState (matUpdate A p q t) b)
        = (fun t => (detCofactor A p q * t + detRemainder A p q) * E_pq * Real.exp (-(t ^ 2) / 2)) := by
      funext t
      unfold sharedMapGroundState
      rw [det_matUpdate_eq_affine]
      have hsum : (∑ a : Fin d, ∑ c : Fin d, (matUpdate A p q t a c) ^ 2)
          = (∑ a : Fin d, ∑ c : Fin d, (A a c) ^ 2) - (A p q) ^ 2 + t ^ 2 := by
        have hinner : ∀ a : Fin d,
            ∑ c : Fin d, (matUpdate A p q t a c) ^ 2
              = (∑ c : Fin d, (A a c) ^ 2) + if a = p then t ^ 2 - (A p q) ^ 2 else 0 := by
          intro a
          by_cases ha : a = p
          · subst ha
            simp only [↓reduceIte]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
                ← Finset.add_sum_erase _ (fun c => (A a c) ^ 2) (Finset.mem_univ q)]
            have hq : matUpdate A a q t a q = t := by simp [matUpdate]
            have hrest : ∑ c ∈ Finset.univ.erase q, (matUpdate A a q t a c) ^ 2
                = ∑ c ∈ Finset.univ.erase q, (A a c) ^ 2 := by
              refine Finset.sum_congr rfl fun c hc => ?_
              have hne : c ≠ q := Finset.ne_of_mem_erase hc
              simp [matUpdate, hne]
            rw [hq, hrest]
            ring
          · simp only [ha, ↓reduceIte, add_zero]
            refine Finset.sum_congr rfl fun c _ => by simp [matUpdate, ha]
        simp_rw [hinner, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hsum]
      have hexp : Real.exp (-(1 / 2 : ℝ) *
            ((∑ a : Fin d, ∑ c : Fin d, (A a c) ^ 2) - (A p q) ^ 2 + t ^ 2
              + ((d + 1 : ℕ) : ℝ) * ∑ a : Fin d, (b a) ^ 2))
          = E_pq * Real.exp (-(t ^ 2) / 2) := by
        rw [← Real.exp_add]
        congr 1
        simp only [S_rest]
        ring
      rw [hexp]
      ring
    have hat : (detCofactor A p q * A p q + detRemainder A p q) * E_pq * Real.exp (-((A p q) ^ 2) / 2)
        = sharedMapGroundState A b := by
      have h0 := congrFun hfun (A p q)
      have hupd : matUpdate A p q (A p q) = A := by
        ext i j
        by_cases h : i = p ∧ j = q
        · simp [matUpdate, h.1, h.2]
        · simp [matUpdate, h]
      rw [hupd] at h0
      exact h0.symm
    have hEexp : E_pq * Real.exp (-((A p q) ^ 2) / 2) = expTot := by
      rw [← Real.exp_add]
      congr 1
      simp only [S_rest]
      ring
    rw [hfun]
    have h1d := oneD_affine_gaussian_schrodinger (detCofactor A p q) (detRemainder A p q) E_pq (A p q)
    rw [hat] at h1d
    rw [h1d]
    have : detCofactor A p q * A p q * E_pq * Real.exp (-((A p q) ^ 2) / 2)
        = A p q * detCofactor A p q * expTot := by
      rw [← hEexp]
      ring
    linarith
  -- Part 2: Each coordinate a in b
  have hb_term : ∀ a : Fin d,
      -(1 / (2 * ((d + 1 : ℕ) : ℝ))) *
          deriv (deriv (fun u => sharedMapGroundState A (Function.update b a u))) (b a)
        + (((d + 1 : ℕ) : ℝ) / 2) * (b a) ^ 2 * sharedMapGroundState A b
      = (1 / 2 : ℝ) * sharedMapGroundState A b := by
    intro a
    set α : ℝ := ((d + 1 : ℕ) : ℝ)
    have hα : α ≠ 0 := by positivity
    set S_b : ℝ := (∑ i : Fin d, ∑ c : Fin d, (A i c) ^ 2)
      + α * ((∑ j : Fin d, (b j) ^ 2) - (b a) ^ 2)
    set F_a : ℝ := A.det * Real.exp (-(1 / 2 : ℝ) * S_b)
    have hfun : (fun u => sharedMapGroundState A (Function.update b a u))
        = (fun u => F_a * Real.exp (-(α * u ^ 2) / 2)) := by
      funext u
      unfold sharedMapGroundState
      have hsum : ∑ j : Fin d, (Function.update b a u j) ^ 2
          = (∑ j : Fin d, (b j) ^ 2) - (b a) ^ 2 + u ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ (fun j => (b j) ^ 2) (Finset.mem_univ a)]
        have ha : Function.update b a u a = u := by simp
        have hrest : ∑ j ∈ Finset.univ.erase a, (Function.update b a u j) ^ 2
            = ∑ j ∈ Finset.univ.erase a, (b j) ^ 2 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ a := Finset.ne_of_mem_erase hj
          simp [Function.update, hne]
        rw [ha, hrest]
        ring
      rw [hsum]
      have hexp : Real.exp (-(1 / 2 : ℝ) *
            ((∑ i : Fin d, ∑ c : Fin d, (A i c) ^ 2)
              + α * ((∑ j : Fin d, (b j) ^ 2) - (b a) ^ 2 + u ^ 2)))
          = Real.exp (-(1 / 2 : ℝ) * S_b) * Real.exp (-(α * u ^ 2) / 2) := by
        rw [← Real.exp_add]
        congr 1
        simp only [S_b]
        ring
      change A.det * Real.exp (-(1 / 2 : ℝ) *
        ((∑ i : Fin d, ∑ c : Fin d, (A i c) ^ 2)
          + α * ((∑ j : Fin d, (b j) ^ 2) - (b a) ^ 2 + u ^ 2))) = _
      rw [hexp]
      simp only [F_a]
      ring
    have hat : F_a * Real.exp (-(α * (b a) ^ 2) / 2) = sharedMapGroundState A b := by
      have h0 := congrFun hfun (b a)
      rw [Function.update_eq_self] at h0
      exact h0.symm
    rw [hfun]
    have h1d := oneD_gaussian_schrodinger F_a α (b a) hα
    rw [hat] at h1d
    exact h1d
  -- Combine Parts 1 and 2 via Euler homogeneity
  simp_rw [hA_term, hb_term]
  have hsumA : ∑ p : Fin d, ∑ q : Fin d,
      ((1 / 2 : ℝ) * sharedMapGroundState A b + A p q * detCofactor A p q * expTot)
      = ((d : ℝ) ^ 2 / 2 + (d : ℝ)) * sharedMapGroundState A b := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul]
    rw [det_euler_homog]
    have hpsi : A.det * expTot = sharedMapGroundState A b := rfl
    calc
      (d : ℝ) * ((d : ℝ) * ((1 / 2 : ℝ) * sharedMapGroundState A b))
          + (d : ℝ) * A.det * expTot
        = (d : ℝ) * ((d : ℝ) * ((1 / 2 : ℝ) * sharedMapGroundState A b))
          + (d : ℝ) * (A.det * expTot) := by ring
      _ = (d : ℝ) * ((d : ℝ) * ((1 / 2 : ℝ) * sharedMapGroundState A b))
          + (d : ℝ) * sharedMapGroundState A b := by rw [hpsi]
      _ = ((d : ℝ) ^ 2 / 2 + (d : ℝ)) * sharedMapGroundState A b := by ring
  have hsumB : ∑ _a : Fin d, (1 / 2 : ℝ) * sharedMapGroundState A b
      = ((d : ℝ) / 2) * sharedMapGroundState A b := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsumA, hsumB]
  ring

/-- Corollary (`d = 2`, `N = 3` electrons in a plane): exact energy `E = 5`. -/
theorem sharedMap_groundState_eigenvalue_2d
    (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) :
    sharedMapHamiltonian sharedMapGroundState A b = 5 * sharedMapGroundState A b := by
  have h := sharedMap_groundState_eigenvalue A b
  norm_num at h
  exact h

/-- Corollary (`d = 3`, `N = 4` electrons in 3D): exact energy `E = 9`. -/
theorem sharedMap_groundState_eigenvalue_3d
    (A : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    sharedMapHamiltonian sharedMapGroundState A b = 9 * sharedMapGroundState A b := by
  have h := sharedMap_groundState_eigenvalue A b
  norm_num at h
  exact h

end SharedMapSimplex
