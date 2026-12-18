import BellCeilings.T6ArithmeticNoGo
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# T6 No-Go: No Finite Order, No Finite-Order Dilation

Extends `T6ArithmeticNoGo.lean` from same-dimension similarity to ancillas and dilations.

1. `trace_isIntegral_of_pow_eq_one`: if `A ^ m = 1` (`m ≥ 1`) for a complex matrix, every root of its
   characteristic polynomial is an `m`-th root of unity, so `Tr A` (their sum) is an algebraic integer.
2. `t6_no_finite_order`: for rational `c ∈ (-1, 1) \ {0}` and `N ≥ 2`, no power `W^m` (`m ≥ 1`) of the
   brickwork matrix is the identity. If it were, `Tr W = T₁` and `Tr W² = T₂` would be rational
   algebraic integers, hence integers, contradicting `t6_rational_open_interval_nogo`. This also rules
   out `W^m = -1` (then `W^(2m) = 1`).
3. `pow_eq_one_of_isometric_intertwining`: if `P V = V W` for an isometry `V` (`Vᴴ V = 1`) and
   `P ^ m = 1`, then `W ^ m = 1`. So `W` is never the restriction of a finite-order matrix `P` of any
   size to an isometrically embedded invariant subspace.
4. `t6_no_finite_order_dilation`: combining 2 and 3, no finite-order `P` on any number of ancilla
   dimensions (in particular no permutation or signed-permutation matrix, which all have finite
   order) restricts to `W`. This covers idle ancillas (`P = W ⊕ Q`) and exact dilations.

On paper (not formalized): a compression `Vᴴ P V` of a unitary `P` that is itself unitary forces
the range of `V` to be `P`-invariant, so non-invariant compressions cannot reproduce the dynamics.
-/

namespace BellCeilings.T6

open Polynomial
open scoped Matrix

/-- If `A ^ m = 1` with `m ≥ 1`, the trace of `A` is an algebraic integer. -/
theorem trace_isIntegral_of_pow_eq_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℂ) {m : ℕ} (hm : 0 < m) (hA : A ^ m = 1) : IsIntegral ℤ (Matrix.trace A) := by
  rw [Matrix.trace_eq_sum_roots_charpoly]
  refine IsIntegral.multiset_sum fun r hr => ?_
  have hroot : (Matrix.charpoly A).IsRoot r := isRoot_of_mem_roots hr
  have hspec : r ∈ spectrum ℂ A := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot
  have hpow : r ^ m ∈ spectrum ℂ (A ^ m) := spectrum.pow_image_subset A m ⟨r, hspec, rfl⟩
  rw [hA, spectrum.one_eq] at hpow
  have hr1 : r ^ m = 1 := hpow
  exact IsIntegral.of_pow hm (by rw [hr1]; exact isIntegral_one)

/-- A rational number that is an algebraic integer in `ℂ` is an integer. -/
theorem int_of_rat_isIntegral (q : ℚ) (h : IsIntegral ℤ (q : ℂ)) : ∃ z : ℤ, q = z := by
  have hq : IsIntegral ℤ q := isIntegral_ratCast_iff.mp h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  exact ⟨z, by simpa using hz.symm⟩

/-- **No finite order.** For `N ≥ 2` and rational `c ∈ (-1, 1) \ {0}` with `c² + s² = 1`, no power
`W^m` (`m ≥ 1`) of the complex brickwork matrix is the identity. -/
theorem t6_no_finite_order (N : ℕ) (hN : 2 ≤ N) (c : ℚ) (s : ℂ)
    (hc_lo : -1 < c) (hc_hi : c < 1) (hc_ne : c ≠ 0)
    (hcs : (c : ℂ) ^ 2 + s ^ 2 = 1) (m : ℕ) (hm : 0 < m) :
    (W N (c : ℂ) s) ^ m ≠ 1 := by
  intro hWm
  have h1 := trace_isIntegral_of_pow_eq_one (W N (c : ℂ) s) hm hWm
  have hsq : (W N (c : ℂ) s * W N (c : ℂ) s) ^ m = 1 := by
    rw [← sq, ← pow_mul, mul_comm, pow_mul, hWm, one_pow]
  have h2 := trace_isIntegral_of_pow_eq_one (W N (c : ℂ) s * W N (c : ℂ) s) hm hsq
  rw [t6_trace_W N hN] at h1
  rw [t6_trace_W_sq N hN _ _ hcs] at h2
  obtain ⟨m₁, hm₁⟩ := int_of_rat_isIntegral (T₁ N c) (by
    rwa [show ((T₁ N c : ℚ) : ℂ) = T₁ N (c : ℂ) by simp [T₁]])
  obtain ⟨m₂, hm₂⟩ := int_of_rat_isIntegral (T₂ N c) (by
    rwa [show ((T₂ N c : ℚ) : ℂ) = T₂ N (c : ℂ) by simp [T₂]])
  exact t6_rational_open_interval_nogo N c hc_ne hc_lo hc_hi ⟨m₁, m₂, hm₁, hm₂⟩

/-- The brickwork layers commute with ring homomorphisms applied entrywise. -/
lemma G_even_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (N : ℕ) (c s : R) :
    (G_even N c s).map f = G_even N (f c) (f s) := by
  ext i j; simp only [G_even, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp

lemma G_odd_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (N : ℕ) (c s : R) :
    (G_odd N c s).map f = G_odd N (f c) (f s) := by
  ext i j; simp only [G_odd, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp

lemma W_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (N : ℕ) (c s : R) :
    (W N c s).map f = W N (f c) (f s) := by
  rw [W, Matrix.map_mul, G_even_map, G_odd_map, W]

/-- **No finite order (real form).** The real orthogonal brickwork matrix has no power equal to `1`. -/
theorem t6_no_finite_order_real (N : ℕ) (hN : 2 ≤ N) (c : ℚ) (s : ℝ)
    (hc_lo : -1 < c) (hc_hi : c < 1) (hc_ne : c ≠ 0)
    (hcs : (c : ℝ) ^ 2 + s ^ 2 = 1) (m : ℕ) (hm : 0 < m) :
    (W N (c : ℝ) s) ^ m ≠ 1 := by
  intro hWm
  have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  apply t6_no_finite_order N hN c (s : ℂ) hc_lo hc_hi hc_ne hcsC m hm
  have hmap : W N (c : ℂ) (s : ℂ) = (W N (c : ℝ) s).map Complex.ofRealHom := by
    rw [W_map]; simp
  rw [hmap, ← Complex.ofRealHom.mapMatrix_apply, ← map_pow, hWm, map_one]

/-- **Dilation lemma.** If `P V = V W` with `Vᴴ V = 1` (the range of the isometry `V` is
`P`-invariant and `P` acts there as `W`) and `P ^ m = 1`, then `W ^ m = 1`. -/
theorem pow_eq_one_of_isometric_intertwining {k n : Type*} [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (P : Matrix k k ℂ) (V : Matrix k n ℂ) (Wm : Matrix n n ℂ)
    (hV : Vᴴ * V = 1) (hPV : P * V = V * Wm) (m : ℕ) (hP : P ^ m = 1) : Wm ^ m = 1 := by
  have key : ∀ j : ℕ, P ^ j * V = V * Wm ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, hPV, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have hVW : V = V * Wm ^ m := by simpa [hP] using key m
  calc Wm ^ m = (Vᴴ * V) * Wm ^ m := by rw [hV, Matrix.one_mul]
    _ = Vᴴ * (V * Wm ^ m) := Matrix.mul_assoc _ _ _
    _ = Vᴴ * V := by rw [← hVW]
    _ = 1 := hV

/-- **No finite-order dilation.** For `N ≥ 2` and rational `c ∈ (-1, 1) \ {0}`, there is no matrix
`P` of finite order on any number of dimensions (in particular no permutation or signed-permutation
matrix with ancillas) and isometry `V` with `P V = V W`: `W` is not the restriction of a finite-order
map to an invariant subspace. -/
theorem t6_no_finite_order_dilation (N : ℕ) (hN : 2 ≤ N) (c : ℚ) (s : ℂ)
    (hc_lo : -1 < c) (hc_hi : c < 1) (hc_ne : c ≠ 0) (hcs : (c : ℂ) ^ 2 + s ^ 2 = 1)
    {k : Type*} [Fintype k] [DecidableEq k] (P : Matrix k k ℂ) (V : Matrix k (Fin (N + 1)) ℂ)
    (hV : Vᴴ * V = 1) (hPV : P * V = V * W N (c : ℂ) s) (m : ℕ) (hm : 0 < m) : P ^ m ≠ 1 :=
  fun hP => t6_no_finite_order N hN c s hc_lo hc_hi hc_ne hcs m hm
    (pow_eq_one_of_isometric_intertwining P V _ hV hPV m hP)

/-- **Dilation lemma with a global phase.** If `P V = V W` with `Vᴴ V = 1` and `P ^ m = λ • 1`,
then `W ^ m = λ • 1`. -/
theorem pow_eq_smul_one_of_isometric_intertwining {k n : Type*} [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (P : Matrix k k ℂ) (V : Matrix k n ℂ) (Wm : Matrix n n ℂ)
    (hV : Vᴴ * V = 1) (hPV : P * V = V * Wm) (m : ℕ) (lam : ℂ) (hP : P ^ m = lam • 1) :
    Wm ^ m = lam • 1 := by
  have key : ∀ j : ℕ, P ^ j * V = V * Wm ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, hPV, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have hVW : V * Wm ^ m = lam • V := by rw [← key m, hP, Matrix.smul_mul, Matrix.one_mul]
  calc Wm ^ m = (Vᴴ * V) * Wm ^ m := by rw [hV, Matrix.one_mul]
    _ = Vᴴ * (V * Wm ^ m) := Matrix.mul_assoc _ _ _
    _ = lam • (Vᴴ * V) := by rw [hVW, Matrix.mul_smul]
    _ = lam • 1 := by rw [hV]

/-- **No finite order up to a global phase.** For `N ≥ 2`, rational `c ∈ (-1, 1) \ {0}` and real `s`
with `c² + s² = 1`, no power `W^m` (`m ≥ 1`) equals `λ • 1` with `‖λ‖ = 1`. The entries of `W` are
real, so `λ` would be real, hence `±1`, and then `W^(2m) = 1`. This covers `W` similar to `e^{iα} P`
for a (signed) permutation `P` and any phase `α`. -/
theorem t6_no_phase_finite_order (N : ℕ) (hN : 2 ≤ N) (c : ℚ) (s : ℝ)
    (hc_lo : -1 < c) (hc_hi : c < 1) (hc_ne : c ≠ 0)
    (hcs : (c : ℝ) ^ 2 + s ^ 2 = 1) (m : ℕ) (hm : 0 < m) (lam : ℂ) (hlam : ‖lam‖ = 1) :
    (W N (c : ℂ) (s : ℂ)) ^ m ≠ lam • 1 := by
  intro hWm
  have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hmap : W N (c : ℂ) (s : ℂ) = (W N (c : ℝ) s).map Complex.ofRealHom := by
    rw [W_map]; simp
  have hpow : (W N (c : ℂ) (s : ℂ)) ^ m = ((W N (c : ℝ) s) ^ m).map Complex.ofRealHom := by
    rw [hmap, ← Complex.ofRealHom.mapMatrix_apply, ← Complex.ofRealHom.mapMatrix_apply, map_pow]
  have h00 := congrFun (congrFun hWm 0) 0
  rw [hpow, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  set r : ℝ := ((W N (c : ℝ) s) ^ m) 0 0
  have hlam_r : lam = (r : ℂ) := h00.symm
  have hr : r ^ 2 = 1 := by
    have h1 : |r| = 1 := by
      have h := hlam; rw [hlam_r, Complex.norm_real, Real.norm_eq_abs] at h; exact h
    have h2 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
    rw [h2, h1, one_pow]
  apply t6_no_finite_order N hN c (s : ℂ) hc_lo hc_hi hc_ne hcsC (m * 2) (by omega)
  rw [pow_mul, hWm, smul_pow, one_pow, hlam_r, ← Complex.ofReal_pow, hr, Complex.ofReal_one, one_smul]

/-- **No phase-finite-order dilation.** No matrix `P` on any number of dimensions with `P ^ m = λ • 1`,
`‖λ‖ = 1` (for example `e^{iα}` times a permutation or signed permutation with ancillas, any `α`)
restricts to the real T6 matrix `W` on an isometrically embedded invariant subspace. -/
theorem t6_no_phase_dilation (N : ℕ) (hN : 2 ≤ N) (c : ℚ) (s : ℝ)
    (hc_lo : -1 < c) (hc_hi : c < 1) (hc_ne : c ≠ 0) (hcs : (c : ℝ) ^ 2 + s ^ 2 = 1)
    {k : Type*} [Fintype k] [DecidableEq k] (P : Matrix k k ℂ) (V : Matrix k (Fin (N + 1)) ℂ)
    (hV : Vᴴ * V = 1) (hPV : P * V = V * W N (c : ℂ) (s : ℂ)) (m : ℕ) (hm : 0 < m)
    (lam : ℂ) (hlam : ‖lam‖ = 1) : P ^ m ≠ lam • 1 :=
  fun hP => t6_no_phase_finite_order N hN c s hc_lo hc_hi hc_ne hcs m hm lam hlam
    (pow_eq_smul_one_of_isometric_intertwining P V _ hV hPV m lam hP)

end BellCeilings.T6
