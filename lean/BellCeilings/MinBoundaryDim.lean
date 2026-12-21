/-
Copyright (c) 2026. Released under the MIT license.

# Minimum boundary dimension for reflection-positive mirror laws at Tsirelson's bound

For a mirror-symmetric reflection-positive all-at-once law `W = M K Mᵀ` on a finite boundary
space `σ` of size `N = Fintype.card σ`, with symmetric, entrywise non-negative, positive
semidefinite crossing kernel `K : σ → σ → ℝ` of **arbitrary rank**, non-negative lab weights
`M_pos, M_neg : Fin 4 → σ → ℝ`, and flat setting frequencies `⟨F x, K F y⟩ = 1` on all 16 pairs:

* `tsirelson_boundary_dim_ge_seven`: reaching exact `S = 2√2` requires `7 ≤ Fintype.card σ`
  (regardless of the rank of `K` and allowing arbitrary marginal biases).
* `tsirelson_boundary_dim_ge_eight_of_unbiased`: if the marginals are unbiased
  (`⟨F x, K G x⟩ = 0`), reaching exact `S = 2√2` requires `8 ≤ Fintype.card σ`.
* `strict_tsirelson_gap_of_le_six`: by rescaling into the compact box `[0, 1]^{N×N} × [0, 1]^{8×N}`,
  for every `N ≤ 6` there exists `δ > 0` such that every flat-`Z` reflection-positive mirror law on
  `Fin N` obeys `S ≤ 2√2 - δ`.
* `strict_tsirelson_gap_unbiased_of_le_seven`: for every `N ≤ 7` there exists `δ > 0` such that
  every unbiased flat-`Z` reflection-positive mirror law on `Fin N` obeys `S ≤ 2√2 - δ`.

The proof works directly with the bilinear form `crossForm K` (requiring no matrix square root,
no spectral theorem, and no trigonometry):
1. CHSH rigidity at `S = 2√2` pins the four difference vectors `G 0, G 1, G 2, G 3` to an
   orthonormal 2D plane (`e₁ = G 1`, `e₂ = G 3`, with `G 0 = (e₁ - e₂)/√2`, `G 2 = (e₁ + e₂)/√2`
   modulo the radical of `K`), placing the eight outcome vectors at the vertices of a regular
   octagon shifted by the marginal bias `(w₁, w₂)`.
2. Non-negativity of `W` restricts `(w₁, w₂)` to the regular octagon `F` of circumradius `√2 - 1 < 1`,
   forcing `1 - r² > 0` and every active boundary state to have strictly positive orthogonal
   coordinate `t_i > 0`.
3. Rescaling to the affine slice `t = 1` sandwiches the active boundary states between the
   regular octagon `P` and its polar dual `P°` (`L m (q_i) ≥ 0` for all `m : Fin 8`).
4. Three one-line identities on `L` show no point of `P°` can satisfy `L a = L b = 0` for
   non-adjacent `a, b : Fin 8`, and classify the extra vanishing pairs `L (k+3) (p_k) = 0` into
   at most two adjacent indices on `Fin 8`, yielding `7 ≤ I.card + U.card ≤ Fintype.card σ`
   (and `8 ≤ I.card + U.card` when no extra pair vanishes, in particular when `w₁ = w₂ = 0`).
-/
import Mathlib
import BellCeilings.ReflectionPositivity

namespace CorrelationBudget

open Real Finset

section CrossFormRigidity

variable {σ : Type*} [Fintype σ]

/-- Cauchy–Schwarz inequality for a symmetric positive semidefinite `crossForm`. -/
theorem crossForm_cauchy_schwarz (K : σ → σ → ℝ) (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ h : σ → ℝ, 0 ≤ crossForm K h h) (u v : σ → ℝ) :
    (crossForm K u v) ^ 2 ≤ crossForm K u u * crossForm K v v := by
  have hpoly : ∀ t : ℝ, 0 ≤ t ^ 2 * crossForm K u u + 2 * t * crossForm K u v + crossForm K v v := by
    intro t
    have h := hpsd (t • u + v)
    simp only [crossForm_add_left, crossForm_add_right, crossForm_smul_left, crossForm_smul_right] at h
    rw [crossForm_symm K hsym v u] at h
    linarith
  have huu : 0 ≤ crossForm K u u := hpsd u
  by_cases h0 : crossForm K u u = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * crossForm K u v + crossForm K v v := fun t => by
      have := hpoly t; rw [h0] at this; linarith
    have huv : crossForm K u v = 0 := by
      by_contra hne
      have := hlin (-(crossForm K v v + 1) / (2 * crossForm K u v))
      have h2 : 2 * crossForm K u v ≠ 0 := mul_ne_zero (by norm_num) hne
      have hsimp : 2 * (-(crossForm K v v + 1) / (2 * crossForm K u v)) * crossForm K u v =
          -(crossForm K v v + 1) := by field_simp [h2]
      linarith
    rw [huv, h0]; norm_num
  · have hpos : 0 < crossForm K u u := lt_of_le_of_ne huu (Ne.symm h0)
    have hspec := hpoly (-crossForm K u v / crossForm K u u)
    have hmul := mul_nonneg hpos.le hspec
    have hsimp : crossForm K u u * ((-crossForm K u v / crossForm K u u) ^ 2 * crossForm K u u +
        2 * (-crossForm K u v / crossForm K u u) * crossForm K u v + crossForm K v v) =
        crossForm K u u * crossForm K v v - (crossForm K u v) ^ 2 := by
      field_simp [h0]; ring
    linarith

/-- A vector in the null cone of a symmetric PSD `crossForm` is orthogonal to every vector. -/
theorem crossForm_eq_zero_of_self_eq_zero (K : σ → σ → ℝ) (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ h : σ → ℝ, 0 ≤ crossForm K h h) {u : σ → ℝ} (hu : crossForm K u u = 0)
    (v : σ → ℝ) : crossForm K u v = 0 := by
  have hcs := crossForm_cauchy_schwarz K hsym hpsd u v
  rw [hu, zero_mul] at hcs
  exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))

/-- Flat setting frequencies `⟨F x, K F y⟩ = 1` make `F x - F y` orthogonal to every vector. -/
lemma crossForm_flat_eq (K : σ → σ → ℝ) (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ h : σ → ℝ, 0 ≤ crossForm K h h) {X : Type*} (F : X → σ → ℝ)
    (hflat : ∀ x y, crossForm K (F x) (F y) = 1) (x y : X) (v : σ → ℝ) :
    crossForm K (F x) v = crossForm K (F y) v := by
  have hzero : crossForm K (F x - F y) (F x - F y) = 0 := by
    simp only [crossForm_sub_left, crossForm_sub_right, hflat]; ring
  have horth := crossForm_eq_zero_of_self_eq_zero K hsym hpsd hzero v
  rw [crossForm_sub_left] at horth
  linarith

/-- Equality case of Tsirelson's bound for a symmetric PSD form: four vectors with `⟨v, K v⟩ ≤ 1`
reaching `⟨a₀, b₀⟩ - ⟨a₀, b₁⟩ + ⟨a₁, b₀⟩ + ⟨a₁, b₁⟩ = 2√2` satisfy exact orthonormal rigidity. -/
lemma chsh_rigidity_of_posSemidef (K : σ → σ → ℝ) (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ h : σ → ℝ, 0 ≤ crossForm K h h) (a₀ a₁ b₀ b₁ : σ → ℝ)
    (ha₀ : crossForm K a₀ a₀ ≤ 1) (ha₁ : crossForm K a₁ a₁ ≤ 1)
    (hb₀ : crossForm K b₀ b₀ ≤ 1) (hb₁ : crossForm K b₁ b₁ ≤ 1)
    (hTsir : crossForm K a₀ b₀ - crossForm K a₀ b₁ + crossForm K a₁ b₀ + crossForm K a₁ b₁ = 2 * √2) :
    crossForm K b₀ b₀ = 1 ∧ crossForm K b₁ b₁ = 1 ∧ crossForm K b₀ b₁ = 0 ∧
    (∀ v, crossForm K a₀ v = (√2 / 2) * (crossForm K b₀ v - crossForm K b₁ v)) ∧
    (∀ v, crossForm K a₁ v = (√2 / 2) * (crossForm K b₀ v + crossForm K b₁ v)) := by
  set r := √2 with hr_def
  have hr : r * r = 2 := Real.mul_self_sqrt (by norm_num)
  have hr0 : 0 < r := by positivity
  have h₁ := hpsd (r • a₀ - (b₀ - b₁))
  have h₂ := hpsd (r • a₁ - (b₀ + b₁))
  have h₁_exp : crossForm K (r • a₀ - (b₀ - b₁)) (r • a₀ - (b₀ - b₁)) =
      2 * crossForm K a₀ a₀ + crossForm K b₀ b₀ + crossForm K b₁ b₁ - 2 * crossForm K b₀ b₁
      - 2 * r * (crossForm K a₀ b₀ - crossForm K a₀ b₁) := by
    simp only [crossForm_sub_left, crossForm_sub_right, crossForm_smul_left, crossForm_smul_right]
    rw [crossForm_symm K hsym b₀ a₀, crossForm_symm K hsym b₁ a₀, crossForm_symm K hsym b₁ b₀]
    nlinarith [hr]
  have h₂_exp : crossForm K (r • a₁ - (b₀ + b₁)) (r • a₁ - (b₀ + b₁)) =
      2 * crossForm K a₁ a₁ + crossForm K b₀ b₀ + crossForm K b₁ b₁ + 2 * crossForm K b₀ b₁
      - 2 * r * (crossForm K a₁ b₀ + crossForm K a₁ b₁) := by
    simp only [crossForm_sub_left, crossForm_sub_right, crossForm_add_left, crossForm_add_right,
      crossForm_smul_left, crossForm_smul_right]
    rw [crossForm_symm K hsym b₀ a₁, crossForm_symm K hsym b₁ a₁, crossForm_symm K hsym b₁ b₀]
    nlinarith [hr]
  have hsum : crossForm K (r • a₀ - (b₀ - b₁)) (r • a₀ - (b₀ - b₁)) +
      crossForm K (r • a₁ - (b₀ + b₁)) (r • a₁ - (b₀ + b₁)) =
      2 * (crossForm K a₀ a₀ + crossForm K a₁ a₁ + crossForm K b₀ b₀ + crossForm K b₁ b₁ - 4) := by
    rw [h₁_exp, h₂_exp]
    have h2r : 2 * r * (2 * r) = 8 := by nlinarith [hr]
    nlinarith [hTsir, h2r]
  have hz₁ : crossForm K (r • a₀ - (b₀ - b₁)) (r • a₀ - (b₀ - b₁)) = 0 := by linarith
  have hz₂ : crossForm K (r • a₁ - (b₀ + b₁)) (r • a₁ - (b₀ + b₁)) = 0 := by linarith
  have hna₀ : crossForm K a₀ a₀ = 1 := by linarith
  have hnb₀ : crossForm K b₀ b₀ = 1 := by linarith
  have hnb₁ : crossForm K b₁ b₁ = 1 := by linarith
  have ha₀_rel : ∀ v, crossForm K a₀ v = (r / 2) * (crossForm K b₀ v - crossForm K b₁ v) := by
    intro v
    have h0 := crossForm_eq_zero_of_self_eq_zero K hsym hpsd hz₁ v
    simp only [crossForm_sub_left, crossForm_smul_left] at h0
    have hmul : r * (r * crossForm K a₀ v) = r * (crossForm K b₀ v - crossForm K b₁ v) := by
      linear_combination r * h0
    rw [← mul_assoc, hr] at hmul
    linarith
  have ha₁_rel : ∀ v, crossForm K a₁ v = (r / 2) * (crossForm K b₀ v + crossForm K b₁ v) := by
    intro v
    have h0 := crossForm_eq_zero_of_self_eq_zero K hsym hpsd hz₂ v
    simp only [crossForm_sub_left, crossForm_add_left, crossForm_smul_left] at h0
    have hmul : r * (r * crossForm K a₁ v) = r * (crossForm K b₀ v + crossForm K b₁ v) := by
      linear_combination r * h0
    rw [← mul_assoc, hr] at hmul
    linarith
  have horth : crossForm K b₀ b₁ = 0 := by
    have h1 := ha₀_rel a₀
    rw [crossForm_symm K hsym b₀ a₀, crossForm_symm K hsym b₁ a₀, ha₀_rel b₀, ha₀_rel b₁,
      crossForm_symm K hsym b₁ b₀, hna₀, hnb₀, hnb₁] at h1
    nlinarith [hr]
  exact ⟨hnb₀, hnb₁, horth, ha₀_rel, ha₁_rel⟩

end CrossFormRigidity

section OctagonSandwich

/-! ### Explicit regular octagon geometry on `Fin 8` (zero trigonometry) -/

/-- X-coordinates of the regular unit octagon `z_k = (cos(kπ/4), sin(kπ/4))` on `Fin 8`. -/
noncomputable def octX : Fin 8 → ℝ
  | 0 => 1
  | 1 => √2 / 2
  | 2 => 0
  | 3 => -(√2 / 2)
  | 4 => -1
  | 5 => -(√2 / 2)
  | 6 => 0
  | 7 => √2 / 2

/-- Y-coordinates of the regular unit octagon `z_k = (cos(kπ/4), sin(kπ/4))` on `Fin 8`. -/
noncomputable def octY : Fin 8 → ℝ
  | 0 => 0
  | 1 => √2 / 2
  | 2 => 1
  | 3 => √2 / 2
  | 4 => 0
  | 5 => -(√2 / 2)
  | 6 => -1
  | 7 => -(√2 / 2)

lemma oct_norm_sq (k : Fin 8) : octX k ^ 2 + octY k ^ 2 = 1 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> simp [octX, octY] <;> nlinarith

lemma oct_antipodal (k : Fin 8) : octX (k + 4) = -octX k ∧ octY (k + 4) = -octY k := by
  fin_cases k <;> simp [octX, octY]

lemma oct_step2 (k : Fin 8) :
    octX k + octX (k + 2) = √2 * octX (k + 1) ∧
    octY k + octY (k + 2) = √2 * octY (k + 1) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  constructor <;> (fin_cases k <;> simp [octX, octY] <;> try nlinarith)

lemma oct_step3 (k : Fin 8) :
    octX k + √2 * octX (k + 3) = octX (k + 2) ∧
    octY k + √2 * octY (k + 3) = octY (k + 2) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  constructor <;> (fin_cases k <;> simp [octX, octY] <;> try nlinarith)

/-- The 8 supporting affine functionals `L_k(x, y) = 1 + (w₁ + octX k) x + (w₂ + octY k) y`
defining the polar dual `P°` of the shifted regular octagon. -/
noncomputable def octL (w₁ w₂ : ℝ) (k : Fin 8) (q : ℝ × ℝ) : ℝ :=
  1 + (w₁ + octX k) * q.1 + (w₂ + octY k) * q.2

/-- Every point `q ∈ P°` has `1 + w₁ q.1 + w₂ q.2 > 0`. -/
lemma octL_center_pos {w₁ w₂ : ℝ} {q : ℝ × ℝ} (hP : ∀ m, 0 ≤ octL w₁ w₂ m q) :
    0 < 1 + w₁ * q.1 + w₂ * q.2 := by
  have h0 := hP 0; have h2 := hP 2; have h4 := hP 4; have h6 := hP 6
  simp only [octL, octX, octY] at h0 h2 h4 h6
  have hge : 0 ≤ 1 + w₁ * q.1 + w₂ * q.2 := by linarith
  by_contra hle
  have hzero : 1 + w₁ * q.1 + w₂ * q.2 = 0 := le_antisymm (not_lt.mp hle) hge
  have hx : q.1 = 0 := by linarith
  have hy : q.2 = 0 := by linarith
  rw [hx, hy] at hzero; norm_num at hzero

/-- **Non-adjacent exclusion on `P°`:** if `q ∈ P°` satisfies `L a q = 0` and `L b q = 0`, then
`a` and `b` are equal or adjacent on the 8-cycle (`b = a ∨ b = a + 1 ∨ b = a + 7`). -/
lemma octL_adj_of_both_zero {w₁ w₂ : ℝ} {q : ℝ × ℝ} (hP : ∀ m, 0 ≤ octL w₁ w₂ m q)
    {a b : Fin 8} (ha : octL w₁ w₂ a q = 0) (hb : octL w₁ w₂ b q = 0) :
    b = a ∨ b = a + 1 ∨ b = a + 7 := by
  have hs : 0 < 1 + w₁ * q.1 + w₂ * q.2 := octL_center_pos hP
  have hsr2 : 0 < √2 := by positivity
  have hsr2_lt : √2 < 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hstep2 : ∀ k : Fin 8, octL w₁ w₂ k q + octL w₁ w₂ (k + 2) q =
      (2 - √2) * (1 + w₁ * q.1 + w₂ * q.2) + √2 * octL w₁ w₂ (k + 1) q := by
    intro k
    obtain ⟨hx, hy⟩ := oct_step2 k
    simp only [octL]; linear_combination q.1 * hx + q.2 * hy
  have hstep3 : ∀ k : Fin 8, octL w₁ w₂ k q + √2 * octL w₁ w₂ (k + 3) q =
      √2 * (1 + w₁ * q.1 + w₂ * q.2) + octL w₁ w₂ (k + 2) q := by
    intro k
    obtain ⟨hx, hy⟩ := oct_step3 k
    simp only [octL]; linear_combination q.1 * hx + q.2 * hy
  have hstep4 : ∀ k : Fin 8, octL w₁ w₂ k q + octL w₁ w₂ (k + 4) q =
      2 * (1 + w₁ * q.1 + w₂ * q.2) := by
    intro k
    obtain ⟨hx, hy⟩ := oct_antipodal k
    simp only [octL]; linear_combination q.1 * hx + q.2 * hy
  generalize hd : b - a = d
  have hba : b = a + d := by rw [← hd]; abel
  fin_cases d
  · left; simpa using hba
  · right; left; simpa using hba
  · exfalso
    have hba2 : b = a + 2 := hba
    have h := hstep2 a; rw [← hba2] at h
    have h1 := hP (a + 1); nlinarith
  · exfalso
    have hba3 : b = a + 3 := hba
    have h := hstep3 a; rw [← hba3] at h
    have h2 := hP (a + 2); nlinarith
  · exfalso
    have hba4 : b = a + 4 := hba
    have h := hstep4 a; rw [← hba4] at h; linarith
  · exfalso
    have h := hstep3 b
    have hba3 : b + 3 = a := by rw [hba]; simp [add_assoc]
    rw [hba3] at h
    have h2 := hP (b + 2); nlinarith
  · exfalso
    have h := hstep2 b
    have hba2 : b + 2 = a := by rw [hba]; simp [add_assoc]
    rw [hba2] at h
    have h1 := hP (b + 1); nlinarith
  · right; right; simpa using hba

/-- The eight `|i - j| = 3` non-negativity inequalities defining the feasible bias octagon `F`. -/
noncomputable def biasEdge (w₁ w₂ : ℝ) (k : Fin 8) : ℝ :=
  1 - √2 / 2 + w₁ * (octX k + octX (k + 3)) + w₂ * (octY k + octY (k + 3))

/-- Exact chord inner product `oct k · oct (k + 3) = -√2 / 2`. -/
lemma oct_chord3_dot (k : Fin 8) : octX k * octX (k + 3) + octY k * octY (k + 3) = -(√2 / 2) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  fin_cases k <;> simp [octX, octY] <;> nlinarith

/-- Every `(w₁, w₂) ∈ F` satisfies `|w₁| ≤ √2 - 1`, `|w₂| ≤ √2 - 1`, and `w₁² + w₂² < 1`. -/
lemma bias_bounds_of_edges {w₁ w₂ : ℝ} (hF : ∀ k, 0 ≤ biasEdge w₁ w₂ k) :
    |w₁| ≤ √2 - 1 ∧ |w₂| ≤ √2 - 1 ∧ w₁ ^ 2 + w₂ ^ 2 < 1 := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs_pos : 0 < √2 := by positivity
  have h0 := hF 0; have h1 := hF 1; have h2 := hF 2; have h3 := hF 3
  have h4 := hF 4; have h5 := hF 5; have h6 := hF 6; have h7 := hF 7
  have e0 : biasEdge w₁ w₂ 0 = 1 - √2 / 2 + w₁ * (1 - √2 / 2) + w₂ * (√2 / 2) := by
    simp only [biasEdge, show (0 : Fin 8) + 3 = 3 from rfl, octX, octY]; ring
  have e1 : biasEdge w₁ w₂ 1 = 1 - √2 / 2 + w₁ * (√2 / 2 - 1) + w₂ * (√2 / 2) := by
    simp only [biasEdge, show (1 : Fin 8) + 3 = 4 from rfl, octX, octY]; ring
  have e2 : biasEdge w₁ w₂ 2 = 1 - √2 / 2 - w₁ * (√2 / 2) + w₂ * (1 - √2 / 2) := by
    simp only [biasEdge, show (2 : Fin 8) + 3 = 5 from rfl, octX, octY]; ring
  have e3 : biasEdge w₁ w₂ 3 = 1 - √2 / 2 - w₁ * (√2 / 2) + w₂ * (√2 / 2 - 1) := by
    simp only [biasEdge, show (3 : Fin 8) + 3 = 6 from rfl, octX, octY]; ring
  have e4 : biasEdge w₁ w₂ 4 = 1 - √2 / 2 + w₁ * (√2 / 2 - 1) - w₂ * (√2 / 2) := by
    simp only [biasEdge, show (4 : Fin 8) + 3 = 7 from rfl, octX, octY]; ring
  have e5 : biasEdge w₁ w₂ 5 = 1 - √2 / 2 + w₁ * (1 - √2 / 2) - w₂ * (√2 / 2) := by
    simp only [biasEdge, show (5 : Fin 8) + 3 = 0 from rfl, octX, octY]; ring
  have e6 : biasEdge w₁ w₂ 6 = 1 - √2 / 2 + w₁ * (√2 / 2) + w₂ * (√2 / 2 - 1) := by
    simp only [biasEdge, show (6 : Fin 8) + 3 = 1 from rfl, octX, octY]; ring
  have e7 : biasEdge w₁ w₂ 7 = 1 - √2 / 2 + w₁ * (√2 / 2) + w₂ * (1 - √2 / 2) := by
    simp only [biasEdge, show (7 : Fin 8) + 3 = 2 from rfl, octX, octY]; ring
  rw [e0] at h0; rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  rw [e4] at h4; rw [e5] at h5; rw [e6] at h6; rw [e7] at h7
  have hw1 : |w₁| ≤ √2 - 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hw2 : |w₂| ≤ √2 - 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hr2 : w₁ ^ 2 + w₂ ^ 2 < 1 := by
    have h1sq : w₁ ^ 2 ≤ (√2 - 1) ^ 2 := by nlinarith [abs_le.mp hw1]
    have h2sq : w₂ ^ 2 ≤ (√2 - 1) ^ 2 := by nlinarith [abs_le.mp hw2]
    have hs14 : (1.4 : ℝ) < √2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith
  exact ⟨hw1, hw2, hr2⟩

/-- **Bias-octagon adjacency:** at most two adjacent edges of `F` can vanish at `(w₁, w₂) ∈ F`. -/
lemma biasEdge_adj_of_both_zero {w₁ w₂ : ℝ} (hF : ∀ k, 0 ≤ biasEdge w₁ w₂ k)
    {a b : Fin 8} (ha : biasEdge w₁ w₂ a = 0) (hb : biasEdge w₁ w₂ b = 0) :
    b = a ∨ b = a + 1 ∨ b = a + 7 := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsr2 : 0 < √2 := by positivity
  have hc : (0 : ℝ) < 1 - √2 / 2 := by nlinarith
  have hsr2_lt : √2 < 2 := by nlinarith
  have hstep2 : ∀ k : Fin 8, biasEdge w₁ w₂ k + biasEdge w₁ w₂ (k + 2) =
      (2 - √2) * (1 - √2 / 2) + √2 * biasEdge w₁ w₂ (k + 1) := by
    intro k
    obtain ⟨hx1, hy1⟩ := oct_step2 k
    obtain ⟨hx2, hy2⟩ := oct_step2 (k + 3)
    have h32 : k + 3 + 2 = k + 2 + 3 := by abel
    have h31 : k + 3 + 1 = k + 1 + 3 := by abel
    rw [h32, h31] at hx2 hy2
    simp only [biasEdge]; linear_combination w₁ * (hx1 + hx2) + w₂ * (hy1 + hy2)
  have hstep3 : ∀ k : Fin 8, biasEdge w₁ w₂ k + √2 * biasEdge w₁ w₂ (k + 3) =
      √2 * (1 - √2 / 2) + biasEdge w₁ w₂ (k + 2) := by
    intro k
    obtain ⟨hx1, hy1⟩ := oct_step3 k
    obtain ⟨hx2, hy2⟩ := oct_step3 (k + 3)
    have h32 : k + 3 + 2 = k + 2 + 3 := by abel
    rw [h32] at hx2 hy2
    simp only [biasEdge]; linear_combination w₁ * (hx1 + hx2) + w₂ * (hy1 + hy2)
  have hstep4 : ∀ k : Fin 8, biasEdge w₁ w₂ k + biasEdge w₁ w₂ (k + 4) =
      2 * (1 - √2 / 2) := by
    intro k
    obtain ⟨hx1, hy1⟩ := oct_antipodal k
    obtain ⟨hx2, hy2⟩ := oct_antipodal (k + 3)
    have h34 : k + 3 + 4 = k + 4 + 3 := by abel
    rw [h34] at hx2 hy2
    simp only [biasEdge]; linear_combination w₁ * (hx1 + hx2) + w₂ * (hy1 + hy2)
  generalize hd : b - a = d
  have hba : b = a + d := by rw [← hd]; abel
  fin_cases d
  · left; simpa using hba
  · right; left; simpa using hba
  · exfalso; have hba2 : b = a + 2 := hba; have h := hstep2 a; rw [← hba2] at h; have h1 := hF (a + 1); nlinarith
  · exfalso; have hba3 : b = a + 3 := hba; have h := hstep3 a; rw [← hba3] at h; have h2 := hF (a + 2); nlinarith
  · exfalso; have hba4 : b = a + 4 := hba; have h := hstep4 a; rw [← hba4] at h; linarith
  · exfalso
    have h := hstep3 b
    have hba3 : b + 3 = a := by rw [hba]; simp [add_assoc]
    rw [hba3] at h; have h2 := hF (b + 2); nlinarith
  · exfalso
    have h := hstep2 b
    have hba2 : b + 2 = a := by rw [hba]; simp [add_assoc]
    rw [hba2] at h; have h1 := hF (b + 1); nlinarith
  · right; right; simpa using hba

/-- Classification of the vanishing bias edges on `Fin 8`: either none vanish, or a single edge
`k₀` vanishes, or two adjacent edges `k₀, k₀ + 1` vanish. -/
lemma biasEdge_zero_cases {w₁ w₂ : ℝ} (hF : ∀ k, 0 ≤ biasEdge w₁ w₂ k) :
    (∀ k, biasEdge w₁ w₂ k ≠ 0) ∨
    (∃ k₀ : Fin 8, biasEdge w₁ w₂ k₀ = 0 ∧ ∀ k, k ≠ k₀ → biasEdge w₁ w₂ k ≠ 0) ∨
    (∃ k₀ : Fin 8, biasEdge w₁ w₂ k₀ = 0 ∧ biasEdge w₁ w₂ (k₀ + 1) = 0 ∧
      ∀ k, k ≠ k₀ → k ≠ k₀ + 1 → biasEdge w₁ w₂ k ≠ 0) := by
  by_cases hnone : ∀ k, biasEdge w₁ w₂ k ≠ 0
  · exact Or.inl hnone
  · push Not at hnone
    rcases hnone with ⟨k₁, hk₁⟩
    by_cases hother : ∃ k₂, k₂ ≠ k₁ ∧ biasEdge w₁ w₂ k₂ = 0
    · rcases hother with ⟨k₂, hne, hk₂⟩
      have hadj := biasEdge_adj_of_both_zero hF hk₁ hk₂
      rcases hadj with rfl | rfl | rfl
      · exact absurd rfl hne
      · right; right; refine ⟨k₁, hk₁, hk₂, fun k h1 h2 hkz => ?_⟩
        have ha1 := biasEdge_adj_of_both_zero hF hk₁ hkz
        have ha2 := biasEdge_adj_of_both_zero hF hk₂ hkz
        rcases ha1 with rfl | rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
        · rcases ha2 with h' | h' | h'
          · exact h2 h'
          · have : (7 : Fin 8) = 2 := by
              have hsub : (k₁ + 7) - k₁ = (k₁ + 1 + 1) - k₁ := congrArg (· - k₁) h'
              simpa [add_assoc] using hsub
            exact absurd this (by decide)
          · have : (7 : Fin 8) = 0 := by
              have hsub : (k₁ + 7) - k₁ = (k₁ + 1 + 7) - k₁ := congrArg (· - k₁) h'
              simpa [add_assoc] using hsub
            exact absurd this (by decide)
      · right; right; refine ⟨k₁ + 7, hk₂, by simpa [add_assoc] using hk₁, fun k h1 h2 hkz => ?_⟩
        have hk1_eq : k₁ + 7 + 1 = k₁ := by simp [add_assoc]
        rw [hk1_eq] at h2
        have ha1 := biasEdge_adj_of_both_zero hF hk₁ hkz
        have ha2 := biasEdge_adj_of_both_zero hF hk₂ hkz
        rcases ha1 with rfl | rfl | rfl
        · exact h2 rfl
        · rcases ha2 with h' | h' | h'
          · exact h1 h'
          · exact h2 (by simpa [add_assoc] using h')
          · have : (1 : Fin 8) = 6 := by
              have hsub : (k₁ + 1) - k₁ = (k₁ + 7 + 7) - k₁ := congrArg (· - k₁) h'
              simpa [add_assoc] using hsub
            exact absurd this (by decide)
        · exact h1 rfl
    · push Not at hother
      right; left; exact ⟨k₁, hk₁, hother⟩

/-! ### Pure `Fin 8` polygon-sandwich counting lemma -/

/-- Pure `Fin 8` combinatorial heart of `N_min = 7`:
if `U` (present corners) and `I` (edges with an interior vertex) cover all edges of `intEdges`
(each `j ∈ intEdges` either lies in `I` or has both endpoints `j + 7, j ∈ U`) and contain all
mandatory corners `M`, then:
- `intEdges = univ` forces `8 ≤ I.card + U.card`;
- `zeroPairs = {k₀}` forces `7 ≤ I.card + U.card`;
- `zeroPairs = {k₀, k₀ + 1}` forces `7 ≤ I.card + U.card`. -/
lemma cover_card_ge_of_subset (I U intEdges M : Finset (Fin 8))
    (hcov : ∀ j ∈ intEdges, j ∈ I ∨ (j + 7 ∈ U ∧ j ∈ U))
    (hM : M ⊆ U) (hdisj : Disjoint intEdges M) :
    intEdges.card + M.card ≤ I.card + U.card := by
  set E := intEdges \ I
  have hEU : E ⊆ U := fun j hj => by
    have hj_int : j ∈ intEdges := (Finset.mem_sdiff.mp hj).1
    have hj_notI : j ∉ I := (Finset.mem_sdiff.mp hj).2
    rcases hcov j hj_int with hI | ⟨_, hjU⟩
    · exact absurd hI hj_notI
    · exact hjU
  have hEM_disj : Disjoint E M := Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj
  have hEM_U : E ∪ M ⊆ U := Finset.union_subset hEU hM
  have hcard_U : E.card + M.card ≤ U.card := by
    rw [← Finset.card_union_of_disjoint hEM_disj]
    exact Finset.card_le_card hEM_U
  have hsplit : intEdges.card ≤ I.card + E.card := by
    have hsub : intEdges ⊆ I ∪ E := fun j hj => by
      by_cases hI : j ∈ I
      · exact Finset.mem_union_left _ hI
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hI⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le I E)
  omega

/-- Concrete cardinalities for the three bias-octagon cases on `Fin 8`. -/
lemma card_edge_case (k₀ : Fin 8) :
    ((Finset.univ : Finset (Fin 8)) \ {k₀ + 4, k₀ + 7}).card = 6 ∧
    Disjoint ((Finset.univ : Finset (Fin 8)) \ {k₀ + 4, k₀ + 7}) {k₀ + 7} := by
  fin_cases k₀ <;> decide

lemma card_corner_case (k₀ : Fin 8) :
    ((Finset.univ : Finset (Fin 8)) \ {k₀, k₀ + 4, k₀ + 5, k₀ + 7}).card = 4 ∧
    ({k₀, k₀ + 4, k₀ + 7} : Finset (Fin 8)).card = 3 ∧
    Disjoint ((Finset.univ : Finset (Fin 8)) \ {k₀, k₀ + 4, k₀ + 5, k₀ + 7}) {k₀, k₀ + 4, k₀ + 7} := by
  fin_cases k₀ <;> decide

end OctagonSandwich

section MainBoundaryDim

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Exact polygon-sandwich lower bound at `S = 2√2`:**
For any finite boundary space `σ`, any symmetric, entrywise non-negative, positive semidefinite
crossing kernel `K` (of **arbitrary rank**), and any non-negative lab weights `M_pos, M_neg` with
flat setting frequencies `⟨F x, K F y⟩ = 1` on `Fin 4`, reaching exact `S = 2√2` forces:
1. `7 ≤ Fintype.card σ` in general;
2. `8 ≤ Fintype.card σ` whenever the marginals are unbiased (`∀ x, ⟨F x, K G x⟩ = 0`). -/
theorem tsirelson_boundary_dim_bounds (K : σ → σ → ℝ)
    (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ h : σ → ℝ, 0 ≤ crossForm K h h)
    (hnn : ∀ i j, 0 ≤ K i j)
    (M_pos M_neg : Fin 4 → σ → ℝ)
    (hMp : ∀ x i, 0 ≤ M_pos x i) (hMn : ∀ x i, 0 ≤ M_neg x i)
    (hflat : ∀ x y, crossForm K (M_pos x + M_neg x) (M_pos y + M_neg y) = 1)
    (hTsir : crossForm K (M_pos 0 - M_neg 0) (M_pos 1 - M_neg 1)
      - crossForm K (M_pos 0 - M_neg 0) (M_pos 3 - M_neg 3)
      + crossForm K (M_pos 2 - M_neg 2) (M_pos 1 - M_neg 1)
      + crossForm K (M_pos 2 - M_neg 2) (M_pos 3 - M_neg 3) = 2 * √2) :
    7 ≤ Fintype.card σ ∧
    ((∀ x, crossForm K (M_pos x + M_neg x) (M_pos x - M_neg x) = 0) → 8 ≤ Fintype.card σ) := by
  let F : Fin 4 → σ → ℝ := fun x => M_pos x + M_neg x
  let G : Fin 4 → σ → ℝ := fun x => M_pos x - M_neg x
  have hG_abs : ∀ x i, |G x i| ≤ F x i := fun x i => by
    simp only [F, G, Pi.add_apply, Pi.sub_apply]
    rw [abs_le]; constructor <;> linarith [hMp x i, hMn x i]
  have hG_le : ∀ x, crossForm K (G x) (G x) ≤ 1 := fun x =>
    (crossForm_le_of_abs_le K hnn (F x) (G x) (hG_abs x)).trans (hflat x x).le
  -- Step 1: CHSH rigidity
  obtain ⟨he1_norm, he2_norm, he12_orth, hG0_rel, hG2_rel⟩ :=
    chsh_rigidity_of_posSemidef K hsym hpsd (G 0) (G 2) (G 1) (G 3)
      (hG_le 0) (hG_le 2) (hG_le 1) (hG_le 3) hTsir
  let w : σ → ℝ := F 0
  let e₁ : σ → ℝ := G 1
  let e₂ : σ → ℝ := G 3
  let w₁ : ℝ := crossForm K w e₁
  let w₂ : ℝ := crossForm K w e₂
  let w₀ : σ → ℝ := w - w₁ • e₁ - w₂ • e₂
  have hw_flat : ∀ x h, crossForm K (F x) h = crossForm K w h := fun x h =>
    crossForm_flat_eq K hsym hpsd F hflat x 0 h
  have hw0_e1 : crossForm K w₀ e₁ = 0 := by
    simp only [w₀, crossForm_sub_left, crossForm_smul_left, crossForm_symm K hsym e₂ e₁,
      w₁, e₁, e₂, he1_norm, he12_orth]; ring
  have hw0_e2 : crossForm K w₀ e₂ = 0 := by
    simp only [w₀, crossForm_sub_left, crossForm_smul_left, w₂, e₁, e₂, he2_norm, he12_orth]; ring
  have hw0_norm : crossForm K w₀ w₀ = 1 - (w₁ ^ 2 + w₂ ^ 2) := by
    have hww : crossForm K w w = 1 := hflat 0 0
    simp only [w₀, crossForm_sub_left, crossForm_sub_right, crossForm_smul_left,
      crossForm_smul_right, crossForm_symm K hsym e₁ w, crossForm_symm K hsym e₂ w,
      crossForm_symm K hsym e₂ e₁, w₁, w₂, hww, e₁, e₂, he1_norm, he2_norm, he12_orth]
    ring
  -- Step 2: The 8 outcome vectors in octagon order
  let v : Fin 8 → σ → ℝ
    | 0 => M_pos 1
    | 1 => M_pos 2
    | 2 => M_pos 3
    | 3 => M_neg 0
    | 4 => M_neg 1
    | 5 => M_neg 2
    | 6 => M_neg 3
    | 7 => M_pos 0
  have hv_nn : ∀ k i, 0 ≤ v k i := by
    intro k i; fin_cases k <;> simp [v, hMp, hMn]
  have hv_form : ∀ k h,
      2 * crossForm K (v k) h =
        crossForm K w₀ h + (w₁ + octX k) * crossForm K e₁ h + (w₂ + octY k) * crossForm K e₂ h := by
    intro k h
    have hw_decomp : crossForm K w h =
        crossForm K w₀ h + w₁ * crossForm K e₁ h + w₂ * crossForm K e₂ h := by
      simp only [w₀, crossForm_sub_left, crossForm_smul_left]; ring
    have h2pos : ∀ x, 2 * crossForm K (M_pos x) h = crossForm K (F x) h + crossForm K (G x) h := by
      intro x
      simp only [F, G, crossForm_add_left, crossForm_sub_left]; ring
    have h2neg : ∀ x, 2 * crossForm K (M_neg x) h = crossForm K (F x) h - crossForm K (G x) h := by
      intro x
      simp only [F, G, crossForm_add_left, crossForm_sub_left]; ring
    fin_cases k
    · change 2 * crossForm K (M_pos 1) h = _; rw [h2pos 1, hw_flat 1, hw_decomp]
      simp only [octX, octY, e₁]; ring
    · change 2 * crossForm K (M_pos 2) h = _; rw [h2pos 2, hw_flat 2, hw_decomp, hG2_rel h]
      simp only [octX, octY, e₁, e₂]; ring
    · change 2 * crossForm K (M_pos 3) h = _; rw [h2pos 3, hw_flat 3, hw_decomp]
      simp only [octX, octY, e₂]; ring
    · change 2 * crossForm K (M_neg 0) h = _; rw [h2neg 0, hw_flat 0, hw_decomp, hG0_rel h]
      simp only [octX, octY, e₁, e₂]; ring
    · change 2 * crossForm K (M_neg 1) h = _; rw [h2neg 1, hw_flat 1, hw_decomp]
      simp only [octX, octY, e₁]; ring
    · change 2 * crossForm K (M_neg 2) h = _; rw [h2neg 2, hw_flat 2, hw_decomp, hG2_rel h]
      simp only [octX, octY, e₁, e₂]; ring
    · change 2 * crossForm K (M_neg 3) h = _; rw [h2neg 3, hw_flat 3, hw_decomp]
      simp only [octX, octY, e₂]; ring
    · change 2 * crossForm K (M_pos 0) h = _; rw [h2pos 0, hw_flat 0, hw_decomp, hG0_rel h]
      simp only [octX, octY, e₁, e₂]; ring
  have hv_w0 : ∀ k, 2 * crossForm K (v k) w₀ = 1 - (w₁ ^ 2 + w₂ ^ 2) := fun k => by
    rw [hv_form k w₀, hw0_norm, crossForm_symm K hsym e₁ w₀, hw0_e1,
      crossForm_symm K hsym e₂ w₀, hw0_e2]; ring
  have hv_e1 : ∀ k, 2 * crossForm K (v k) e₁ = w₁ + octX k := fun k => by
    rw [hv_form k e₁, hw0_e1, he1_norm, crossForm_symm K hsym e₂ e₁, he12_orth]; ring
  have hv_e2 : ∀ k, 2 * crossForm K (v k) e₂ = w₂ + octY k := fun k => by
    rw [hv_form k e₂, hw0_e2, he12_orth, he2_norm]; ring
  have hv_pair : ∀ k l,
      4 * crossForm K (v k) (v l) =
        1 + w₁ * (octX k + octX l) + w₂ * (octY k + octY l) +
        (octX k * octX l + octY k * octY l) := fun k l => by
    have h1 := hv_form k (v l)
    rw [crossForm_symm K hsym w₀ (v l), crossForm_symm K hsym e₁ (v l),
      crossForm_symm K hsym e₂ (v l)] at h1
    have h2 : 4 * crossForm K (v k) (v l) =
        2 * crossForm K (v l) w₀ + (w₁ + octX k) * (2 * crossForm K (v l) e₁) +
        (w₂ + octY k) * (2 * crossForm K (v l) e₂) := by linarith
    rw [h2, hv_w0 l, hv_e1 l, hv_e2 l]; ring
  have hv_pair_nn : ∀ k l, 0 ≤ crossForm K (v k) (v l) := fun k l => by
    unfold crossForm
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hv_nn k i) (hnn i j)) (hv_nn l j)
  -- Step 3: Bias bounds (w₁, w₂) ∈ F ⇒ r² < 1
  have hF_edges : ∀ k, 0 ≤ biasEdge w₁ w₂ k := fun k => by
    have h := hv_pair_nn k (k + 3)
    have hp := hv_pair k (k + 3)
    rw [oct_chord3_dot k] at hp
    simp only [biasEdge]; linarith
  obtain ⟨hw1_le, hw2_le, hr2_lt⟩ := bias_bounds_of_edges hF_edges
  have h1mr2_pos : 0 < 1 - (w₁ ^ 2 + w₂ ^ 2) := by linarith
  -- Step 4: Boundary state coordinates t_i, x_i, y_i and affine slice q_i ∈ P°
  let δ : σ → σ → ℝ := fun i => Pi.single i 1
  let t : σ → ℝ := fun i => crossForm K w₀ (δ i)
  let cx : σ → ℝ := fun i => crossForm K e₁ (δ i)
  let cy : σ → ℝ := fun i => crossForm K e₂ (δ i)
  have htxy_nn : ∀ k i, 0 ≤ t i + (w₁ + octX k) * cx i + (w₂ + octY k) * cy i := fun k i => by
    rw [← hv_form k (δ i)]
    have : 0 ≤ crossForm K (v k) (δ i) := by
      unfold crossForm
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hv_nn k a) (hnn a b)) (by
          simp only [δ, Pi.single_apply]; split_ifs <;> norm_num)
    linarith
  have ht_ge_abs : ∀ i, (3 - 2 * √2) * (|cx i| + |cy i|) ≤ 2 * t i := fun i => by
    have h0 := htxy_nn 0 i; have h2 := htxy_nn 2 i
    have h4 := htxy_nn 4 i; have h6 := htxy_nn 6 i
    simp only [octX, octY] at h0 h2 h4 h6
    have hx_le : |cx i| ≤ t i + w₁ * cx i + w₂ * cy i := by
      rw [abs_le]; constructor <;> linarith
    have hy_le : |cy i| ≤ t i + w₁ * cx i + w₂ * cy i := by
      rw [abs_le]; constructor <;> linarith
    have hw1x : w₁ * cx i ≤ (√2 - 1) * |cx i| := by
      calc w₁ * cx i ≤ |w₁ * cx i| := le_abs_self _
        _ = |w₁| * |cx i| := abs_mul w₁ (cx i)
        _ ≤ (√2 - 1) * |cx i| := mul_le_mul_of_nonneg_right hw1_le (abs_nonneg _)
    have hw2y : w₂ * cy i ≤ (√2 - 1) * |cy i| := by
      calc w₂ * cy i ≤ |w₂ * cy i| := le_abs_self _
        _ = |w₂| * |cy i| := abs_mul w₂ (cy i)
        _ ≤ (√2 - 1) * |cy i| := mul_le_mul_of_nonneg_right hw2_le (abs_nonneg _)
    linarith
  have h3m2s2 : (0 : ℝ) < 3 - 2 * √2 := by
    have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hlt : √2 < 1.5 := by nlinarith
    nlinarith
  have ht_nn : ∀ i, 0 ≤ t i := fun i => by
    have h := ht_ge_abs i
    have habs : 0 ≤ |cx i| + |cy i| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  have ht_zero_imp : ∀ i, t i = 0 → cx i = 0 ∧ cy i = 0 := fun i hti => by
    have h := ht_ge_abs i
    rw [hti] at h
    have habs_le : |cx i| + |cy i| ≤ 0 := by nlinarith
    exact ⟨abs_eq_zero.mp (by linarith [abs_nonneg (cx i), abs_nonneg (cy i)]),
           abs_eq_zero.mp (by linarith [abs_nonneg (cx i), abs_nonneg (cy i)])⟩
  -- Linearity of crossForm in the first argument expanded over σ
  have hlin_sum : ∀ (u f : σ → ℝ), crossForm K f u = ∑ i, f i * crossForm K u (δ i) := fun u f => by
    rw [crossForm_symm K hsym f u]
    unfold crossForm
    calc ∑ a, ∑ b, u a * K a b * f b
        = ∑ b, ∑ a, u a * K a b * f b := Finset.sum_comm
      _ = ∑ i, f i * ∑ a, ∑ b, u a * K a b * δ i b := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [δ, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          ring
  let active : Finset σ := Finset.univ.filter fun i => 0 < t i
  let q : σ → ℝ × ℝ := fun i => (cx i / t i, cy i / t i)
  let p : Fin 8 → ℝ × ℝ := fun k =>
    ((w₁ + octX k) / (1 - (w₁ ^ 2 + w₂ ^ 2)), (w₂ + octY k) / (1 - (w₁ ^ 2 + w₂ ^ 2)))
  let lam : Fin 8 → σ → ℝ := fun k i => 2 * v k i * t i / (1 - (w₁ ^ 2 + w₂ ^ 2))
  have hq_in_P : ∀ i ∈ active, ∀ m, 0 ≤ octL w₁ w₂ m (q i) := by
    intro i hi m
    have hti : 0 < t i := (Finset.mem_filter.mp hi).2
    have hraw := htxy_nn m i
    simp only [octL, q]
    have heq : 1 + (w₁ + octX m) * (cx i / t i) + (w₂ + octY m) * (cy i / t i) =
        (t i + (w₁ + octX m) * cx i + (w₂ + octY m) * cy i) / t i := by
      field_simp [hti.ne']
    rw [heq]; exact div_nonneg hraw hti.le
  have hlam_nn : ∀ k i, 0 ≤ lam k i := fun k i =>
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hv_nn k i)) (ht_nn i)) h1mr2_pos.le
  have hlam_sum : ∀ k, ∑ i ∈ active, lam k i = 1 := fun k => by
    have htot : ∑ i : σ, v k i * t i = (1 - (w₁ ^ 2 + w₂ ^ 2)) / 2 := by
      have h1 := hlin_sum w₀ (v k)
      have h2 := hv_w0 k
      linarith
    have hact : ∑ i ∈ active, v k i * t i = ∑ i : σ, v k i * t i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hle : t i ≤ 0 := not_lt.mp (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      have h0 : t i = 0 := le_antisymm hle (ht_nn i)
      rw [h0, mul_zero]
    simp only [lam, ← Finset.sum_div, ← Finset.mul_sum, mul_assoc]
    rw [hact, htot]
    field_simp [h1mr2_pos.ne']
  have hlam_L : ∀ k m, octL w₁ w₂ m (p k) = ∑ i ∈ active, lam k i * octL w₁ w₂ m (q i) := by
    intro k m
    have hcx_sum : ∑ i ∈ active, lam k i * (q i).1 = (p k).1 := by
      have htot : ∑ i : σ, v k i * cx i = (w₁ + octX k) / 2 := by
        have h1 := hlin_sum e₁ (v k); have h2 := hv_e1 k; linarith
      have hact : ∑ i ∈ active, v k i * cx i = ∑ i : σ, v k i * cx i := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have h0 : t i = 0 := le_antisymm
          (not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)) (ht_nn i)
        rw [(ht_zero_imp i h0).1, mul_zero]
      have hsimp : ∑ i ∈ active, lam k i * (q i).1 =
          2 * (∑ i ∈ active, v k i * cx i) / (1 - (w₁ ^ 2 + w₂ ^ 2)) := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hti : t i ≠ 0 := (Finset.mem_filter.mp hi).2.ne'
        simp only [lam, q]; field_simp [hti, h1mr2_pos.ne']
      rw [hsimp, hact, htot]; simp only [p]; field_simp [h1mr2_pos.ne']
    have hcy_sum : ∑ i ∈ active, lam k i * (q i).2 = (p k).2 := by
      have htot : ∑ i : σ, v k i * cy i = (w₂ + octY k) / 2 := by
        have h1 := hlin_sum e₂ (v k); have h2 := hv_e2 k; linarith
      have hact : ∑ i ∈ active, v k i * cy i = ∑ i : σ, v k i * cy i := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have h0 : t i = 0 := le_antisymm
          (not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)) (ht_nn i)
        rw [(ht_zero_imp i h0).2, mul_zero]
      have hsimp : ∑ i ∈ active, lam k i * (q i).2 =
          2 * (∑ i ∈ active, v k i * cy i) / (1 - (w₁ ^ 2 + w₂ ^ 2)) := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hti : t i ≠ 0 := (Finset.mem_filter.mp hi).2.ne'
        simp only [lam, q]; field_simp [hti, h1mr2_pos.ne']
      rw [hsimp, hact, htot]; simp only [p]; field_simp [h1mr2_pos.ne']
    calc octL w₁ w₂ m (p k)
        = (∑ i ∈ active, lam k i) + (w₁ + octX m) * (∑ i ∈ active, lam k i * (q i).1) +
          (w₂ + octY m) * (∑ i ∈ active, lam k i * (q i).2) := by
            rw [hlam_sum k, hcx_sum, hcy_sum]; rfl
      _ = ∑ i ∈ active, lam k i * octL w₁ w₂ m (q i) := by
            simp only [octL, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
            congr 1; congr 1
            · refine Finset.sum_congr rfl fun i _ => by ring
            · refine Finset.sum_congr rfl fun i _ => by ring
            · refine Finset.sum_congr rfl fun i _ => by ring
  have hp_in_P : ∀ k m, 0 ≤ octL w₁ w₂ m (p k) := fun k m => by
    rw [hlam_L k m]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hlam_nn k i) (hq_in_P i hi m)
  have hp_antipodal : ∀ k, octL w₁ w₂ (k + 4) (p k) = 0 := fun k => by
    obtain ⟨hx, hy⟩ := oct_antipodal k
    have hn := oct_norm_sq k
    simp only [octL, p, hx, hy]
    field_simp [h1mr2_pos.ne']
    nlinarith
  have hp_eval_pair : ∀ k m, octL w₁ w₂ m (p k) =
      4 * crossForm K (v m) (v k) / (1 - (w₁ ^ 2 + w₂ ^ 2)) := fun k m => by
    rw [hv_pair m k]
    simp only [octL, p]
    field_simp [h1mr2_pos.ne']
    ring
  have hp_edge3 : ∀ k, octL w₁ w₂ (k + 3) (p k) = biasEdge w₁ w₂ k / (1 - (w₁ ^ 2 + w₂ ^ 2)) := by
    intro k
    rw [hp_eval_pair k (k + 3), crossForm_symm K hsym (v (k + 3)) (v k), hv_pair k (k + 3),
      oct_chord3_dot k]
    simp only [biasEdge]; ring
  have hp_edge5 : ∀ k, octL w₁ w₂ (k + 5) (p k) =
      biasEdge w₁ w₂ (k + 5) / (1 - (w₁ ^ 2 + w₂ ^ 2)) := by
    intro k
    have hk : k + 5 + 3 = k := by simp [add_assoc]
    rw [hp_eval_pair k (k + 5), hv_pair (k + 5) k]
    have hdot := oct_chord3_dot (k + 5)
    rw [hk] at hdot
    congr 1
    simp only [biasEdge, hk]; linarith
  -- Step 5: Define U (present corners) and I (edges with an interior active vertex)
  let U : Finset (Fin 8) :=
    Finset.univ.filter fun c => ∃ i ∈ active, octL w₁ w₂ c (q i) = 0 ∧ octL w₁ w₂ (c + 1) (q i) = 0
  let I : Finset (Fin 8) :=
    Finset.univ.filter fun j =>
      ∃ i ∈ active, octL w₁ w₂ j (q i) = 0 ∧ ∀ m ≠ j, octL w₁ w₂ m (q i) ≠ 0
  -- Injection bound: I.card + U.card ≤ active.card ≤ Fintype.card σ
  have hIU_le_card : I.card + U.card ≤ Fintype.card σ := by
    classical
    -- Map each element of (I ⊕ U) to a witness i ∈ active, and show it is injective!
    let fI : ∀ j : Fin 8, j ∈ I → σ := fun j hj => (Finset.mem_filter.mp hj).2.choose
    let fU : ∀ c : Fin 8, c ∈ U → σ := fun c hc => (Finset.mem_filter.mp hc).2.choose
    have hfI_spec : ∀ j (hj : j ∈ I), fI j hj ∈ active ∧ octL w₁ w₂ j (q (fI j hj)) = 0 ∧
        ∀ m ≠ j, octL w₁ w₂ m (q (fI j hj)) ≠ 0 := fun j hj =>
      (Finset.mem_filter.mp hj).2.choose_spec
    have hfU_spec : ∀ c (hc : c ∈ U), fU c hc ∈ active ∧ octL w₁ w₂ c (q (fU c hc)) = 0 ∧
        octL w₁ w₂ (c + 1) (q (fU c hc)) = 0 := fun c hc =>
      (Finset.mem_filter.mp hc).2.choose_spec
    let SI : Finset σ := I.attach.image fun j => fI j.1 j.2
    let SU : Finset σ := U.attach.image fun c => fU c.1 c.2
    have hI_inj : SI.card = I.card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro ⟨j₁, h₁⟩ ⟨j₂, h₂⟩ heq
        dsimp only at heq
        apply Subtype.ext
        by_contra hne
        have s1 := hfI_spec j₁ h₁
        have s2 := hfI_spec j₂ h₂
        rw [heq] at s1
        exact s1.2.2 j₂ (Ne.symm hne) s2.2.1
    have hU_inj : SU.card = U.card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ heq
        dsimp only at heq
        apply Subtype.ext
        by_contra hne
        have s1 := hfU_spec c₁ h₁
        have s2 := hfU_spec c₂ h₂
        rw [heq] at s1
        have hq2 := hq_in_P _ s2.1
        have ha := octL_adj_of_both_zero hq2 s1.2.1 s2.2.1
        have hb := octL_adj_of_both_zero hq2 s1.2.2 s2.2.1
        have hc := octL_adj_of_both_zero hq2 s1.2.1 s2.2.2
        rcases ha with h | h | h
        · exact hne h.symm
        · -- c₂ = c₁ + 1, so c₂ + 1 = c₁ + 2 is non-adjacent to c₁!
          rw [h] at hc
          rcases hc with h' | h' | h' <;> (fin_cases c₁ <;> simp at h')
        · -- c₂ = c₁ + 7, so c₂ is distance 6 from c₁ + 1!
          rw [h] at hb
          rcases hb with h' | h' | h' <;> (fin_cases c₁ <;> simp at h')
    have hdisj : Disjoint SI SU := by
      rw [Finset.disjoint_left]
      intro x hxI hxU
      rcases Finset.mem_image.mp hxI with ⟨⟨j, hj⟩, _, rfl⟩
      rcases Finset.mem_image.mp hxU with ⟨⟨c, hc⟩, _, heq⟩
      dsimp only at heq
      have sI := hfI_spec j hj
      have sU := hfU_spec c hc
      rw [heq] at sU
      by_cases hjc : c = j
      · have hne : c + 1 ≠ j := by rw [hjc]; intro h; exact absurd (by simpa using congrArg (· - j) h) (by decide : (1 : Fin 8) ≠ 0)
        exact sI.2.2 (c + 1) hne sU.2.2
      · exact sI.2.2 c hjc sU.2.1
    calc I.card + U.card = SI.card + SU.card := by rw [hI_inj, hU_inj]
      _ = (SI ∪ SU).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ Fintype.card σ := Finset.card_le_univ _
  -- Step 6: Covering properties forced by p_k ∈ conv(q(active))
  have hcorner_in_U : ∀ k c, octL w₁ w₂ c (p k) = 0 → octL w₁ w₂ (c + 1) (p k) = 0 → c ∈ U := by
    intro k c hc0 hc1
    rw [hlam_L k c] at hc0
    rw [hlam_L k (c + 1)] at hc1
    have hsum0 : ∑ i ∈ active, lam k i * (octL w₁ w₂ c (q i) + octL w₁ w₂ (c + 1) (q i)) = 0 := by
      simp only [mul_add, Finset.sum_add_distrib]; linarith
    have hex : ∃ i ∈ active, lam k i ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ i ∈ active, lam k i = 0 := Finset.sum_eq_zero hall
      linarith [hlam_sum k]
    rcases hex with ⟨i, hi, hne⟩
    have hterm : lam k i * (octL w₁ w₂ c (q i) + octL w₁ w₂ (c + 1) (q i)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a ha =>
        mul_nonneg (hlam_nn k a) (add_nonneg (hq_in_P a ha c) (hq_in_P a ha (c + 1)))).mp hsum0 i hi
    have hadd0 : octL w₁ w₂ c (q i) + octL w₁ w₂ (c + 1) (q i) = 0 :=
      (mul_eq_zero.mp hterm).resolve_left hne
    have h1 : octL w₁ w₂ c (q i) = 0 := by linarith [hq_in_P i hi c, hq_in_P i hi (c + 1)]
    have h2 : octL w₁ w₂ (c + 1) (q i) = 0 := by linarith [hq_in_P i hi c, hq_in_P i hi (c + 1)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨i, hi, h1, h2⟩⟩
  have hint_cov : ∀ k, (∀ m ≠ k + 4, octL w₁ w₂ m (p k) ≠ 0) →
      (k + 4) ∈ I ∨ ((k + 4 + 7) ∈ U ∧ (k + 4) ∈ U) := by
    intro k hint
    by_cases hI : k + 4 ∈ I
    · exact Or.inl hI
    · right
      set j := k + 4
      have hLj : ∑ i ∈ active, lam k i * octL w₁ w₂ j (q i) = 0 := by
        rw [← hlam_L k j]; exact hp_antipodal k
      have hpos_on_j : ∀ i ∈ active, lam k i ≠ 0 → octL w₁ w₂ j (q i) = 0 := fun i hi hne => by
        have ht := (Finset.sum_eq_zero_iff_of_nonneg fun a ha =>
          mul_nonneg (hlam_nn k a) (hq_in_P a ha j)).mp hLj i hi
        exact (mul_eq_zero.mp ht).resolve_left hne
      have hpos_corner : ∀ i ∈ active, lam k i ≠ 0 →
          octL w₁ w₂ (j + 7) (q i) = 0 ∨ octL w₁ w₂ (j + 1) (q i) = 0 := fun i hi hne => by
        have h0 := hpos_on_j i hi hne
        have hnotint : ¬ ∀ m ≠ j, octL w₁ w₂ m (q i) ≠ 0 := fun hall =>
          hI (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hi, h0, hall⟩⟩)
        push Not at hnotint
        rcases hnotint with ⟨m, hmj, hm0⟩
        rcases octL_adj_of_both_zero (hq_in_P i hi) h0 hm0 with rfl | rfl | rfl
        · exact absurd rfl hmj
        · exact Or.inr hm0
        · exact Or.inl hm0
      constructor
      · -- Show j + 7 ∈ U (otherwise all active support has L (j + 1) = 0, forcing L (j + 1) (p k) = 0)
        by_contra hnotU
        have hall1 : ∀ i ∈ active, lam k i * octL w₁ w₂ (j + 1) (q i) = 0 := fun i hi => by
          by_cases hne : lam k i = 0
          · rw [hne, zero_mul]
          · rcases hpos_corner i hi hne with h7 | h1
            · exfalso
              have h0 := hpos_on_j i hi hne
              have hj71 : j + 7 + 1 = j := by simp [add_assoc]
              exact hnotU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hi, h7, by rwa [hj71]⟩⟩)
            · rw [h1, mul_zero]
        have hzero1 : octL w₁ w₂ (j + 1) (p k) = 0 := by
          rw [hlam_L k (j + 1)]; exact Finset.sum_eq_zero hall1
        have hne1 : j + 1 ≠ j := fun h =>
          absurd (by simpa using congrArg (· - j) h) (by decide : (1 : Fin 8) ≠ 0)
        exact hint (j + 1) hne1 hzero1
      · -- Show j ∈ U (otherwise all active support has L (j + 7) = 0, forcing L (j + 7) (p k) = 0)
        by_contra hnotU
        have hall7 : ∀ i ∈ active, lam k i * octL w₁ w₂ (j + 7) (q i) = 0 := fun i hi => by
          by_cases hne : lam k i = 0
          · rw [hne, zero_mul]
          · rcases hpos_corner i hi hne with h7 | h1
            · rw [h7, mul_zero]
            · exfalso
              have h0 := hpos_on_j i hi hne
              exact hnotU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hi, h0, h1⟩⟩)
        have hzero7 : octL w₁ w₂ (j + 7) (p k) = 0 := by
          rw [hlam_L k (j + 7)]; exact Finset.sum_eq_zero hall7
        have hne7 : j + 7 ≠ j := fun h =>
          absurd (by simpa using congrArg (· - j) h) (by decide : (7 : Fin 8) ≠ 0)
        exact hint (j + 7) hne7 hzero7
  -- Helper: if biasEdge k ≠ 0 and biasEdge (k + 5) ≠ 0, then p_k is strictly interior to edge k + 4
  have hp_strict_int : ∀ k, biasEdge w₁ w₂ k ≠ 0 → biasEdge w₁ w₂ (k + 5) ≠ 0 →
      ∀ m ≠ k + 4, octL w₁ w₂ m (p k) ≠ 0 := by
    intro k hb1 hb2 m hm h0
    rcases octL_adj_of_both_zero (hp_in_P k) (hp_antipodal k) h0 with rfl | rfl | rfl
    · exact hm rfl
    · have h5 : k + 4 + 1 = k + 5 := by simp [add_assoc]
      rw [h5, hp_edge5 k] at h0
      exact hb2 ((div_eq_zero_iff.mp h0).resolve_right h1mr2_pos.ne')
    · have h3 : k + 4 + 7 = k + 3 := by simp [add_assoc]
      rw [h3, hp_edge3 k] at h0
      exact hb1 ((div_eq_zero_iff.mp h0).resolve_right h1mr2_pos.ne')
  -- Helper: if biasEdge k₀ = 0, then corners k₀ + 3 and k₀ + 7 lie in U
  have hbias_zero_corners : ∀ k₀, biasEdge w₁ w₂ k₀ = 0 → k₀ + 3 ∈ U ∧ k₀ + 7 ∈ U := fun k₀ hk0 => by
    constructor
    · have h3 : octL w₁ w₂ (k₀ + 3) (p k₀) = 0 := by rw [hp_edge3 k₀, hk0, zero_div]
      have h4 : octL w₁ w₂ (k₀ + 3 + 1) (p k₀) = 0 := by
        have : k₀ + 3 + 1 = k₀ + 4 := by simp [add_assoc]
        rw [this]; exact hp_antipodal k₀
      exact hcorner_in_U k₀ (k₀ + 3) h3 h4
    · have h7 : octL w₁ w₂ (k₀ + 7) (p (k₀ + 3)) = 0 := by
        have : k₀ + 3 + 4 = k₀ + 7 := by simp [add_assoc]
        rw [← this]; exact hp_antipodal (k₀ + 3)
      have h8 : octL w₁ w₂ (k₀ + 7 + 1) (p (k₀ + 3)) = 0 := by
        have ha : k₀ + 7 + 1 = k₀ + 3 + 5 := by simp [add_assoc]
        have hb : k₀ + 3 + 5 = k₀ := by simp [add_assoc]
        rw [ha, hp_edge5 (k₀ + 3), hb, hk0, zero_div]
      exact hcorner_in_U (k₀ + 3) (k₀ + 7) h7 h8
  -- Step 7: Combine the three bias-octagon cases!
  constructor
  · rcases biasEdge_zero_cases hF_edges with hnone | ⟨k₀, hk₀, hrest⟩ | ⟨k₀, hk₀, hk₁, hrest⟩
    · -- Case 0: interior of F ⇒ 8 ≤ I.card + U.card
      have hcov : ∀ j ∈ (Finset.univ : Finset (Fin 8)), j ∈ I ∨ (j + 7 ∈ U ∧ j ∈ U) := fun j _ => by
        have h := hint_cov (j + 4) (hp_strict_int (j + 4) (hnone _) (hnone _))
        have hj : j + 4 + 4 = j := by simp [add_assoc]
        simpa [hj] using h
      have h8 := cover_card_ge_of_subset I U Finset.univ ∅ hcov (Finset.empty_subset _) (Finset.disjoint_empty_right _)
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_empty, add_zero] at h8
      omega
    · -- Case 1: interior of edge k₀ of F ⇒ 7 ≤ I.card + U.card
      obtain ⟨_, hc7⟩ := hbias_zero_corners k₀ hk₀
      obtain ⟨hcard6, hdisj⟩ := card_edge_case k₀
      have hcov : ∀ j ∈ (Finset.univ : Finset (Fin 8)) \ {k₀ + 4, k₀ + 7},
          j ∈ I ∨ (j + 7 ∈ U ∧ j ∈ U) := fun j hj => by
        have hj' := Finset.mem_sdiff.mp hj
        have hne4 : j ≠ k₀ + 4 := fun h => hj'.2 (by simp [h])
        have hne7 : j ≠ k₀ + 7 := fun h => hj'.2 (by simp [h])
        have hb1 : biasEdge w₁ w₂ (j + 4) ≠ 0 := hrest (j + 4) fun h =>
          hne4 (by have := congrArg (· + 4) h; simpa [add_assoc] using this)
        have hb2 : biasEdge w₁ w₂ (j + 4 + 5) ≠ 0 := hrest (j + 4 + 5) fun h =>
          hne7 (by have := congrArg (· + 7) h; simpa [add_assoc] using this)
        have h := hint_cov (j + 4) (hp_strict_int (j + 4) hb1 hb2)
        have hj44 : j + 4 + 4 = j := by simp [add_assoc]
        simpa [hj44] using h
      have hM : ({k₀ + 7} : Finset (Fin 8)) ⊆ U := Finset.singleton_subset_iff.mpr hc7
      have h7 := cover_card_ge_of_subset I U _ _ hcov hM hdisj
      rw [hcard6, Finset.card_singleton] at h7
      omega
    · -- Case 2: corner (k₀, k₀ + 1) of F ⇒ 7 ≤ I.card + U.card
      obtain ⟨_, hc7⟩ := hbias_zero_corners k₀ hk₀
      obtain ⟨hc4, hc0⟩ := hbias_zero_corners (k₀ + 1) hk₁
      have hc4' : k₀ + 4 ∈ U := by simpa [add_assoc] using hc4
      have hc0' : k₀ ∈ U := by simpa [add_assoc] using hc0
      obtain ⟨hcard4, hcardM, hdisj⟩ := card_corner_case k₀
      have hcov : ∀ j ∈ (Finset.univ : Finset (Fin 8)) \ {k₀, k₀ + 4, k₀ + 5, k₀ + 7},
          j ∈ I ∨ (j + 7 ∈ U ∧ j ∈ U) := fun j hj => by
        have hj' := Finset.mem_sdiff.mp hj
        have hne0 : j ≠ k₀ := fun h => hj'.2 (by simp [h])
        have hne4 : j ≠ k₀ + 4 := fun h => hj'.2 (by simp [h])
        have hne5 : j ≠ k₀ + 5 := fun h => hj'.2 (by simp [h])
        have hne7 : j ≠ k₀ + 7 := fun h => hj'.2 (by simp [h])
        have hb1 : biasEdge w₁ w₂ (j + 4) ≠ 0 := hrest (j + 4)
          (fun h => hne4 (by have := congrArg (· + 4) h; simpa [add_assoc] using this))
          (fun h => hne5 (by have := congrArg (· + 4) h; simpa [add_assoc] using this))
        have hb2 : biasEdge w₁ w₂ (j + 4 + 5) ≠ 0 := hrest (j + 4 + 5)
          (fun h => hne7 (by have := congrArg (· + 7) h; simpa [add_assoc] using this))
          (fun h => hne0 (by have := congrArg (· + 7) h; simpa [add_assoc] using this))
        have h := hint_cov (j + 4) (hp_strict_int (j + 4) hb1 hb2)
        have hj44 : j + 4 + 4 = j := by simp [add_assoc]
        simpa [hj44] using h
      have hM : ({k₀, k₀ + 4, k₀ + 7} : Finset (Fin 8)) ⊆ U := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl <;> assumption
      have h7 := cover_card_ge_of_subset I U _ _ hcov hM hdisj
      rw [hcard4, hcardM] at h7
      omega
  · -- Unbiased case: w₁ = 0 and w₂ = 0 ⇒ every biasEdge = 1 - √2 / 2 > 0 ⇒ 8 ≤ Fintype.card σ
    intro hunb
    have hw1_0 : w₁ = 0 := by
      change crossForm K (F 0) (G 1) = 0
      rw [hw_flat 0, ← hw_flat 1]; exact hunb 1
    have hw2_0 : w₂ = 0 := by
      change crossForm K (F 0) (G 3) = 0
      rw [hw_flat 0, ← hw_flat 3]; exact hunb 3
    have hnone : ∀ k, biasEdge w₁ w₂ k ≠ 0 := fun k => by
      simp only [biasEdge, hw1_0, hw2_0, zero_mul, add_zero]
      have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hlt : √2 < 2 := by nlinarith
      linarith
    have hcov : ∀ j ∈ (Finset.univ : Finset (Fin 8)), j ∈ I ∨ (j + 7 ∈ U ∧ j ∈ U) := fun j _ => by
      have h := hint_cov (j + 4) (hp_strict_int (j + 4) (hnone _) (hnone _))
      have hj : j + 4 + 4 = j := by simp [add_assoc]
      simpa [hj] using h
    have h8 := cover_card_ge_of_subset I U Finset.univ ∅ hcov (Finset.empty_subset _) (Finset.disjoint_empty_right _)
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_empty, add_zero] at h8
    omega

/-- **Exact minimum boundary dimension (`N_min ≥ 7`)** at `S = 2√2` for any rank of `K` and any marginals. -/
theorem tsirelson_boundary_dim_ge_seven (K : σ → σ → ℝ)
    (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ h : σ → ℝ, 0 ≤ crossForm K h h)
    (hnn : ∀ i j, 0 ≤ K i j)
    (M_pos M_neg : Fin 4 → σ → ℝ)
    (hMp : ∀ x i, 0 ≤ M_pos x i) (hMn : ∀ x i, 0 ≤ M_neg x i)
    (hflat : ∀ x y, crossForm K (M_pos x + M_neg x) (M_pos y + M_neg y) = 1)
    (hTsir : crossForm K (M_pos 0 - M_neg 0) (M_pos 1 - M_neg 1)
      - crossForm K (M_pos 0 - M_neg 0) (M_pos 3 - M_neg 3)
      + crossForm K (M_pos 2 - M_neg 2) (M_pos 1 - M_neg 1)
      + crossForm K (M_pos 2 - M_neg 2) (M_pos 3 - M_neg 3) = 2 * √2) :
    7 ≤ Fintype.card σ :=
  (tsirelson_boundary_dim_bounds K hsym hpsd hnn M_pos M_neg hMp hMn hflat hTsir).1

/-- **Exact minimum unbiased boundary dimension (`N_min ≥ 8`)** at `S = 2√2` for any rank of `K`. -/
theorem tsirelson_boundary_dim_ge_eight_of_unbiased (K : σ → σ → ℝ)
    (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ h : σ → ℝ, 0 ≤ crossForm K h h)
    (hnn : ∀ i j, 0 ≤ K i j)
    (M_pos M_neg : Fin 4 → σ → ℝ)
    (hMp : ∀ x i, 0 ≤ M_pos x i) (hMn : ∀ x i, 0 ≤ M_neg x i)
    (hflat : ∀ x y, crossForm K (M_pos x + M_neg x) (M_pos y + M_neg y) = 1)
    (hunb : ∀ x, crossForm K (M_pos x + M_neg x) (M_pos x - M_neg x) = 0)
    (hTsir : crossForm K (M_pos 0 - M_neg 0) (M_pos 1 - M_neg 1)
      - crossForm K (M_pos 0 - M_neg 0) (M_pos 3 - M_neg 3)
      + crossForm K (M_pos 2 - M_neg 2) (M_pos 1 - M_neg 1)
      + crossForm K (M_pos 2 - M_neg 2) (M_pos 3 - M_neg 3) = 2 * √2) :
    8 ≤ Fintype.card σ :=
  (tsirelson_boundary_dim_bounds K hsym hpsd hnn M_pos M_neg hMp hMn hflat hTsir).2 hunb

end MainBoundaryDim

section CompactStrictGap

/-! ### Normalization and compactness: `S_max(N) < 2√2` strictly for `N ≤ 6` (and `N ≤ 7` unbiased) -/

/-- CHSH objective on a triple `(K, M_pos, M_neg)` on `Fin N`. -/
def chshVal {N : ℕ}
    (x : (Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ)) : ℝ :=
  crossForm x.1 (x.2.1 0 - x.2.2 0) (x.2.1 1 - x.2.2 1)
  - crossForm x.1 (x.2.1 0 - x.2.2 0) (x.2.1 3 - x.2.2 3)
  + crossForm x.1 (x.2.1 2 - x.2.2 2) (x.2.1 1 - x.2.2 1)
  + crossForm x.1 (x.2.1 2 - x.2.2 2) (x.2.1 3 - x.2.2 3)

/-- Compact normalized parameter set of flat-`Z` reflection-positive mirror laws on `Fin N`:
every entry of `K`, `M_pos`, `M_neg` lies in `[0, 1]`. -/
def NormRPSet (N : ℕ) :
    Set ((Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ)) :=
  { p | (∀ i j, p.1 i j ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x i, p.2.1 x i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x i, p.2.2 x i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ i j, p.1 i j = p.1 j i) ∧
        (∀ h : Fin N → ℝ, 0 ≤ crossForm p.1 h h) ∧
        (∀ x y, crossForm p.1 (p.2.1 x + p.2.2 x) (p.2.1 y + p.2.2 y) = 1) }

/-- Unbiased subset of `NormRPSet N`. -/
def NormRPUnbiasedSet (N : ℕ) :
    Set ((Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ)) :=
  { p | p ∈ NormRPSet N ∧ ∀ x, crossForm p.1 (p.2.1 x + p.2.2 x) (p.2.1 x - p.2.2 x) = 0 }

/-- Every flat-`Z` reflection-positive mirror law on `Fin N` rescales into `NormRPSet N` with
identical bilinear pairings (in particular identical CHSH value and marginal biases). -/
lemma exists_normalized_rp {N : ℕ} (K : Fin N → Fin N → ℝ)
    (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ h : Fin N → ℝ, 0 ≤ crossForm K h h)
    (hnn : ∀ i j, 0 ≤ K i j)
    (M_pos M_neg : Fin 4 → Fin N → ℝ)
    (hMp : ∀ x i, 0 ≤ M_pos x i) (hMn : ∀ x i, 0 ≤ M_neg x i)
    (hflat : ∀ x y, crossForm K (M_pos x + M_neg x) (M_pos y + M_neg y) = 1) :
    ∃ p ∈ NormRPSet N,
      chshVal p = chshVal (K, M_pos, M_neg) ∧
      ∀ x, crossForm p.1 (p.2.1 x + p.2.2 x) (p.2.1 x - p.2.2 x) =
           crossForm K (M_pos x + M_neg x) (M_pos x - M_neg x) := by
  classical
  have hK_cs : ∀ i j, (K i j) ^ 2 ≤ K i i * K j j := fun i j => by
    have h := crossForm_cauchy_schwarz K hsym hpsd (Pi.single i 1) (Pi.single j 1)
    simpa only [crossForm_single] using h
  have hK_zero : ∀ i j, K i i = 0 → K i j = 0 := fun i j hi => by
    have h := hK_cs i j; rw [hi, zero_mul] at h
    exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
  let s : Fin N → ℝ := fun i => √(K i i)
  let K' : Fin N → Fin N → ℝ := fun i j =>
    if 0 < K i i ∧ 0 < K j j then K i j / (s i * s j) else 0
  let Mp' : Fin 4 → Fin N → ℝ := fun x i => M_pos x i * s i
  let Mn' : Fin 4 → Fin N → ℝ := fun x i => M_neg x i * s i
  have hK'_sym : ∀ i j, K' i j = K' j i := fun i j => by
    simp only [K']; split_ifs with h1 h2 h2
    · rw [hsym i j, mul_comm (s i)]
    · exact absurd ⟨h1.2, h1.1⟩ h2
    · exact absurd ⟨h2.2, h2.1⟩ h1
    · rfl
  have hK'_icc : ∀ i j, K' i j ∈ Set.Icc (0 : ℝ) 1 := fun i j => by
    simp only [K', Set.mem_Icc]
    split_ifs with h
    · have hs1 : 0 < s i := Real.sqrt_pos.mpr h.1
      have hs2 : 0 < s j := Real.sqrt_pos.mpr h.2
      constructor
      · exact div_nonneg (hnn i j) (mul_pos hs1 hs2).le
      · rw [div_le_one (mul_pos hs1 hs2)]
        have hsq : (K i j) ^ 2 ≤ (s i * s j) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (hnn i i), Real.sq_sqrt (hnn j j)]
          exact hK_cs i j
        nlinarith [hnn i j, mul_pos hs1 hs2]
    · norm_num
  have hK'_psd : ∀ h : Fin N → ℝ, 0 ≤ crossForm K' h h := fun h => by
    let h' : Fin N → ℝ := fun i => if 0 < K i i then h i / s i else 0
    have heq : crossForm K' h h = crossForm K h' h' := by
      unfold crossForm
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [K', h']
      by_cases hi : 0 < K i i <;> by_cases hj : 0 < K j j <;> simp [hi, hj]
      ring
    rw [heq]; exact hpsd h'
  have hform_eq : ∀ f g : Fin N → ℝ,
      crossForm K' (fun i => f i * s i) (fun i => g i * s i) = crossForm K f g := fun f g => by
    unfold crossForm
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [K']
    by_cases hi : 0 < K i i
    · by_cases hj : 0 < K j j
      · simp only [hi, hj, and_self, ↓reduceIte]
        have hs1 : s i ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
        have hs2 : s j ≠ 0 := (Real.sqrt_pos.mpr hj).ne'
        field_simp [hs1, hs2]
      · simp only [hi, hj, and_false, ↓reduceIte, mul_zero, zero_mul]
        have hj0 : K j j = 0 := le_antisymm (not_lt.mp hj) (hnn j j)
        have hK0 : K i j = 0 := by rw [hsym i j]; exact hK_zero j i hj0
        rw [hK0, mul_zero, zero_mul]
    · simp only [hi, false_and, ↓reduceIte, mul_zero, zero_mul]
      have hi0 : K i i = 0 := le_antisymm (not_lt.mp hi) (hnn i i)
      rw [hK_zero i j hi0, mul_zero, zero_mul]
  have hF'_eq : ∀ x, Mp' x + Mn' x = fun i => (M_pos x + M_neg x) i * s i := fun x => by
    ext i; simp only [Mp', Mn', Pi.add_apply]; ring
  have hG'_eq : ∀ x, Mp' x - Mn' x = fun i => (M_pos x - M_neg x) i * s i := fun x => by
    ext i; simp only [Mp', Mn', Pi.sub_apply]; ring
  have hflat' : ∀ x y, crossForm K' (Mp' x + Mn' x) (Mp' y + Mn' y) = 1 := fun x y => by
    rw [hF'_eq x, hF'_eq y, hform_eq, hflat x y]
  have hterm_le_form : ∀ (f : Fin N → ℝ), (∀ j, 0 ≤ f j) → ∀ i,
      f i * K' i i * f i ≤ crossForm K' f f := fun f hf i => by
    unfold crossForm
    have h1 : f i * K' i i * f i ≤ ∑ j, f i * K' i j * f j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (mul_nonneg (hf i) (hK'_icc i j).1) (hf j))
        (Finset.mem_univ i)
    exact h1.trans (Finset.single_le_sum
      (fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hf a) (hK'_icc a b).1) (hf b))
      (Finset.mem_univ i))
  have hF'_le_one : ∀ x i, Mp' x i + Mn' x i ≤ 1 := fun x i => by
    have hnn_p : 0 ≤ Mp' x i := mul_nonneg (hMp x i) (Real.sqrt_nonneg _)
    have hnn_n : 0 ≤ Mn' x i := mul_nonneg (hMn x i) (Real.sqrt_nonneg _)
    by_cases hi : 0 < K i i
    · have hdiag : K' i i = 1 := by
        simp only [K', hi, and_self, ↓reduceIte]
        rw [Real.mul_self_sqrt (hnn i i), div_self hi.ne']
      have hterm := hterm_le_form (Mp' x + Mn' x)
        (fun j => add_nonneg (mul_nonneg (hMp x j) (Real.sqrt_nonneg _))
          (mul_nonneg (hMn x j) (Real.sqrt_nonneg _))) i
      simp only [Pi.add_apply, hdiag, mul_one] at hterm
      rw [hflat' x x] at hterm
      nlinarith
    · have hi0 : K i i = 0 := le_antisymm (not_lt.mp hi) (hnn i i)
      simp only [Mp', Mn', s, hi0, Real.sqrt_zero, mul_zero]; norm_num
  have hMp'_icc : ∀ x i, Mp' x i ∈ Set.Icc (0 : ℝ) 1 := fun x i => by
    have hnn_p : 0 ≤ Mp' x i := mul_nonneg (hMp x i) (Real.sqrt_nonneg _)
    have hnn_n : 0 ≤ Mn' x i := mul_nonneg (hMn x i) (Real.sqrt_nonneg _)
    exact ⟨hnn_p, by linarith [hF'_le_one x i]⟩
  have hMn'_icc : ∀ x i, Mn' x i ∈ Set.Icc (0 : ℝ) 1 := fun x i => by
    have hnn_p : 0 ≤ Mp' x i := mul_nonneg (hMp x i) (Real.sqrt_nonneg _)
    have hnn_n : 0 ≤ Mn' x i := mul_nonneg (hMn x i) (Real.sqrt_nonneg _)
    exact ⟨hnn_n, by linarith [hF'_le_one x i]⟩
  refine ⟨(K', Mp', Mn'), ⟨hK'_icc, hMp'_icc, hMn'_icc, hK'_sym, hK'_psd, hflat'⟩, ?_, ?_⟩
  · simp only [chshVal, hG'_eq, hform_eq]
  · intro x; rw [hF'_eq x, hG'_eq x, hform_eq]

lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {F : ι → α → ℝ} (hF : ∀ i ∈ s, Continuous (F i)) : Continuous fun a => ∑ i ∈ s, F i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma continuous_crossForm_pair {N : ℕ}
    {f g : ((Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ)) → Fin N → ℝ}
    (hf : ∀ i, Continuous fun p => f p i) (hg : ∀ j, Continuous fun p => g p j) :
    Continuous fun p => crossForm p.1 (f p) (g p) := by
  unfold crossForm
  refine continuous_finset_sum_real Finset.univ fun i _ =>
    continuous_finset_sum_real Finset.univ fun j _ => ?_
  have hKij : Continuous fun p : (Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) =>
      p.1 i j := by fun_prop
  exact ((hf i).mul hKij).mul (hg j)

lemma continuous_chshVal {N : ℕ} : Continuous (@chshVal N) := by
  have hG : ∀ x i, Continuous fun p : (Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) =>
      (p.2.1 x - p.2.2 x) i := fun x i => by
    simp only [Pi.sub_apply]; fun_prop
  unfold chshVal
  exact (((continuous_crossForm_pair (hG 0) (hG 1)).sub
    (continuous_crossForm_pair (hG 0) (hG 3))).add
    (continuous_crossForm_pair (hG 2) (hG 1))).add
    (continuous_crossForm_pair (hG 2) (hG 3))

lemma isCompact_normRPSet (N : ℕ) : IsCompact (NormRPSet N) := by
  let Box : Set ((Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ)) :=
    (Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) ×ˢ
    ((Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) ×ˢ
     (Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1))
  have hBox : IsCompact Box :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
       (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc))
  have hsub : NormRPSet N ⊆ Box := fun p hp =>
    ⟨fun i _ j _ => hp.1 i j, fun x _ i _ => hp.2.1 x i, fun x _ i _ => hp.2.2.1 x i⟩
  have hclosed : IsClosed (NormRPSet N) := by
    have hKij : ∀ i j, Continuous fun p : (Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) =>
        p.1 i j := fun i j => by fun_prop
    have hMp : ∀ x i, Continuous fun p : (Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) =>
        p.2.1 x i := fun x i => by fun_prop
    have hMn : ∀ x i, Continuous fun p : (Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) =>
        p.2.2 x i := fun x i => by fun_prop
    have hF : ∀ x i, Continuous fun p : (Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) =>
        (p.2.1 x + p.2.2 x) i := fun x i => by simp only [Pi.add_apply]; fun_prop
    have hc1 : IsClosed { p : (Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) |
        ∀ i j, p.1 i j ∈ Set.Icc (0 : ℝ) 1 } := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_Icc.preimage (hKij i j)
    have hc2 : IsClosed { p : (Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) |
        ∀ x i, p.2.1 x i ∈ Set.Icc (0 : ℝ) 1 } := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun i => isClosed_Icc.preimage (hMp x i)
    have hc3 : IsClosed { p : (Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) |
        ∀ x i, p.2.2 x i ∈ Set.Icc (0 : ℝ) 1 } := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun i => isClosed_Icc.preimage (hMn x i)
    have hc4 : IsClosed { p : (Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) |
        ∀ i j, p.1 i j = p.1 j i } := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hKij i j) (hKij j i)
    have hc5 : IsClosed { p : (Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) |
        ∀ h : Fin N → ℝ, 0 ≤ crossForm p.1 h h } := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun h =>
        isClosed_le continuous_const (continuous_crossForm_pair (fun _ => continuous_const) (fun _ => continuous_const))
    have hc6 : IsClosed { p : (Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) |
        ∀ x y, crossForm p.1 (p.2.1 x + p.2.2 x) (p.2.1 y + p.2.2 y) = 1 } := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_eq (continuous_crossForm_pair (hF x) (hF y)) continuous_const
    exact hc1.inter (hc2.inter (hc3.inter (hc4.inter (hc5.inter hc6))))
  exact hBox.of_isClosed_subset hclosed hsub

lemma isCompact_normRPUnbiasedSet (N : ℕ) : IsCompact (NormRPUnbiasedSet N) := by
  have hF : ∀ x i, Continuous fun p : (Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) =>
      (p.2.1 x + p.2.2 x) i := fun x i => by simp only [Pi.add_apply]; fun_prop
  have hG : ∀ x i, Continuous fun p : (Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) =>
      (p.2.1 x - p.2.2 x) i := fun x i => by simp only [Pi.sub_apply]; fun_prop
  have hcl : IsClosed { p : (Fin N → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) × (Fin 4 → Fin N → ℝ) |
      ∀ x, crossForm p.1 (p.2.1 x + p.2.2 x) (p.2.1 x - p.2.2 x) = 0 } := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_eq (continuous_crossForm_pair (hF x) (hG x)) continuous_const
  exact (isCompact_normRPSet N).inter_right hcl

/-- **Strict Tsirelson gap for `N ≤ 6` (any rank of `K`, any marginals):**
for every `N ≤ 6`, there exists `δ > 0` such that every flat-`Z` reflection-positive mirror law
on `Fin N` obeys `S ≤ 2√2 - δ`. -/
theorem strict_tsirelson_gap_of_le_six {N : ℕ} (hN : N ≤ 6) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (K : Fin N → Fin N → ℝ),
        (∀ i j, K i j = K j i) →
        (∀ h, 0 ≤ crossForm K h h) →
        (∀ i j, 0 ≤ K i j) →
        ∀ (M_pos M_neg : Fin 4 → Fin N → ℝ),
          (∀ x i, 0 ≤ M_pos x i) → (∀ x i, 0 ≤ M_neg x i) →
          (∀ x y, crossForm K (M_pos x + M_neg x) (M_pos y + M_neg y) = 1) →
          chshVal (K, M_pos, M_neg) ≤ 2 * √2 - δ := by
  by_cases hne : (NormRPSet N).Nonempty
  · obtain ⟨p_max, hp_mem, hp_max⟩ :=
      (isCompact_normRPSet N).exists_isMaxOn hne continuous_chshVal.continuousOn
    have hle : chshVal p_max ≤ 2 * √2 := by
      have hG_abs : ∀ x i, |(p_max.2.1 x - p_max.2.2 x) i| ≤ (p_max.2.1 x + p_max.2.2 x) i := by
        intro x i; simp only [Pi.sub_apply, Pi.add_apply]; rw [abs_le]
        constructor <;> linarith [(hp_mem.2.1 x i).1, (hp_mem.2.2.1 x i).1]
      have hbound := reflection_positive_chsh_le p_max.1 hp_mem.2.2.2.1 hp_mem.2.2.2.2.1
        (fun i j => (hp_mem.1 i j).1)
        (fun x => p_max.2.1 x + p_max.2.2 x) (fun x => p_max.2.1 x - p_max.2.2 x)
        hG_abs hp_mem.2.2.2.2.2 0 2 1 3
      simp only [hp_mem.2.2.2.2.2, div_one] at hbound
      exact (le_abs_self _).trans hbound
    have hlt : chshVal p_max < 2 * √2 := lt_of_le_of_ne hle fun heq => by
      have hge := tsirelson_boundary_dim_ge_seven p_max.1 hp_mem.2.2.2.1 hp_mem.2.2.2.2.1
        (fun i j => (hp_mem.1 i j).1) p_max.2.1 p_max.2.2
        (fun x i => (hp_mem.2.1 x i).1) (fun x i => (hp_mem.2.2.1 x i).1)
        hp_mem.2.2.2.2.2 heq
      simp only [Fintype.card_fin] at hge
      omega
    refine ⟨2 * √2 - chshVal p_max, by linarith, fun K hsym hpsd hnn Mp Mn hMp hMn hflat => ?_⟩
    obtain ⟨p, hp, hchsh, _⟩ := exists_normalized_rp K hsym hpsd hnn Mp Mn hMp hMn hflat
    have hle_max : chshVal p ≤ chshVal p_max := hp_max hp
    linarith
  · refine ⟨1, by norm_num, fun K hsym hpsd hnn Mp Mn hMp hMn hflat => ?_⟩
    obtain ⟨p, hp, _, _⟩ := exists_normalized_rp K hsym hpsd hnn Mp Mn hMp hMn hflat
    exact absurd ⟨p, hp⟩ hne

/-- **Strict Tsirelson gap for unbiased `N ≤ 7` (any rank of `K`):**
for every `N ≤ 7`, there exists `δ > 0` such that every unbiased flat-`Z` reflection-positive
mirror law on `Fin N` obeys `S ≤ 2√2 - δ`. -/
theorem strict_tsirelson_gap_unbiased_of_le_seven {N : ℕ} (hN : N ≤ 7) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (K : Fin N → Fin N → ℝ),
        (∀ i j, K i j = K j i) →
        (∀ h, 0 ≤ crossForm K h h) →
        (∀ i j, 0 ≤ K i j) →
        ∀ (M_pos M_neg : Fin 4 → Fin N → ℝ),
          (∀ x i, 0 ≤ M_pos x i) → (∀ x i, 0 ≤ M_neg x i) →
          (∀ x y, crossForm K (M_pos x + M_neg x) (M_pos y + M_neg y) = 1) →
          (∀ x, crossForm K (M_pos x + M_neg x) (M_pos x - M_neg x) = 0) →
          chshVal (K, M_pos, M_neg) ≤ 2 * √2 - δ := by
  by_cases hne : (NormRPUnbiasedSet N).Nonempty
  · obtain ⟨p_max, hp_mem, hp_max⟩ :=
      (isCompact_normRPUnbiasedSet N).exists_isMaxOn hne continuous_chshVal.continuousOn
    have hle : chshVal p_max ≤ 2 * √2 := by
      have hG_abs : ∀ x i, |(p_max.2.1 x - p_max.2.2 x) i| ≤ (p_max.2.1 x + p_max.2.2 x) i := by
        intro x i; simp only [Pi.sub_apply, Pi.add_apply]; rw [abs_le]
        constructor <;> linarith [(hp_mem.1.2.1 x i).1, (hp_mem.1.2.2.1 x i).1]
      have hbound := reflection_positive_chsh_le p_max.1 hp_mem.1.2.2.2.1 hp_mem.1.2.2.2.2.1
        (fun i j => (hp_mem.1.1 i j).1)
        (fun x => p_max.2.1 x + p_max.2.2 x) (fun x => p_max.2.1 x - p_max.2.2 x)
        hG_abs hp_mem.1.2.2.2.2.2 0 2 1 3
      simp only [hp_mem.1.2.2.2.2.2, div_one] at hbound
      exact (le_abs_self _).trans hbound
    have hlt : chshVal p_max < 2 * √2 := lt_of_le_of_ne hle fun heq => by
      have hge := tsirelson_boundary_dim_ge_eight_of_unbiased p_max.1
        hp_mem.1.2.2.2.1 hp_mem.1.2.2.2.2.1 (fun i j => (hp_mem.1.1 i j).1)
        p_max.2.1 p_max.2.2
        (fun x i => (hp_mem.1.2.1 x i).1) (fun x i => (hp_mem.1.2.2.1 x i).1)
        hp_mem.1.2.2.2.2.2 hp_mem.2 heq
      simp only [Fintype.card_fin] at hge
      omega
    refine ⟨2 * √2 - chshVal p_max, by linarith, fun K hsym hpsd hnn Mp Mn hMp hMn hflat hunb => ?_⟩
    obtain ⟨p, hp, hchsh, hbias⟩ := exists_normalized_rp K hsym hpsd hnn Mp Mn hMp hMn hflat
    have hpu : p ∈ NormRPUnbiasedSet N := ⟨hp, fun x => by rw [hbias x, hunb x]⟩
    have hle_max : chshVal p ≤ chshVal p_max := hp_max hpu
    linarith
  · refine ⟨1, by norm_num, fun K hsym hpsd hnn Mp Mn hMp hMn hflat hunb => ?_⟩
    obtain ⟨p, hp, _, hbias⟩ := exists_normalized_rp K hsym hpsd hnn Mp Mn hMp hMn hflat
    exact absurd ⟨p, ⟨hp, fun x => by rw [hbias x, hunb x]⟩⟩ hne

end CompactStrictGap

end CorrelationBudget
