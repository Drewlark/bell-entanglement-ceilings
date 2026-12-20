import Mathlib

/-!
# The rotor coupling `1 + V cos Δ` on `N` equally spaced angles is completely positive for `V ≤ t(N)`

`t(N) = 1 / (2 cos²(π/N))`. The factorisation: with `c = cos(π/N)` and the non-negative vectors
`v j i = (c + cos(2π i/N − 2π j/N − π − π/N)) / 2 = 2 sin(π d/N) sin(π (d − 1)/N) / 2`, `d = i − j`,
one has `∑_{j<N} v j i * v j i' = N c²/4 + (N/8) cos(2π(i − i')/N)` for `N ≥ 3`, so
`1 + V cos(2π(i − i')/N) = (1 − 2c²V) · 1 · 1 + (8V/N) ∑_j v j i * v j i'`, a non-negative combination of
non-negative rank-one matrices when `0 ≤ V ≤ t(N)`.

The converse (not completely positive above `t(N)`) is on paper in `NOTE_reflection_positivity.md`.
-/

open Real Finset

namespace BellCeilings.RotorThreshold

/-- Telescoping: `∑_{j<N} cos(a + 2jh) = 0` when `sin h ≠ 0` and `sin(a + (2N−1)h) = sin(a − h)`. -/
lemma sum_cos_arith_eq_zero (N : ℕ) (a h : ℝ) (hh : sin h ≠ 0)
    (hper : sin (a + (2 * N - 1) * h) = sin (a - h)) :
    ∑ j ∈ range N, cos (a + 2 * j * h) = 0 := by
  have key : ∀ j : ℕ, 2 * sin h * cos (a + 2 * j * h) =
      sin (a + (2 * ((j + 1 : ℕ) : ℝ) - 1) * h) - sin (a + (2 * (j : ℝ) - 1) * h) := by
    intro j
    have e1 : a + (2 * ((j + 1 : ℕ) : ℝ) - 1) * h = (a + 2 * j * h) + h := by push_cast; ring
    have e2 : a + (2 * (j : ℝ) - 1) * h = (a + 2 * j * h) - h := by ring
    rw [e1, e2, sin_add, sin_sub]; ring
  have hsum : 2 * sin h * ∑ j ∈ range N, cos (a + 2 * j * h) =
      sin (a + (2 * (N : ℝ) - 1) * h) - sin (a + (2 * ((0 : ℕ) : ℝ) - 1) * h) := by
    rw [mul_sum]
    simp_rw [key]
    exact sum_range_sub (fun j : ℕ => sin (a + (2 * (j : ℝ) - 1) * h)) N
  have h0 : a + (2 * ((0 : ℕ) : ℝ) - 1) * h = a - h := by push_cast; ring
  rw [h0, hper, sub_self] at hsum
  have h2 : (2 * sin h) ≠ 0 := mul_ne_zero two_ne_zero hh
  exact (mul_eq_zero.mp hsum).resolve_left h2

lemma sum_cos_step1 (N : ℕ) (hN : 2 ≤ N) (a : ℝ) :
    ∑ j ∈ range N, cos (a - 2 * π * j / N) = 0 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hh : sin (-(π / N)) ≠ 0 := by
    rw [sin_neg, neg_ne_zero]
    apply ne_of_gt
    apply sin_pos_of_pos_of_lt_pi (div_pos pi_pos hNpos)
    rw [div_lt_iff₀ hNpos]
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [pi_pos]
  have hper : sin (a + (2 * N - 1) * (-(π / N))) = sin (a - (-(π / N))) := by
    have : a + (2 * N - 1) * (-(π / N)) = (a - (-(π / N))) + ((-1 : ℤ) : ℝ) * (2 * π) := by
      field_simp; push_cast; ring
    rw [this, sin_add_int_mul_two_pi]
  have := sum_cos_arith_eq_zero N a (-(π / N)) hh hper
  rw [← this]
  apply sum_congr rfl
  intro j _
  congr 1
  field_simp
  ring

lemma sum_cos_step2 (N : ℕ) (hN : 3 ≤ N) (a : ℝ) :
    ∑ j ∈ range N, cos (a - 4 * π * j / N) = 0 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hh : sin (-(2 * π / N)) ≠ 0 := by
    rw [sin_neg, neg_ne_zero]
    apply ne_of_gt
    apply sin_pos_of_pos_of_lt_pi (div_pos (by linarith [pi_pos]) hNpos)
    rw [div_lt_iff₀ hNpos]
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [pi_pos]
  have hper : sin (a + (2 * N - 1) * (-(2 * π / N))) = sin (a - (-(2 * π / N))) := by
    have : a + (2 * N - 1) * (-(2 * π / N)) = (a - (-(2 * π / N))) + ((-2 : ℤ) : ℝ) * (2 * π) := by
      field_simp; push_cast; ring
    rw [this, sin_add_int_mul_two_pi]
  have := sum_cos_arith_eq_zero N a (-(2 * π / N)) hh hper
  rw [← this]
  apply sum_congr rfl
  intro j _
  congr 1
  field_simp
  ring

/-- Phase offset of factor `j` at angle `i`. -/
noncomputable def ang (N i : ℕ) : ℝ := 2 * π * i / N - π - π / N

/-- The factor vectors. -/
noncomputable def v (N j i : ℕ) : ℝ := (cos (π / N) + cos (ang N i - 2 * π * j / N)) / 2

lemma v_eq_sin_mul (N j i : ℕ) (hN : 0 < N) :
    v N j i = sin (π * ((i : ℝ) - j) / N) * sin (π * ((i : ℝ) - j - 1) / N) := by
  unfold v ang
  rw [cos_add_cos]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : (π / N + (2 * π * i / N - π - π / N - 2 * π * j / N)) / 2 =
      π * ((i : ℝ) - j) / N - π / 2 := by field_simp; ring
  have e2 : (π / N - (2 * π * i / N - π - π / N - 2 * π * j / N)) / 2 =
      π / 2 - π * ((i : ℝ) - j - 1) / N := by field_simp; ring
  rw [e1, e2, cos_sub_pi_div_two, cos_pi_div_two_sub]
  ring

lemma v_nonneg (N j i : ℕ) (hN : 0 < N) (hi : i < N) (hj : j < N) : 0 ≤ v N j i := by
  rw [v_eq_sin_mul N j i hN]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hiR : (i : ℝ) ≤ N - 1 := by
    have : i + 1 ≤ N := hi
    have : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    push_cast at this; linarith
  have hjR : (j : ℝ) ≤ N - 1 := by
    have : j + 1 ≤ N := hj
    have : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    push_cast at this; linarith
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rcases lt_trichotomy i j with hlt | heq | hgt
  · -- d = i - j ≤ -1: both sines are ≤ 0
    have hd : (i : ℝ) - j ≤ -1 := by
      have : i + 1 ≤ j := hlt
      have : ((i + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast this
      push_cast at this; linarith
    apply mul_nonneg_of_nonpos_of_nonpos
    · apply sin_nonpos_of_nonpos_of_neg_pi_le
      · apply div_nonpos_of_nonpos_of_nonneg _ hNpos.le
        nlinarith [pi_pos]
      · rw [le_div_iff₀ hNpos]; nlinarith [pi_pos]
    · apply sin_nonpos_of_nonpos_of_neg_pi_le
      · apply div_nonpos_of_nonpos_of_nonneg _ hNpos.le
        nlinarith [pi_pos]
      · rw [le_div_iff₀ hNpos]; nlinarith [pi_pos]
  · subst heq
    simp
  · -- d = i - j ≥ 1: both sines are ≥ 0
    have hd : (1 : ℝ) ≤ (i : ℝ) - j := by
      have : j + 1 ≤ i := hgt
      have : ((j + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast this
      push_cast at this; linarith
    apply mul_nonneg
    · apply sin_nonneg_of_nonneg_of_le_pi
      · apply div_nonneg _ hNpos.le; nlinarith [pi_pos]
      · rw [div_le_iff₀ hNpos]; nlinarith [pi_pos]
    · apply sin_nonneg_of_nonneg_of_le_pi
      · apply div_nonneg _ hNpos.le; nlinarith [pi_pos]
      · rw [div_le_iff₀ hNpos]; nlinarith [pi_pos]

/-- The Gram identity behind the factorisation at the threshold. -/
lemma sum_v_mul_v (N : ℕ) (hN : 3 ≤ N) (i i' : ℕ) :
    ∑ j ∈ range N, v N j i * v N j i' =
      N * cos (π / N) ^ 2 / 4 + N / 8 * cos (2 * π * ((i : ℝ) - i') / N) := by
  have expand : ∀ j ∈ range N, v N j i * v N j i' =
      cos (π / N) ^ 2 / 4 + cos (π / N) / 4 * cos (ang N i - 2 * π * j / N)
      + cos (π / N) / 4 * cos (ang N i' - 2 * π * j / N)
      + cos (ang N i - ang N i') / 8 + cos (ang N i + ang N i' - 4 * π * j / N) / 8 := by
    intro j _
    unfold v
    have e1 : ang N i - ang N i' = (ang N i - 2 * π * j / N) - (ang N i' - 2 * π * j / N) := by ring
    have e2 : ang N i + ang N i' - 4 * π * j / N =
        (ang N i - 2 * π * j / N) + (ang N i' - 2 * π * j / N) := by ring
    rw [e1, e2]
    generalize ang N i - 2 * π * j / N = A
    generalize ang N i' - 2 * π * j / N = B
    rw [cos_sub A B, cos_add A B]
    ring
  rw [sum_congr rfl expand]
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_range, nsmul_eq_mul]
  rw [sum_cos_step1 N (by omega), sum_cos_step1 N (by omega), sum_cos_step2 N hN]
  have hang : ang N i - ang N i' = 2 * π * ((i : ℝ) - i') / N := by unfold ang; field_simp; ring
  rw [hang]
  ring

/-- **Lower bound (Lean).** For `N ≥ 3` and `0 ≤ V ≤ 1/(2 cos²(π/N))`, the matrix `1 + V cos(2π(i − i')/N)`
on `N` equally spaced angles is a sum of `N + 1` non-negative rank-one matrices `w l ⊗ w l`, with `w l i ≥ 0`
for every angle index `i < N`. -/
theorem rotor_cp_le_threshold (N : ℕ) (hN : 3 ≤ N) (V : ℝ) (hV0 : 0 ≤ V)
    (hV : V ≤ 1 / (2 * cos (π / N) ^ 2)) :
    ∃ w : ℕ → ℕ → ℝ, (∀ l i, l < N + 1 → i < N → 0 ≤ w l i) ∧
      ∀ i i' : ℕ, 1 + V * cos (2 * π * ((i : ℝ) - i') / N) =
        ∑ l ∈ range (N + 1), w l i * w l i' := by
  set c := cos (π / N)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hc2 : 0 < 2 * c ^ 2 := by
    have : 0 < c := by
      apply cos_pos_of_mem_Ioo
      constructor
      · have : 0 < π / N := div_pos pi_pos hNpos
        linarith [pi_pos]
      · rw [div_lt_div_iff₀ hNpos two_pos]
        have : (3 : ℝ) ≤ N := by exact_mod_cast hN
        nlinarith [pi_pos]
    positivity
  have hrest : 0 ≤ 1 - 2 * c ^ 2 * V := by
    rw [le_div_iff₀ hc2] at hV; linarith
  refine ⟨fun l i => if l = 0 then Real.sqrt (1 - 2 * c ^ 2 * V) else Real.sqrt (8 * V / N) * v N (l - 1) i,
    ?_, ?_⟩
  · intro l i hl' hi
    by_cases hl : l = 0
    · simp [hl, Real.sqrt_nonneg]
    · simp only [hl, ite_false]
      apply mul_nonneg (Real.sqrt_nonneg _)
      exact v_nonneg N (l - 1) i (by omega) hi (by omega)
  · intro i i'
    rw [sum_range_succ']
    simp only [ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have hs1 : Real.sqrt (1 - 2 * c ^ 2 * V) * Real.sqrt (1 - 2 * c ^ 2 * V) = 1 - 2 * c ^ 2 * V :=
      Real.mul_self_sqrt hrest
    have hs2 : Real.sqrt (8 * V / N) * Real.sqrt (8 * V / N) = 8 * V / N :=
      Real.mul_self_sqrt (by positivity)
    have : ∀ j ∈ range N, Real.sqrt (8 * V / N) * v N j i * (Real.sqrt (8 * V / N) * v N j i') =
        8 * V / N * (v N j i * v N j i') := by
      intro j _; rw [mul_mul_mul_comm, hs2]
    rw [sum_congr rfl this, ← mul_sum, sum_v_mul_v N hN i i', hs1]
    field_simp
    ring

end BellCeilings.RotorThreshold
