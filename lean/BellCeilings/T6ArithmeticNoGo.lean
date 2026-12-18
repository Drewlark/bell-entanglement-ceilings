import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Arithmetic No-Go for Exact Determinism in the Free T6 Quantum Cellular Automaton

This file formalizes the T6 Arithmetic No-Go Theorem (`NOTE_t6_arithmetic_nogo.md`):
1. Exact trace polynomials `T₁` and `T₂` of the single-wall brickwork matrix `W = G_odd G_even`
   and their `N`-independent elimination identity.
2. **Part 1 (`t6_rational_nogo`):** For every rational `c = a/d` with `d ≥ 2` (in particular every
   rational `c ∈ (-1, 1) \ {0}`) and every `N : ℕ`, at least one of `T₁ N c` and `T₂ N c` is not
   an integer.
3. **Part 2 (`t6_conjugate_N_bound` and `t6_sqrt2_minus_1_unique`):** For any algebraic-integer
   cosine with a conjugate `c̃` of modulus `r = |c̃| > 1`, finite order of `W` forces
   `N ≤ (r + 1) / (r - 1)`. In particular, for `c = √2 - 1` (`r = √2 + 1`), `N = 2` is the
   unique integer `N ≥ 2` allowed.
4. Explicit matrix verification of `Tr(W) = T₁` and `Tr(W²) = T₂` for the brickwork matrices
   `G_even, G_odd ∈ SO(N + 1)`.
-/

namespace BellCeilings.T6

/-- Single-wall trace `T₁(N, c) = (N - 1) c² + 2 c` for `N ≥ 2`. -/
def T₁ {R : Type*} [Ring R] (N : ℕ) (c : R) : R :=
  ((N : R) - 1) * c ^ 2 + 2 * c

/-- Squared single-wall trace `T₂(N, c) = (3N - 5) c⁴ + 4 c³ - (2N - 6) c² - 4 c` for `N ≥ 2`. -/
def T₂ {R : Type*} [Ring R] (N : ℕ) (c : R) : R :=
  (3 * (N : R) - 5) * c ^ 4 + 4 * c ^ 3 - (2 * (N : R) - 6) * c ^ 2 - 4 * c

/-- The `N`-independent elimination identity `T₂ + 2 T₁ = c² (3 T₁ + 4 - 2 c - 2 c²)`. -/
theorem elimination_identity {R : Type*} [CommRing R] (N : ℕ) (c : R) :
    T₂ N c + 2 * T₁ N c = c ^ 2 * (3 * T₁ N c + 4 - 2 * c - 2 * c ^ 2) := by
  unfold T₁ T₂
  ring

/-- **Part 1 (Rational cosines — exact arithmetic obstruction):**
For every non-integer rational `c` (`c.den ≥ 2`) and every `N : ℕ`, `T₁ N c` and `T₂ N c`
cannot both be integers. -/
theorem t6_rational_nogo (N : ℕ) (c : ℚ) (hd : 2 ≤ c.den) :
    ¬ (∃ m₁ m₂ : ℤ, T₁ N c = (m₁ : ℚ) ∧ T₂ N c = (m₂ : ℚ)) := by
  rintro ⟨m₁, m₂, h₁, h₂⟩
  have helim := elimination_identity N c
  rw [h₁, h₂] at helim
  -- Write c = a / d with a = c.num, d = c.den, coprime.
  set a : ℤ := c.num
  set d : ℕ := c.den
  have hd_pos : 0 < d := c.den_pos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  have hc : c = (a : ℚ) / (d : ℚ) := (Rat.num_div_den c).symm
  -- Clear denominators by multiplying helim by d^4.
  have hclear_q :
      ((d : ℤ) ^ 4 * (m₂ + 2 * m₁) : ℚ) =
      (a ^ 2 * ((3 * m₁ + 4) * (d : ℤ) ^ 2 - 2 * a * (d : ℤ) - 2 * a ^ 2) : ℚ) := by
    have hmul := congrArg (fun x : ℚ => x * (d : ℚ) ^ 4) helim
    rw [hc] at hmul
    have hd4 : (d : ℚ) ^ 4 ≠ 0 := pow_ne_zero 4 hd_ne
    push_cast
    field_simp [hd_ne] at hmul ⊢
    linarith
  have hclear :
      (d : ℤ) ^ 4 * (m₂ + 2 * m₁) =
      a ^ 2 * ((3 * m₁ + 4) * (d : ℤ) ^ 2 - 2 * a * (d : ℤ) - 2 * a ^ 2) := by
    exact_mod_cast hclear_q
  -- Choose a prime divisor p of d ≥ 2.
  obtain ⟨p, hp_prime, hp_dvd_d⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
  have hp_dvd_dz : (p : ℤ) ∣ (d : ℤ) := Int.ofNat_dvd.mpr hp_dvd_d
  -- Since c is in lowest terms, gcd(a.natAbs, d) = 1, so p ∤ a.
  have hcop : Nat.Coprime a.natAbs d := c.reduced
  have hp_ndvd_a : ¬ ((p : ℤ) ∣ a) := by
    intro hpa
    have hpa_nat : p ∣ a.natAbs := Int.ofNat_dvd_left.mp hpa
    have hp_dvd_one : p ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hpa_nat hp_dvd_d
    exact hp_prime.not_dvd_one hp_dvd_one
  -- From hclear, p^2 divides a^2 * (2 * a * d + 2 * a^2) = 2 * a^3 * (d + a).
  have hp2_dvd_lhs : (p : ℤ) ^ 2 ∣ (d : ℤ) ^ 4 * (m₂ + 2 * m₁) := by
    obtain ⟨k, hk⟩ := hp_dvd_dz
    refine ⟨(p : ℤ) ^ 2 * k ^ 4 * (m₂ + 2 * m₁), ?_⟩
    rw [hk]; ring
  have hp2_dvd_term : (p : ℤ) ^ 2 ∣ a ^ 2 * ((3 * m₁ + 4) * (d : ℤ) ^ 2) := by
    obtain ⟨k, hk⟩ := hp_dvd_dz
    refine ⟨a ^ 2 * (3 * m₁ + 4) * k ^ 2, ?_⟩
    rw [hk]; ring
  have hp2_dvd_rem : (p : ℤ) ^ 2 ∣ 2 * a ^ 3 * ((d : ℤ) + a) := by
    have hsub : 2 * a ^ 3 * ((d : ℤ) + a) =
        a ^ 2 * ((3 * m₁ + 4) * (d : ℤ) ^ 2) - (d : ℤ) ^ 4 * (m₂ + 2 * m₁) := by
      rw [hclear]; ring
    rw [hsub]
    exact dvd_sub hp2_dvd_term hp2_dvd_lhs
  -- p does not divide d + a (since p ∣ d and p ∤ a).
  have hp_ndvd_da : ¬ ((p : ℤ) ∣ (d : ℤ) + a) := by
    intro h
    have : (p : ℤ) ∣ a := by
      have := dvd_sub h hp_dvd_dz
      simpa using this
    exact hp_ndvd_a this
  -- Therefore p^2 is coprime to a^3 * (d + a), so p^2 ∣ 2.
  have hp_ndvd_prod : ¬ ((p : ℤ) ∣ a ^ 3 * ((d : ℤ) + a)) := by
    intro h
    rcases hp_int_prime.dvd_or_dvd h with ha3 | hda
    · exact hp_ndvd_a (hp_int_prime.dvd_of_dvd_pow ha3)
    · exact hp_ndvd_da hda
  have hp_dvd_2a : (p : ℤ) ∣ 2 := by
    have hp_dvd_all : (p : ℤ) ∣ 2 * (a ^ 3 * ((d : ℤ) + a)) := by
      have : (p : ℤ) ∣ (p : ℤ) ^ 2 := ⟨p, by ring⟩
      have h' := dvd_trans this hp2_dvd_rem
      simpa [mul_assoc] using h'
    rcases hp_int_prime.dvd_or_dvd hp_dvd_all with h2 | hrest
    · exact h2
    · exact absurd hrest hp_ndvd_prod
  -- Even stronger: p^2 ∣ 2.
  have hp2_dvd_2 : (p : ℤ) ^ 2 ∣ 2 := by
    obtain ⟨k, hk⟩ := hp_dvd_2a
    have h2 : (p : ℤ) * (p : ℤ) ∣ (p : ℤ) * (k * (a ^ 3 * ((d : ℤ) + a))) := by
      have h' : 2 * a ^ 3 * ((d : ℤ) + a) = (p : ℤ) * (k * (a ^ 3 * ((d : ℤ) + a))) := by
        rw [hk]; ring
      rw [← h']
      simpa [sq] using hp2_dvd_rem
    have hp_ne0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
    have hp_dvd_kprod : (p : ℤ) ∣ k * (a ^ 3 * ((d : ℤ) + a)) :=
      (mul_dvd_mul_iff_left hp_ne0).mp h2
    rcases hp_int_prime.dvd_or_dvd hp_dvd_kprod with hk' | hrest
    · obtain ⟨j, hj⟩ := hk'
      refine ⟨j, ?_⟩
      rw [hk, hj]; ring
    · exact absurd hrest hp_ndvd_prod
  -- Contradiction: p ≥ 2 implies p^2 ≥ 4 > 2, so p^2 cannot divide 2.
  have hp2_nat : p ^ 2 ∣ 2 := by exact_mod_cast hp2_dvd_2
  have hp2_le : p ^ 2 ≤ 2 := Nat.le_of_dvd (by norm_num) hp2_nat
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  nlinarith

/-- Corollary: Every rational `c ∈ (-1, 1) \ {0}` has `c.den ≥ 2`, hence fails exact
determinism for all `N : ℕ` (via `T₁, T₂` for `N ≥ 2`). -/
theorem t6_rational_open_interval_nogo (N : ℕ) (c : ℚ)
    (hc_ne : c ≠ 0) (hc_gt : -1 < c) (hc_lt : c < 1) :
    ¬ (∃ m₁ m₂ : ℤ, T₁ N c = (m₁ : ℚ) ∧ T₂ N c = (m₂ : ℚ)) := by
  apply t6_rational_nogo N c
  by_contra hlt
  push Not at hlt
  have hden1 : c.den = 1 := by
    have := c.den_pos
    omega
  have hc_int : c = (c.num : ℚ) := by
    have := (Rat.num_div_den c).symm
    rw [hden1] at this
    simpa using this
  rw [hc_int] at hc_ne hc_gt hc_lt
  have hnum_ne : c.num ≠ 0 := by exact_mod_cast hc_ne
  have hnum_gt : (-1 : ℤ) < c.num := by exact_mod_cast hc_gt
  have hnum_lt : c.num < (1 : ℤ) := by exact_mod_cast hc_lt
  omega

/-- **Part 2 (Explicit system-size cap for algebraic-integer cosines):**
If a Galois conjugate `c̃ ∈ ℂ` satisfies `r = ‖c̃‖ > 1` and `‖T₁(N, c̃)‖ ≤ N + 1`
(which holds whenever all `N + 1` eigenvalues of `W` are roots of unity), then
`N ≤ (r + 1) / (r - 1)`. -/
theorem t6_conjugate_N_bound (N : ℕ) (hN : 1 ≤ N) (ct : ℂ) (hr : 1 < ‖ct‖)
    (htr : ‖T₁ N ct‖ ≤ (N : ℝ) + 1) :
    (N : ℝ) ≤ (‖ct‖ + 1) / (‖ct‖ - 1) := by
  set r : ℝ := ‖ct‖
  have hr1 : 0 < r - 1 := by linarith
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  -- Reverse triangle inequality: (N - 1) r² - 2 r ≤ ‖(N - 1) ct² + 2 ct‖ ≤ N + 1
  have hrev : ((N : ℝ) - 1) * r ^ 2 - 2 * r ≤ ‖T₁ N ct‖ := by
    unfold T₁
    have h1 : ‖(((N : ℂ) - 1) * ct ^ 2)‖ - ‖(2 * ct)‖ ≤ ‖((N : ℂ) - 1) * ct ^ 2 + 2 * ct‖ := by
      have htri := norm_sub_norm_le (((N : ℂ) - 1) * ct ^ 2) (-(2 * ct))
      have hsimp : (((N : ℂ) - 1) * ct ^ 2) - -(2 * ct) = ((N : ℂ) - 1) * ct ^ 2 + 2 * ct := by ring
      rw [hsimp, norm_neg] at htri
      exact htri
    have hn1 : ‖((N : ℂ) - 1) * ct ^ 2‖ = ((N : ℝ) - 1) * r ^ 2 := by
      rw [norm_mul, norm_pow]
      have hcast : ((N : ℂ) - 1) = (((N : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg hN1]
    have hn2 : ‖(2 : ℂ) * ct‖ = 2 * r := by
      rw [norm_mul]
      norm_num [r]
    linarith
  have hineq : ((N : ℝ) - 1) * r ^ 2 - 2 * r ≤ (N : ℝ) + 1 := le_trans hrev htr
  -- Factor: N * (r^2 - 1) ≤ (r + 1)^2, divide by r^2 - 1 = (r - 1)(r + 1) > 0
  have hfac : (N : ℝ) * ((r - 1) * (r + 1)) ≤ (r + 1) * (r + 1) := by nlinarith
  have hrp : 0 < r + 1 := by linarith
  have hmul : (N : ℝ) * (r - 1) ≤ r + 1 := by
    nlinarith
  exact (le_div_iff₀ hr1).mpr hmul

/-- **Corollary (`c = √2 - 1`):** Since its Galois conjugate `c̃ = √2 + 1` has `‖c̃‖ = √2 + 1`,
the explicit bound gives `N ≤ 1 + √2 < 3`, so `N = 2` is the unique `N ≥ 2` exception. -/
theorem t6_sqrt2_minus_1_unique (N : ℕ) (hN : 2 ≤ N)
    (htr : ‖T₁ N ((Real.sqrt 2 + 1 : ℝ) : ℂ)‖ ≤ (N : ℝ) + 1) :
    N = 2 := by
  have hs2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2_lt : Real.sqrt 2 < (2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hr_eq : ‖((Real.sqrt 2 + 1 : ℝ) : ℂ)‖ = Real.sqrt 2 + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hr_gt : 1 < ‖((Real.sqrt 2 + 1 : ℝ) : ℂ)‖ := by linarith
  have hbound := t6_conjugate_N_bound N (by omega) ((Real.sqrt 2 + 1 : ℝ) : ℂ) hr_gt htr
  rw [hr_eq] at hbound
  -- (√2 + 2) / √2 = 1 + √2 < 3
  have hlt3 : (Real.sqrt 2 + 1 + 1) / (Real.sqrt 2 + 1 - 1) < (3 : ℝ) := by
    have hpos : 0 < Real.sqrt 2 := by linarith
    have hden : Real.sqrt 2 + 1 - 1 = Real.sqrt 2 := by ring
    rw [hden, div_lt_iff₀ hpos]
    linarith
  have hN_lt3 : (N : ℝ) < 3 := lt_of_le_of_lt hbound hlt3
  have hN_nat : N < 3 := by exact_mod_cast hN_lt3
  omega

/-! ## Section 3: Explicit `(N + 1) × (N + 1)` Brickwork Matrix Traces (`Tr(W) = T₁`, `Tr(W²) = T₂`) -/

/-- Even-bond brickwork layer `G_even ∈ M_{N+1}(R)` applying 2×2 rotations `[[c, -s], [s, c]]`
on pairs `{0,1}, {2,3}, ...`, with `1` on the unpaired last site when `N` is even. -/
def G_even {R : Type*} [CommRing R] (N : ℕ) (c s : R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun i j =>
    if i = j then (if i.val % 2 = 0 ∧ i.val = N then 1 else c)
    else if i.val % 2 = 0 ∧ j.val = i.val + 1 then -s
    else if i.val % 2 = 1 ∧ i.val = j.val + 1 then s
    else 0

/-- Odd-bond brickwork layer `G_odd ∈ M_{N+1}(R)` applying 2×2 rotations `[[c, -s], [s, c]]`
on pairs `{1,2}, {3,4}, ...`, with `1` on site `0` and on the unpaired last site when `N` is odd. -/
def G_odd {R : Type*} [CommRing R] (N : ℕ) (c s : R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun i j =>
    if i = j then (if i.val = 0 ∨ (i.val % 2 = 1 ∧ i.val = N) then 1 else c)
    else if i.val % 2 = 1 ∧ j.val = i.val + 1 then -s
    else if i.val % 2 = 0 ∧ i.val = j.val + 1 then s
    else 0

/-- Single-wall T6 brickwork evolution matrix `W = G_odd * G_even`. -/
def W {R : Type*} [CommRing R] (N : ℕ) (c s : R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  G_odd N c s * G_even N c s

private lemma G_odd_eq_zero_of_ne {R : Type*} [CommRing R] (N : ℕ) (c s : R)
    (i k : Fin (N + 1)) (h0 : i ≠ k)
    (h1 : ¬ (i.val % 2 = 1 ∧ k.val = i.val + 1))
    (h2 : ¬ (i.val % 2 = 0 ∧ i.val = k.val + 1)) :
    G_odd N c s i k = 0 := by
  simp only [G_odd, Matrix.of_apply, h0, h1, h2, ↓reduceIte]

private lemma G_even_eq_zero_of_ne {R : Type*} [CommRing R] (N : ℕ) (c s : R)
    (k j : Fin (N + 1)) (h0 : k ≠ j)
    (h1 : ¬ (k.val % 2 = 0 ∧ j.val = k.val + 1))
    (h2 : ¬ (k.val % 2 = 1 ∧ k.val = j.val + 1)) :
    G_even N c s k j = 0 := by
  simp only [G_even, Matrix.of_apply, h0, h1, h2, ↓reduceIte]

/-- Diagonal entries of `W = G_odd * G_even`: `c` at endpoints `0, N` and `c²` in the interior. -/
lemma W_diag {R : Type*} [CommRing R] (N : ℕ) (hN : 2 ≤ N) (c s : R) (i : Fin (N + 1)) :
    W N c s i i = if i.val = 0 ∨ i.val = N then c else c ^ 2 := by
  change ∑ k : Fin (N + 1), G_odd N c s i k * G_even N c s k i = _
  rw [Finset.sum_eq_single i]
  · simp only [G_odd, G_even, Matrix.of_apply, ↓reduceIte]
    split_ifs <;> first | (exfalso; omega) | ring
  · intro k _ hki
    by_cases hodd : G_odd N c s i k = 0
    · rw [hodd, zero_mul]
    · have hev : G_even N c s k i = 0 := by
        apply G_even_eq_zero_of_ne N c s k i hki
        · intro h
          apply hodd
          apply G_odd_eq_zero_of_ne N c s i k hki.symm <;> omega
        · intro h
          apply hodd
          apply G_odd_eq_zero_of_ne N c s i k hki.symm <;> omega
      rw [hev, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Exact Matrix Trace `Tr(W) = T₁(N, c)`** for all `N ≥ 2` over any commutative ring `R`. -/
theorem t6_trace_W {R : Type*} [CommRing R] (N : ℕ) (hN : 2 ≤ N) (c s : R) :
    Matrix.trace (W N c s) = T₁ N c := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  have hterm : ∀ i : Fin (N + 1),
      W N c s i i = c ^ 2 + (if i = 0 then c - c ^ 2 else 0) + (if i = Fin.last N then c - c ^ 2 else 0) := by
    intro i
    rw [W_diag N hN c s i]
    have h0_ne_last : (0 : Fin (N + 1)) ≠ Fin.last N := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    by_cases h0 : i = 0
    · subst h0
      have : ¬ (0 : Fin (N + 1)) = Fin.last N := h0_ne_last
      simp only [Fin.val_zero, true_or, ↓reduceIte, this]; ring
    · by_cases hlast : i = Fin.last N
      · subst hlast
        simp only [Fin.val_last, or_true, ↓reduceIte, h0]; ring
      · have hv0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
        have hvN : i.val ≠ N := fun h => hlast (Fin.ext h)
        simp only [hv0, hvN, or_self, ↓reduceIte, h0, hlast]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold T₁
  push_cast
  ring

private lemma W_eq_zero_of_even_jump {R : Type*} [CommRing R] (N : ℕ) (c s : R)
    (i j : Fin (N + 1)) (he : i.val % 2 = 0) (hj : i.val + 2 ≤ j.val) :
    W N c s i j = 0 := by
  change ∑ k : Fin (N + 1), G_odd N c s i k * G_even N c s k j = 0
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hkle : k.val ≤ i.val
  · have hev : G_even N c s k j = 0 :=
      G_even_eq_zero_of_ne N c s k j (fun h => by subst h; omega) (by omega) (by omega)
    rw [hev, mul_zero]
  · have hodd : G_odd N c s i k = 0 :=
      G_odd_eq_zero_of_ne N c s i k (fun h => by subst h; omega) (by omega) (by omega)
    rw [hodd, zero_mul]

private lemma W_eq_zero_of_odd_jump {R : Type*} [CommRing R] (N : ℕ) (c s : R)
    (i j : Fin (N + 1)) (ho : i.val % 2 = 1) (hj : j.val + 2 ≤ i.val) :
    W N c s i j = 0 := by
  change ∑ k : Fin (N + 1), G_odd N c s i k * G_even N c s k j = 0
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hkle : i.val ≤ k.val
  · have hev : G_even N c s k j = 0 :=
      G_even_eq_zero_of_ne N c s k j (fun h => by subst h; omega) (by omega) (by omega)
    rw [hev, mul_zero]
  · have hodd : G_odd N c s i k = 0 :=
      G_odd_eq_zero_of_ne N c s i k (fun h => by subst h; omega) (by omega) (by omega)
    rw [hodd, zero_mul]

private lemma W_eq_zero_of_far {R : Type*} [CommRing R] (N : ℕ) (c s : R)
    (i j : Fin (N + 1)) (hfar : i.val + 3 ≤ j.val ∨ j.val + 3 ≤ i.val) :
    W N c s i j = 0 := by
  change ∑ k : Fin (N + 1), G_odd N c s i k * G_even N c s k j = 0
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k.val ≤ i.val + 1 ∧ i.val ≤ k.val + 1
  · have hev : G_even N c s k j = 0 :=
      G_even_eq_zero_of_ne N c s k j (fun h => by subst h; omega) (by omega) (by omega)
    rw [hev, mul_zero]
  · have hodd : G_odd N c s i k = 0 :=
      G_odd_eq_zero_of_ne N c s i k (fun h => by subst h; omega) (by omega) (by omega)
    rw [hodd, zero_mul]

/-- Chiral cancellation: for every pair `(i, j)` with `|i - j| ≥ 2`, `W i j * W j i = 0`. -/
lemma W_pair_zero_of_dist_ge_two {R : Type*} [CommRing R] (N : ℕ) (c s : R)
    (i j : Fin (N + 1))
    (hdist : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    W N c s i j * W N c s j i = 0 := by
  rcases hdist with hle | hge
  · by_cases hfar : i.val + 3 ≤ j.val
    · rw [W_eq_zero_of_far N c s i j (Or.inl hfar), zero_mul]
    · by_cases he : i.val % 2 = 0
      · rw [W_eq_zero_of_even_jump N c s i j he hle, zero_mul]
      · have hjo : j.val % 2 = 1 := by omega
        rw [W_eq_zero_of_odd_jump N c s j i hjo hle, mul_zero]
  · by_cases hfar : j.val + 3 ≤ i.val
    · rw [W_eq_zero_of_far N c s i j (Or.inr hfar), zero_mul]
    · by_cases he : j.val % 2 = 0
      · rw [W_eq_zero_of_even_jump N c s j i he hge, mul_zero]
      · have hio : i.val % 2 = 1 := by omega
        rw [W_eq_zero_of_odd_jump N c s i j hio hge, zero_mul]

/-- Adjacent-bond product `W k (k+1) * W (k+1) k`: `-c s²` on the two end bonds and `-c² s²` inside. -/
lemma W_adj_prod {R : Type*} [CommRing R] (N : ℕ) (hN : 2 ≤ N) (c s : R) (k : Fin N) :
    W N c s k.castSucc k.succ * W N c s k.succ k.castSucc =
      if k.val = 0 ∨ k.val = N - 1 then -(c * s ^ 2) else -(c ^ 2 * s ^ 2) := by
  set i : Fin (N + 1) := k.castSucc
  set j : Fin (N + 1) := k.succ
  have hij : j.val = i.val + 1 := rfl
  have hi_eq : i.val = k.val := rfl
  have hk_lt : k.val < N := k.isLt
  by_cases he : k.val % 2 = 0
  · have hWij : W N c s i j = G_odd N c s i i * (-s) := by
      change ∑ m : Fin (N + 1), G_odd N c s i m * G_even N c s m j = _
      rw [Finset.sum_eq_single i]
      · congr 1
        have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
        simp only [G_even, Matrix.of_apply, hne, ↓reduceIte, hi_eq, he, hij, and_self]
      · intro m _ hmi
        by_cases hm : i.val = m.val + 1
        · have hev : G_even N c s m j = 0 :=
            G_even_eq_zero_of_ne N c s m j (fun h => by subst h; omega) (by omega) (by omega)
          rw [hev, mul_zero]
        · have hodd : G_odd N c s i m = 0 :=
            G_odd_eq_zero_of_ne N c s i m hmi.symm (by omega) (by omega)
          rw [hodd, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hWji : W N c s j i = G_odd N c s j j * s := by
      change ∑ m : Fin (N + 1), G_odd N c s j m * G_even N c s m i = _
      rw [Finset.sum_eq_single j]
      · congr 1
        have hne : j ≠ i := fun h => by have := congrArg Fin.val h; omega
        simp only [G_even, Matrix.of_apply, hne, ↓reduceIte]
        split_ifs <;> first | rfl | (exfalso; omega)
      · intro m _ hmj
        by_cases hm : m.val = j.val + 1
        · have hev : G_even N c s m i = 0 :=
            G_even_eq_zero_of_ne N c s m i (fun h => by subst h; omega) (by omega) (by omega)
          rw [hev, mul_zero]
        · have hodd : G_odd N c s j m = 0 :=
            G_odd_eq_zero_of_ne N c s j m hmj.symm (by omega) (by omega)
          rw [hodd, zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hWij, hWji]
    simp only [G_odd, Matrix.of_apply, ↓reduceIte]
    split_ifs <;> first | (exfalso; omega) | ring
  · have ho : k.val % 2 = 1 := by omega
    have hWij : W N c s i j = (-s) * G_even N c s j j := by
      change ∑ m : Fin (N + 1), G_odd N c s i m * G_even N c s m j = _
      rw [Finset.sum_eq_single j]
      · congr 1
        have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
        simp only [G_odd, Matrix.of_apply, hne, ↓reduceIte, hi_eq, ho, hij, and_self]
      · intro m _ hmj
        by_cases hm : m = i
        · subst hm
          have hev : G_even N c s i j = 0 :=
            G_even_eq_zero_of_ne N c s i j hmj (by omega) (by omega)
          rw [hev, mul_zero]
        · have hodd : G_odd N c s i m = 0 :=
            G_odd_eq_zero_of_ne N c s i m (Ne.symm hm) (by intro h; apply hmj; exact Fin.ext (by omega)) (by omega)
          rw [hodd, zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hWji : W N c s j i = s * G_even N c s i i := by
      change ∑ m : Fin (N + 1), G_odd N c s j m * G_even N c s m i = _
      rw [Finset.sum_eq_single i]
      · congr 1
        have hne : j ≠ i := fun h => by have := congrArg Fin.val h; omega
        simp only [G_odd, Matrix.of_apply, hne, ↓reduceIte]
        split_ifs <;> first | rfl | (exfalso; omega)
      · intro m _ hmi
        by_cases hm : m = j
        · subst hm
          have hev : G_even N c s j i = 0 :=
            G_even_eq_zero_of_ne N c s j i hmi (by omega) (by omega)
          rw [hev, mul_zero]
        · have hodd : G_odd N c s j m = 0 :=
            G_odd_eq_zero_of_ne N c s j m (Ne.symm hm) (by omega) (by intro h; apply hmi; exact Fin.ext (by omega))
          rw [hodd, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hWij, hWji]
    simp only [G_even, Matrix.of_apply, ↓reduceIte]
    split_ifs <;> first | (exfalso; omega) | ring

/-- **Exact Squared Matrix Trace `Tr(W²) = T₂(N, c)`** for all `N ≥ 2` whenever `c² + s² = 1`. -/
theorem t6_trace_W_sq {R : Type*} [CommRing R] (N : ℕ) (hN : 2 ≤ N) (c s : R)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    Matrix.trace (W N c s * W N c s) = T₂ N c := by
  have htr_expand : Matrix.trace (W N c s * W N c s) =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), W N c s i j * W N c s j i := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => rfl
  rw [htr_expand]
  -- Split each row sum over j into j = i, j = i + 1 (if i < N), and j = i - 1 (if 0 < i).
  have hrow : ∀ i : Fin (N + 1),
      ∑ j : Fin (N + 1), W N c s i j * W N c s j i =
        W N c s i i * W N c s i i +
        (if h : i.val < N then W N c s i ⟨i.val + 1, by omega⟩ * W N c s ⟨i.val + 1, by omega⟩ i else 0) +
        (if h : 0 < i.val then W N c s i ⟨i.val - 1, by omega⟩ * W N c s ⟨i.val - 1, by omega⟩ i else 0) := by
    intro i
    have hsplit : ∀ j : Fin (N + 1),
        W N c s i j * W N c s j i =
          (if j = i then W N c s i j * W N c s j i else 0) +
          (if j.val = i.val + 1 then W N c s i j * W N c s j i else 0) +
          (if i.val = j.val + 1 then W N c s i j * W N c s j i else 0) := by
      intro j
      split_ifs with h1 h2 h3
      all_goals try (exfalso; subst h1; omega)
      all_goals try (exfalso; omega)
      all_goals simp only [add_zero, zero_add]
      have hne : j.val ≠ i.val := fun h => h1 (Fin.ext h)
      exact W_pair_zero_of_dist_ge_two N c s i j (by omega)
    rw [Finset.sum_congr rfl fun j _ => hsplit j]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · simp
      · split_ifs with hlt
        · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
          · simp
          · intro j _ hne
            have : j.val ≠ i.val + 1 := fun hv => hne (Fin.ext hv)
            simp [this]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · refine Finset.sum_eq_zero fun j _ => ?_
          have : j.val ≠ i.val + 1 := by omega
          simp [this]
    · split_ifs with hgt
      · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
        · split_ifs
          · rfl
          · exfalso; dsimp at *; omega
        · intro j _ hne
          have : i.val ≠ j.val + 1 := fun hv => hne (Fin.ext (by dsimp; omega))
          simp [this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · refine Finset.sum_eq_zero fun j _ => ?_
        have : i.val ≠ j.val + 1 := by omega
        simp [this]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- 1. Diagonal sum: ∑ i, (W i i)^2 = (N - 1) c^4 + 2 c^2.
  have hdiag_sum : ∑ i : Fin (N + 1), W N c s i i * W N c s i i =
      ((N : R) - 1) * c ^ 4 + 2 * c ^ 2 := by
    have hterm : ∀ i : Fin (N + 1),
        W N c s i i * W N c s i i =
          c ^ 4 + (if i = 0 then c ^ 2 - c ^ 4 else 0) + (if i = Fin.last N then c ^ 2 - c ^ 4 else 0) := by
      intro i
      rw [W_diag N hN c s i]
      have h0_ne_last : (0 : Fin (N + 1)) ≠ Fin.last N := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      by_cases h0 : i = 0
      · subst h0; simp only [Fin.val_zero, true_or, ↓reduceIte, h0_ne_last]; ring
      · by_cases hlast : i = Fin.last N
        · subst hlast; simp only [Fin.val_last, or_true, ↓reduceIte, h0]; ring
        · have hv0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
          have hvN : i.val ≠ N := fun h => hlast (Fin.ext h)
          simp only [hv0, hvN, or_self, ↓reduceIte, h0, hlast]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    push_cast; ring
  -- 2. Upper-adjacent sum = ∑ k : Fin N, W k.castSucc k.succ * W k.succ k.castSucc.
  have hup_sum :
      ∑ i : Fin (N + 1),
        (if h : i.val < N then W N c s i ⟨i.val + 1, by omega⟩ * W N c s ⟨i.val + 1, by omega⟩ i else 0) =
      ∑ k : Fin N, W N c s k.castSucc k.succ * W N c s k.succ k.castSucc := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte]
    rfl
  -- 3. Lower-adjacent sum = ∑ k : Fin N, W k.castSucc k.succ * W k.succ k.castSucc.
  have hlo_sum :
      ∑ i : Fin (N + 1),
        (if h : 0 < i.val then W N c s i ⟨i.val - 1, by omega⟩ * W N c s ⟨i.val - 1, by omega⟩ i else 0) =
      ∑ k : Fin N, W N c s k.castSucc k.succ * W N c s k.succ k.castSucc := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    exact mul_comm _ _
  -- 4. Evaluate the adjacent bond sum over Fin N.
  have hadj_sum : ∑ k : Fin N, W N c s k.castSucc k.succ * W N c s k.succ k.castSucc =
      -(((N : R) - 2) * c ^ 2 * s ^ 2 + 2 * c * s ^ 2) := by
    have h0_lt : 0 < N := by omega
    have hlast_lt : N - 1 < N := by omega
    set k0 : Fin N := ⟨0, h0_lt⟩
    set kl : Fin N := ⟨N - 1, hlast_lt⟩
    have hne : k0 ≠ kl := by
      intro h; have := congrArg Fin.val h; dsimp [k0, kl] at this; omega
    have hterm : ∀ k : Fin N,
        W N c s k.castSucc k.succ * W N c s k.succ k.castSucc =
          -(c ^ 2 * s ^ 2) +
          (if k = k0 then c ^ 2 * s ^ 2 - c * s ^ 2 else 0) +
          (if k = kl then c ^ 2 * s ^ 2 - c * s ^ 2 else 0) := by
      intro k
      rw [W_adj_prod N hN c s k]
      by_cases hk0 : k = k0
      · subst hk0; simp only [k0, true_or, ↓reduceIte, hne]; ring
      · by_cases hkl : k = kl
        · subst hkl; simp only [kl, or_true, ↓reduceIte, hk0]; ring
        · have hv0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
          have hvl : k.val ≠ N - 1 := fun h => hkl (Fin.ext h)
          simp only [hv0, hvl, or_self, ↓reduceIte, hk0, hkl]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hdiag_sum, hup_sum, hlo_sum, hadj_sum]
  have hs2 : s ^ 2 = 1 - c ^ 2 := by
    have := eq_sub_of_add_eq' hcs; exact this
  rw [hs2]
  unfold T₂
  ring

/-- **End-to-End Matrix Arithmetic No-Go (Part 1 at the Trace Level):**
For every `N ≥ 2`, every rational `c ∈ (-1, 1) \ {0}`, and any real `s` with `c² + s² = 1`,
`Tr(W N c s)` and `Tr((W N c s)²)` cannot both be integers. Via similarity invariance of trace this
rules out any same-dimension similarity of `W` to an integer (in particular a permutation or
signed-permutation) matrix (`t6_no_integer_similarity`). Ancillas and dilations (`W` as the
restriction of a larger finite-order map, e.g. a permutation, to an invariant subspace) are covered
by `t6_no_finite_order_dilation` in `T6FiniteOrder.lean`. -/
theorem t6_matrix_rational_nogo (N : ℕ) (hN : 2 ≤ N) (c : ℚ) (s : ℝ)
    (hc_lo : -1 < c) (hc_hi : c < 1) (hc_ne : c ≠ 0)
    (hcs : (c : ℝ) ^ 2 + s ^ 2 = 1) :
    ¬ (∃ m₁ m₂ : ℤ,
      Matrix.trace (W N (c : ℝ) s) = (m₁ : ℝ) ∧
      Matrix.trace (W N (c : ℝ) s * W N (c : ℝ) s) = (m₂ : ℝ)) := by
  rintro ⟨m₁, m₂, h₁, h₂⟩
  rw [t6_trace_W N hN (c : ℝ) s] at h₁
  rw [t6_trace_W_sq N hN (c : ℝ) s hcs] at h₂
  have h1q : T₁ N c = (m₁ : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    simpa [T₁] using h₁
  have h2q : T₂ N c = (m₂ : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    simpa [T₂] using h₂
  exact t6_rational_open_interval_nogo N c hc_ne hc_lo hc_hi ⟨m₁, m₂, h1q, h2q⟩

/-- **Basis-Independent Exact-Determinism No-Go (over `ℝ`):**
For every `N ≥ 2` and every rational `c ∈ (-1, 1) \ {0}` with `c² + s² = 1`, `W N c s` is not
similar (via any invertible real matrix `U`, in particular any orthogonal change of basis) to any
integer-entry matrix `P` (in particular, any permutation or signed-permutation matrix). -/
theorem t6_no_integer_similarity (N : ℕ) (hN : 2 ≤ N) (c : ℚ) (s : ℝ)
    (hc_lo : -1 < c) (hc_hi : c < 1) (hc_ne : c ≠ 0)
    (hcs : (c : ℝ) ^ 2 + s ^ 2 = 1) :
    ¬ ∃ (U : (Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)ˣ)
        (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ),
        U.val * W N (c : ℝ) s * U.inv = P.map Int.cast := by
  rintro ⟨U, P, hsim⟩
  have htr1 : Matrix.trace (W N (c : ℝ) s) = ((Matrix.trace P : ℤ) : ℝ) := by
    have hconj : Matrix.trace (U.val * W N (c : ℝ) s * U.inv) =
        Matrix.trace (W N (c : ℝ) s) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, U.inv_val, Matrix.one_mul]
    rw [← hconj, hsim, Matrix.trace, Matrix.trace]
    simp
  have htr2 : Matrix.trace (W N (c : ℝ) s * W N (c : ℝ) s) =
      ((Matrix.trace (P * P) : ℤ) : ℝ) := by
    have hmap_mul : P.map (Int.cast : ℤ → ℝ) * P.map Int.cast = (P * P).map Int.cast := by
      ext i j; simp [Matrix.mul_apply]
    have hsq : U.val * (W N (c : ℝ) s * W N (c : ℝ) s) * U.inv = (P * P).map Int.cast := by
      have h1 : (U.val * W N (c : ℝ) s * U.inv) * (U.val * W N (c : ℝ) s * U.inv) =
          U.val * (W N (c : ℝ) s * W N (c : ℝ) s) * U.inv := by
        calc (U.val * W N (c : ℝ) s * U.inv) * (U.val * W N (c : ℝ) s * U.inv)
            = U.val * W N (c : ℝ) s * (U.inv * U.val) * W N (c : ℝ) s * U.inv := by
                simp only [Matrix.mul_assoc]
          _ = U.val * (W N (c : ℝ) s * W N (c : ℝ) s) * U.inv := by
                rw [U.inv_val, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [← h1, hsim, hmap_mul]
    have hconj : Matrix.trace (U.val * (W N (c : ℝ) s * W N (c : ℝ) s) * U.inv) =
        Matrix.trace (W N (c : ℝ) s * W N (c : ℝ) s) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, U.inv_val, Matrix.one_mul]
    rw [← hconj, hsq, Matrix.trace, Matrix.trace]
    simp
  exact t6_matrix_rational_nogo N hN c s hc_lo hc_hi hc_ne hcs
    ⟨Matrix.trace P, Matrix.trace (P * P), htr1, htr2⟩

/-- **Basis-Independent Exact-Determinism No-Go (over `ℂ`):**
Even allowing arbitrary complex invertible basis changes `U ∈ GL_{N+1}(ℂ)` (including all unitary
transformations), `W N c s` is never similar to any integer-entry (hence no permutation or
signed-permutation) matrix for rational `c ∈ (-1, 1) \ {0}` and `N ≥ 2`. -/
theorem t6_no_complex_integer_similarity (N : ℕ) (hN : 2 ≤ N) (c : ℚ) (s : ℝ)
    (hc_lo : -1 < c) (hc_hi : c < 1) (hc_ne : c ≠ 0)
    (hcs : (c : ℝ) ^ 2 + s ^ 2 = 1) :
    ¬ ∃ (U : (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)ˣ)
        (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ),
        U.val * W N (c : ℂ) (s : ℂ) * U.inv = P.map Int.cast := by
  rintro ⟨U, P, hsim⟩
  have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have htr1 : Matrix.trace (W N (c : ℂ) (s : ℂ)) = ((Matrix.trace P : ℤ) : ℂ) := by
    have hconj : Matrix.trace (U.val * W N (c : ℂ) (s : ℂ) * U.inv) =
        Matrix.trace (W N (c : ℂ) (s : ℂ)) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, U.inv_val, Matrix.one_mul]
    rw [← hconj, hsim, Matrix.trace, Matrix.trace]
    simp
  have htr2 : Matrix.trace (W N (c : ℂ) (s : ℂ) * W N (c : ℂ) (s : ℂ)) =
      ((Matrix.trace (P * P) : ℤ) : ℂ) := by
    have hmap_mul : P.map (Int.cast : ℤ → ℂ) * P.map Int.cast = (P * P).map Int.cast := by
      ext i j; simp [Matrix.mul_apply]
    have hsq : U.val * (W N (c : ℂ) (s : ℂ) * W N (c : ℂ) (s : ℂ)) * U.inv =
        (P * P).map Int.cast := by
      have h1 : (U.val * W N (c : ℂ) (s : ℂ) * U.inv) * (U.val * W N (c : ℂ) (s : ℂ) * U.inv) =
          U.val * (W N (c : ℂ) (s : ℂ) * W N (c : ℂ) (s : ℂ)) * U.inv := by
        calc (U.val * W N (c : ℂ) (s : ℂ) * U.inv) * (U.val * W N (c : ℂ) (s : ℂ) * U.inv)
            = U.val * W N (c : ℂ) (s : ℂ) * (U.inv * U.val) * W N (c : ℂ) (s : ℂ) * U.inv := by
                simp only [Matrix.mul_assoc]
          _ = U.val * (W N (c : ℂ) (s : ℂ) * W N (c : ℂ) (s : ℂ)) * U.inv := by
                rw [U.inv_val, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [← h1, hsim, hmap_mul]
    have hconj : Matrix.trace (U.val * (W N (c : ℂ) (s : ℂ) * W N (c : ℂ) (s : ℂ)) * U.inv) =
        Matrix.trace (W N (c : ℂ) (s : ℂ) * W N (c : ℂ) (s : ℂ)) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, U.inv_val, Matrix.one_mul]
    rw [← hconj, hsq, Matrix.trace, Matrix.trace]
    simp
  rw [t6_trace_W N hN (c : ℂ) (s : ℂ)] at htr1
  rw [t6_trace_W_sq N hN (c : ℂ) (s : ℂ) hcsC] at htr2
  have h1q : T₁ N c = ((Matrix.trace P : ℤ) : ℚ) := by
    apply Rat.cast_injective (α := ℂ)
    simpa [T₁] using htr1
  have h2q : T₂ N c = ((Matrix.trace (P * P) : ℤ) : ℚ) := by
    apply Rat.cast_injective (α := ℂ)
    simpa [T₂] using htr2
  exact t6_rational_open_interval_nogo N c hc_ne hc_lo hc_hi
    ⟨Matrix.trace P, Matrix.trace (P * P), h1q, h2q⟩

end BellCeilings.T6
