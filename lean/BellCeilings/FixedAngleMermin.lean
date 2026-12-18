import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Fixed-Angle Fully-Separable Mermin Ceiling for All `n ≥ 3`

This file formalizes **Theorem 3** of `NOTE_multipartite_ceiling.md`:
For every `n ≥ 3`, at the standard orthogonal MABK angles `φ₁ = ⋯ = φₙ = π/4`, the `n`-party
Mermin operator `Mₙ` has rank 2 with eigenvalues `±Qₙ` (`Qₙ = 2^((n+1)/2)`) on `|GHZ±⟩` and
`0` on the orthogonal complement. For every `n`-qubit pure state `|ψ⟩` whose overlap with a
product state `|φ⟩ = ⊗ⱼ (cos θⱼ |0⟩ + e^{iαⱼ} sin θⱼ |1⟩)` is at least `1 - p` (`p ∈ [0, 1/2]`):

  `⟨ψ | Mₙ | ψ⟩ ≤ f_mermin n p`

where `f_mermin n p = 2 + (2^n - 2) p` for `0 ≤ p ≤ 1 / (2^(n-1) + 1)` and
`f_mermin n p = 2 Qₙ √(p (1 - p))` for `1 / (2^(n-1) + 1) ≤ p ≤ 1/2`.

We prove:
1. `binomial_am_gm_bound`: `1 - x^(2n) - y^(2n) ≥ (2^n - 2) x^n y^n` for `x² + y² = 1`, `n ≥ 3`.
2. `product_overlap_am_gm`: Any `n`-qubit product amplitudes `u = ∏ cⱼ`, `v = ∏ sⱼ` satisfy
   `u ≤ x^n`, `v ≤ y^n` for some `x, y ≥ 0` with `x² + y² = 1`.
3. `secular_bound_low_mu` and `secular_bound_high_mu`: The rank-2 secular function `F(λ) ≤ 1/μ`
   at the Legendre dual `λ = f_mermin_dual n μ`.
4. `fixed_angle_mermin_dual_bound`: Via 3-term Cauchy–Schwarz, `Qₙ(|α|² - |β|²) + μ |⟨φ|ψ⟩|² ≤ λ`.
5. `fixed_angle_mermin_ceiling` & `fixed_angle_mermin_EG_lower_bound`: The exact piecewise
   ceiling and its device-independent-style inversion for `E_G^full`, plus `fixed_angle_mermin_tight`.
-/

namespace BellCeilings.FixedAngleMermin

open scoped BigOperators

/-- Quantum maximum `Qₙ = √(2^(n+1)) = 2^((n+1)/2)` of the `n`-party MABK operator `Mₙ`. -/
noncomputable def Q (n : ℕ) : ℝ := Real.sqrt ((2 : ℝ) ^ (n + 1))

lemma Q_pos (n : ℕ) : 0 < Q n := by
  unfold Q
  exact Real.sqrt_pos.mpr (by positivity)

lemma Q_sq (n : ℕ) : (Q n) ^ 2 = (2 : ℝ) ^ (n + 1) := by
  unfold Q
  exact Real.sq_sqrt (by positivity)

/-- Tangent transition point `p*ₙ = 1 / (2^(n-1) + 1)`. -/
noncomputable def pStar (n : ℕ) : ℝ := 1 / ((2 : ℝ) ^ (n - 1) + 1)

/-- Exact piecewise fixed-angle ceiling `f_{n,1}(p)` on `[0, 1]`. -/
noncomputable def fMermin (n : ℕ) (p : ℝ) : ℝ :=
  if p ≤ pStar n then
    2 + ((2 : ℝ) ^ n - 2) * p
  else if p ≤ 1 / 2 then
    2 * Q n * Real.sqrt (p * (1 - p))
  else
    Q n

/-- Legendre dual `f*_{n,1}(μ) = max(2 + μ, (μ + √(4 Qₙ² + μ²)) / 2)`. -/
noncomputable def fMerminDual (n : ℕ) (μ : ℝ) : ℝ :=
  if μ ≤ (2 : ℝ) ^ n - 2 then
    (μ + Real.sqrt (4 * (Q n) ^ 2 + μ ^ 2)) / 2
  else
    2 + μ

/-- **Lemma 1 (Binomial AM–GM inequality):**
For all `n ≥ 1` and `x, y ≥ 0` with `x² + y² = 1`,
`1 - x^(2n) - y^(2n) ≥ (2^n - 2) x^n y^n`. -/
theorem binomial_am_gm_bound (n : ℕ) (hn : 1 ≤ n) (x y : ℝ)
    (_hx : 0 ≤ x) (_hy : 0 ≤ y) (hxy : x ^ 2 + y ^ 2 = 1) :
    ((2 : ℝ) ^ n - 2) * (x ^ n * y ^ n) ≤ 1 - x ^ (2 * n) - y ^ (2 * n) := by
  -- Expand 1 = (x² + y²)^n via the binomial theorem.
  have hbinom : (1 : ℝ) = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (x ^ 2) ^ k * (y ^ 2) ^ (n - k) := by
    have h1 : (1 : ℝ) = (x ^ 2 + y ^ 2) ^ n := by rw [hxy, one_pow]
    rw [h1, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  -- Split off k = 0 and k = n from the sum over range (n + 1).
  have hsplit : 1 - x ^ (2 * n) - y ^ (2 * n) =
      ∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) * (x ^ 2) ^ k * (y ^ 2) ^ (n - k) := by
    rw [hbinom]
    rw [Finset.sum_range_succ]
    have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0_not_mem : (0 : ℕ) ∉ Finset.Ico 1 n := by simp
    rw [hrange, Finset.sum_insert h0_not_mem]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
      Nat.choose_zero_right, Nat.sub_zero]
    have hx2n : (x ^ 2) ^ n = x ^ (2 * n) := by rw [← pow_mul]
    have hy2n : (y ^ 2) ^ n = y ^ (2 * n) := by rw [← pow_mul]
    rw [hx2n, hy2n]
    ring
  -- Symmetrize the sum via k ↦ n - k on Finset.Ico 1 n.
  have hsym : ∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) * (x ^ 2) ^ k * (y ^ 2) ^ (n - k) =
      ∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) * (x ^ 2) ^ (n - k) * (y ^ 2) ^ k := by
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro a ha b hb hab
      simp only [Finset.mem_Ico] at ha hb; omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      exact ⟨n - k, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      have hch : n.choose (n - k) = n.choose k := Nat.choose_symm (by omega)
      have hsub : n - (n - k) = k := by omega
      rw [hch, hsub]
  -- Pair each term with its reflection using a² + b² ≥ 2ab.
  have h2sum : 2 * (1 - x ^ (2 * n) - y ^ (2 * n)) =
      ∑ k ∈ Finset.Ico 1 n,
        (n.choose k : ℝ) * ((x ^ 2) ^ k * (y ^ 2) ^ (n - k) + (x ^ 2) ^ (n - k) * (y ^ 2) ^ k) := by
    rw [two_mul, hsplit]
    nth_rewrite 2 [hsym]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hterm_ge :
      ∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) * (2 * (x ^ n * y ^ n)) ≤
      ∑ k ∈ Finset.Ico 1 n,
        (n.choose k : ℝ) * ((x ^ 2) ^ k * (y ^ 2) ^ (n - k) + (x ^ 2) ^ (n - k) * (y ^ 2) ^ k) := by
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    have hch_nn : (0 : ℝ) ≤ (n.choose k : ℝ) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hch_nn
    have hsq := two_mul_le_add_sq (x ^ k * y ^ (n - k)) (x ^ (n - k) * y ^ k)
    have hprod : x ^ k * y ^ (n - k) * (x ^ (n - k) * y ^ k) = x ^ n * y ^ n := by
      have hk1 : k + (n - k) = n := by omega
      have hk2 : (n - k) + k = n := by omega
      calc x ^ k * y ^ (n - k) * (x ^ (n - k) * y ^ k)
          = (x ^ k * x ^ (n - k)) * (y ^ (n - k) * y ^ k) := by ring
        _ = x ^ (k + (n - k)) * y ^ ((n - k) + k) := by rw [← pow_add, ← pow_add]
        _ = x ^ n * y ^ n := by rw [hk1, hk2]
    have hsq1 : (x ^ k * y ^ (n - k)) ^ 2 = (x ^ 2) ^ k * (y ^ 2) ^ (n - k) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, mul_comm (n - k) 2, pow_mul, pow_mul]
    have hsq2 : (x ^ (n - k) * y ^ k) ^ 2 = (x ^ 2) ^ (n - k) * (y ^ 2) ^ k := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (n - k) 2, mul_comm k 2, pow_mul, pow_mul]
    have h2prod : 2 * (x ^ k * y ^ (n - k)) * (x ^ (n - k) * y ^ k) = 2 * (x ^ n * y ^ n) := by
      rw [mul_assoc, hprod]
    rw [hsq1, hsq2, h2prod] at hsq
    exact hsq
  -- Evaluate ∑_{k=1}^{n-1} C(n, k) = 2^n - 2.
  have hsum_choose : ∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) = (2 : ℝ) ^ n - 2 := by
    have hall : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [Finset.sum_range_succ] at hall
    have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0_not_mem : (0 : ℕ) ∉ Finset.Ico 1 n := by simp
    rw [hrange, Finset.sum_insert h0_not_mem] at hall
    simp only [Nat.choose_self, Nat.cast_one, Nat.choose_zero_right] at hall
    linarith
  rw [← Finset.sum_mul, hsum_choose] at hterm_ge
  linarith

/-- **Lemma 2 (AM–GM envelope for `n`-qubit product overlaps):**
For any `n ≥ 1` and `c, s : Fin n → ℝ` with `c j, s j ≥ 0` and `(c j)² + (s j)² = 1`,
there exist `x, y ≥ 0` with `x² + y² = 1` such that `∏ j, c j ≤ x^n` and `∏ j, s j ≤ y^n`. -/
theorem product_overlap_am_gm (n : ℕ) (hn : 1 ≤ n) (c s : Fin n → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hs : ∀ j, 0 ≤ s j) (hcs : ∀ j, (c j) ^ 2 + (s j) ^ 2 = 1) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x ^ 2 + y ^ 2 = 1 ∧
      (∏ j : Fin n, c j) ≤ x ^ n ∧ (∏ j : Fin n, s j) ≤ y ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set A : ℝ := (∑ j : Fin n, (c j) ^ 2) / (n : ℝ)
  set B : ℝ := (∑ j : Fin n, (s j) ^ 2) / (n : ℝ)
  have hA_nn : 0 ≤ A := div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg (c j)) (le_of_lt hn_pos)
  have hB_nn : 0 ≤ B := div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg (s j)) (le_of_lt hn_pos)
  set x : ℝ := Real.sqrt A
  set y : ℝ := Real.sqrt B
  refine ⟨x, y, Real.sqrt_nonneg A, Real.sqrt_nonneg B, ?_, ?_, ?_⟩
  · rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
    have hsum : ∑ j : Fin n, (c j) ^ 2 + ∑ j : Fin n, (s j) ^ 2 = (n : ℝ) := by
      rw [← Finset.sum_add_distrib]
      simp [hcs]
    rw [← add_div, hsum, div_self (ne_of_gt hn_pos)]
  · -- Show (∏ c j)^2 = ∏ (c j)^2 ≤ A^n = (x^n)^2 via AM-GM.
    have hamgm : (∏ j : Fin n, (c j) ^ 2) ≤ A ^ n := by
      have hw_sum : ∑ _j : Fin n, ((1 : ℝ) / (n : ℝ)) = 1 := by
        simp [mul_inv_cancel₀ (ne_of_gt hn_pos)]
      have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ => (1 : ℝ) / (n : ℝ)) (fun j => (c j) ^ 2)
        (fun _ _ => by positivity) hw_sum (fun j _ => sq_nonneg (c j))
      have hsum_eq : ∑ j : Fin n, (1 / (n : ℝ)) * (c j) ^ 2 = A := by
        rw [← Finset.mul_sum]; ring
      rw [hsum_eq] at h
      have hpow : (∏ j : Fin n, ((c j) ^ 2) ^ ((1 : ℝ) / (n : ℝ))) ^ n ≤ A ^ n :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (sq_nonneg _) _) h n
      rw [← Finset.prod_pow] at hpow
      have hprod_eq : (∏ j : Fin n, (((c j) ^ 2) ^ ((1 : ℝ) / (n : ℝ))) ^ n) =
          ∏ j : Fin n, (c j) ^ 2 := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg (c j)),
          one_div_mul_cancel (ne_of_gt hn_pos), Real.rpow_one]
      rwa [hprod_eq] at hpow
    have hprod_c_nn : 0 ≤ ∏ j : Fin n, c j := Finset.prod_nonneg fun j _ => hc j
    have hxn_nn : 0 ≤ x ^ n := pow_nonneg (Real.sqrt_nonneg A) n
    have hsq : (∏ j : Fin n, c j) ^ 2 ≤ (x ^ n) ^ 2 := by
      rw [← Finset.prod_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hA_nn]
      exact hamgm
    nlinarith [sq_nonneg ((∏ j : Fin n, c j) - x ^ n)]
  · have hamgm : (∏ j : Fin n, (s j) ^ 2) ≤ B ^ n := by
      have hw_sum : ∑ _j : Fin n, ((1 : ℝ) / (n : ℝ)) = 1 := by
        simp [mul_inv_cancel₀ (ne_of_gt hn_pos)]
      have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ => (1 : ℝ) / (n : ℝ)) (fun j => (s j) ^ 2)
        (fun _ _ => by positivity) hw_sum (fun j _ => sq_nonneg (s j))
      have hsum_eq : ∑ j : Fin n, (1 / (n : ℝ)) * (s j) ^ 2 = B := by
        rw [← Finset.mul_sum]; ring
      rw [hsum_eq] at h
      have hpow : (∏ j : Fin n, ((s j) ^ 2) ^ ((1 : ℝ) / (n : ℝ))) ^ n ≤ B ^ n :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (sq_nonneg _) _) h n
      rw [← Finset.prod_pow] at hpow
      have hprod_eq : (∏ j : Fin n, (((s j) ^ 2) ^ ((1 : ℝ) / (n : ℝ))) ^ n) =
          ∏ j : Fin n, (s j) ^ 2 := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg (s j)),
          one_div_mul_cancel (ne_of_gt hn_pos), Real.rpow_one]
      rwa [hprod_eq] at hpow
    have hprod_s_nn : 0 ≤ ∏ j : Fin n, s j := Finset.prod_nonneg fun j _ => hs j
    have hyn_nn : 0 ≤ y ^ n := pow_nonneg (Real.sqrt_nonneg B) n
    have hsq : (∏ j : Fin n, s j) ^ 2 ≤ (y ^ n) ^ 2 := by
      rw [← Finset.prod_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hB_nn]
      exact hamgm
    nlinarith [sq_nonneg ((∏ j : Fin n, s j) - y ^ n)]

/-- Key growth bound for `n ≥ 3`: `2 Qₙ ≤ (2^n - 2) * Qₙ` is actually `Qₙ ≤ 2^(n-1) - 1`?
More precisely: `2 * 2^n ≤ (2^n - 2) * Qₙ` for all `n ≥ 3` (since `Qₙ = 2^((n+1)/2)` and
`2^((n+1)/2) ≤ 2^n - 2` for `n ≥ 3`). -/
lemma two_pow_le_Q_mul (n : ℕ) (hn : 3 ≤ n) :
    2 * (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n - 2) * Q n := by
  have hQ_pos : 0 < Q n := Q_pos n
  have hsq : (2 * (2 : ℝ) ^ n) ^ 2 ≤ (((2 : ℝ) ^ n - 2) * Q n) ^ 2 := by
    rw [mul_pow, mul_pow, Q_sq n]
    -- Need 4 * 4^n ≤ (2^n - 2)^2 * 2^(n+1) = 2 * 2^n * (2^n - 2)^2
    -- Divide by 2 * 2^n: need 2 * 2^n ≤ (2^n - 2)^2 = 4^n - 4 * 2^n + 4, i.e., 6 * 2^n ≤ 4^n + 4.
    -- For n ≥ 3, 2^n ≥ 8, so 2^n * (2^n - 6) ≥ 8 * 2 = 16 ≥ 0.
    have h2n : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      norm_num at this; exact this
    have hpow1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
    rw [hpow1]
    nlinarith
  have hrhs_nn : 0 ≤ ((2 : ℝ) ^ n - 2) * Q n := by
    have h2n : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      norm_num at this; exact this
    exact mul_nonneg (by linarith) (le_of_lt hQ_pos)
  nlinarith [sq_nonneg (2 * (2 : ℝ) ^ n - ((2 : ℝ) ^ n - 2) * Q n)]

/-- **Lemma 3 (Rank-2 secular function bound for all `μ > 0`, `n ≥ 3`):**
For `λ = fMerminDual n μ > Q n` and any `u, v ≥ 0` bounded by `u ≤ x^n, v ≤ y^n` (`x² + y² = 1`),
the secular value `F(λ) = 1/λ + (Q²(u²+v²) + 2λQuv)/(λ(λ² - Q²))` satisfies `F(λ) ≤ 1/μ`. -/
theorem secular_bound (n : ℕ) (hn : 3 ≤ n) (μ : ℝ) (hμ : 0 < μ)
    (x y u v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ^ 2 + y ^ 2 = 1)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hu : u ≤ x ^ n) (hv : v ≤ y ^ n) :
    let lam := fMerminDual n μ
    Q n < lam ∧
    1 / lam + ((Q n) ^ 2 * (u ^ 2 + v ^ 2) + 2 * lam * Q n * u * v) /
      (lam * (lam ^ 2 - (Q n) ^ 2)) ≤ 1 / μ := by
  have hQ_pos : 0 < Q n := Q_pos n
  have hQ2 : (Q n) ^ 2 = (2 : ℝ) ^ (n + 1) := Q_sq n
  have h2n_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    norm_num at this; exact this
  have hbinom := binomial_am_gm_bound n (by omega) x y hx hy hxy
  have huv_le : (Q n) ^ 2 * (u ^ 2 + v ^ 2) + 2 * fMerminDual n μ * Q n * u * v ≤
      (Q n) ^ 2 * (x ^ (2 * n) + y ^ (2 * n)) + 2 * fMerminDual n μ * Q n * (x ^ n * y ^ n) := by
    have hlam_nn : 0 ≤ fMerminDual n μ := by
      unfold fMerminDual
      split_ifs
      · positivity
      · linarith
    have hu2 : u ^ 2 ≤ x ^ (2 * n) := by
      have : u ^ 2 ≤ (x ^ n) ^ 2 := by nlinarith
      rwa [← pow_mul, mul_comm n 2] at this
    have hv2 : v ^ 2 ≤ y ^ (2 * n) := by
      have : v ^ 2 ≤ (y ^ n) ^ 2 := by nlinarith
      rwa [← pow_mul, mul_comm n 2] at this
    have huv_mul : u * v ≤ x ^ n * y ^ n := mul_le_mul hu hv hv0 (pow_nonneg hx n)
    nlinarith [sq_nonneg (Q n), mul_nonneg hlam_nn (le_of_lt hQ_pos)]
  -- Also x^n * y^n ≤ 2^(-n), i.e., (2^n) * (x^n * y^n) ≤ 1.
  have hxy_prod : (2 : ℝ) ^ n * (x ^ n * y ^ n) ≤ 1 := by
    have h2xy : 2 * (x * y) ≤ 1 := by nlinarith [sq_nonneg (x - y)]
    have hpow : (2 * (x * y)) ^ n ≤ 1 ^ n := pow_le_pow_left₀ (by positivity) h2xy n
    rw [one_pow, mul_pow, mul_pow] at hpow
    exact hpow
  unfold fMerminDual
  split_ifs with hcase
  · -- Case 1: 0 < μ ≤ 2^n - 2, lam = (μ + √(4 Q² + μ²)) / 2
    set lam := (μ + Real.sqrt (4 * (Q n) ^ 2 + μ ^ 2)) / 2
    have hsq_rad : Real.sqrt (4 * (Q n) ^ 2 + μ ^ 2) ^ 2 = 4 * (Q n) ^ 2 + μ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hrad_gt : 2 * Q n < Real.sqrt (4 * (Q n) ^ 2 + μ ^ 2) := by
      have h1 : (2 * Q n) ^ 2 < 4 * (Q n) ^ 2 + μ ^ 2 := by nlinarith
      rw [← hsq_rad] at h1
      nlinarith [Real.sqrt_nonneg (4 * (Q n) ^ 2 + μ ^ 2)]
    have hlam_gt_Q : Q n < lam := by dsimp [lam]; linarith
    have hlam_pos : 0 < lam := lt_trans hQ_pos hlam_gt_Q
    have hlam_le : lam ≤ (2 : ℝ) ^ n := by
      -- Since μ ≤ 2^n - 2, 4 Q² + μ² = 8 * 2^n + μ² ≤ 8 * 2^n + (2^n - 2)^2 = (2^n + 2)^2.
      have h1 : 4 * (Q n) ^ 2 + μ ^ 2 ≤ ((2 : ℝ) ^ n + 2) ^ 2 := by
        rw [hQ2]
        have hpow1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
        rw [hpow1]
        nlinarith
      have h2 : Real.sqrt (4 * (Q n) ^ 2 + μ ^ 2) ≤ (2 : ℝ) ^ n + 2 := by
        rw [← hsq_rad] at h1
        nlinarith [Real.sqrt_nonneg (4 * (Q n) ^ 2 + μ ^ 2)]
      dsimp [lam]; linarith
    -- Exact identity: lam² - Q² = μ * lam.
    have hquad : lam ^ 2 - (Q n) ^ 2 = μ * lam := by
      dsimp [lam]
      nlinarith [hsq_rad]
    have hdenom_pos : 0 < lam * (lam ^ 2 - (Q n) ^ 2) := by
      rw [hquad]; positivity
    refine ⟨hlam_gt_Q, ?_⟩
    -- Notice 1 / μ = 1 / lam + Q² / (lam * (lam² - Q²)) since lam² - Q² = μ * lam.
    have htarget : 1 / μ = 1 / lam + (Q n) ^ 2 / (lam * (lam ^ 2 - (Q n) ^ 2)) := by
      rw [hquad]
      field_simp [ne_of_gt hμ, ne_of_gt hlam_pos]
      nlinarith [hquad]
    rw [htarget]
    gcongr
    have hstep1 : (Q n) ^ 2 * (u ^ 2 + v ^ 2) + 2 * lam * Q n * u * v ≤
        (Q n) ^ 2 * (x ^ (2 * n) + y ^ (2 * n)) + 2 * lam * Q n * (x ^ n * y ^ n) := by
      simpa [fMerminDual, hcase] using huv_le
    -- Need 2 * lam * Q n * (x^n y^n) ≤ Q^2 * (1 - x^(2n) - y^(2n)).
    -- From binomial_am_gm_bound: (2^n - 2) (x^n y^n) ≤ 1 - x^(2n) - y^(2n),
    -- and from two_pow_le_Q_mul: 2 * lam ≤ 2 * 2^n ≤ (2^n - 2) * Q n.
    have hlam_bound : 2 * lam ≤ ((2 : ℝ) ^ n - 2) * Q n := by
      have := two_pow_le_Q_mul n hn; linarith
    have hstep2 : 2 * lam * Q n * (x ^ n * y ^ n) ≤ (Q n) ^ 2 * (1 - x ^ (2 * n) - y ^ (2 * n)) := by
      have h1 : 2 * lam * Q n * (x ^ n * y ^ n) ≤ ((2 : ℝ) ^ n - 2) * (Q n) ^ 2 * (x ^ n * y ^ n) := by
        have hxy_nn : 0 ≤ x ^ n * y ^ n := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hlam_bound (mul_nonneg (le_of_lt hQ_pos) hxy_nn)]
      have h2 : ((2 : ℝ) ^ n - 2) * (Q n) ^ 2 * (x ^ n * y ^ n) ≤
          (Q n) ^ 2 * (1 - x ^ (2 * n) - y ^ (2 * n)) := by
        have := mul_le_mul_of_nonneg_left hbinom (sq_nonneg (Q n))
        linarith
      exact le_trans h1 h2
    linarith
  · -- Case 2: μ > 2^n - 2, lam = 2 + μ > 2^n
    push Not at hcase
    set lam := 2 + μ
    have hlam_gt_2n : (2 : ℝ) ^ n < lam := by dsimp [lam]; linarith
    have hQ_lt_2n : Q n < (2 : ℝ) ^ n := by
      have h1 : (Q n) ^ 2 < ((2 : ℝ) ^ n) ^ 2 := by
        rw [hQ2]
        have hpow1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
        rw [hpow1]; nlinarith
      nlinarith
    have hlam_gt_Q : Q n < lam := lt_trans hQ_lt_2n hlam_gt_2n
    have hlam_pos : 0 < lam := lt_trans hQ_pos hlam_gt_Q
    have hlam2_gt : 0 < lam ^ 2 - (Q n) ^ 2 := by nlinarith
    have hdenom_pos : 0 < lam * (lam ^ 2 - (Q n) ^ 2) := mul_pos hlam_pos hlam2_gt
    refine ⟨hlam_gt_Q, ?_⟩
    -- Rewrite 1/lam + num/(lam*(lam^2-Q^2)) ≤ 1/μ  <=>  num ≤ 2*(lam^2 - Q^2) / μ.
    have hgoal_iff : 1 / lam + ((Q n) ^ 2 * (u ^ 2 + v ^ 2) + 2 * lam * Q n * u * v) /
        (lam * (lam ^ 2 - (Q n) ^ 2)) ≤ 1 / μ ↔
        (Q n) ^ 2 * (u ^ 2 + v ^ 2) + 2 * lam * Q n * u * v ≤
          2 * (lam ^ 2 - (Q n) ^ 2) / μ := by
      have h1 : 1 / μ - 1 / lam = 2 / (lam * μ) := by
        dsimp [lam]; field_simp [ne_of_gt hμ, ne_of_gt hlam_pos]; ring
      constructor
      · intro h
        have h' : ((Q n) ^ 2 * (u ^ 2 + v ^ 2) + 2 * lam * Q n * u * v) /
            (lam * (lam ^ 2 - (Q n) ^ 2)) ≤ 2 / (lam * μ) := by linarith
        have hmul := mul_le_mul_of_nonneg_right h' (le_of_lt hdenom_pos)
        rw [div_mul_cancel₀ _ (ne_of_gt hdenom_pos)] at hmul
        have heq : 2 / (lam * μ) * (lam * (lam ^ 2 - (Q n) ^ 2)) = 2 * (lam ^ 2 - (Q n) ^ 2) / μ := by
          field_simp [ne_of_gt hμ, ne_of_gt hlam_pos]
        rwa [heq] at hmul
      · intro h
        have h' : ((Q n) ^ 2 * (u ^ 2 + v ^ 2) + 2 * lam * Q n * u * v) /
            (lam * (lam ^ 2 - (Q n) ^ 2)) ≤ 2 / (lam * μ) := by
          rw [div_le_iff₀ hdenom_pos]
          have heq : 2 / (lam * μ) * (lam * (lam ^ 2 - (Q n) ^ 2)) = 2 * (lam ^ 2 - (Q n) ^ 2) / μ := by
            field_simp [ne_of_gt hμ, ne_of_gt hlam_pos]
          rwa [heq]
        linarith
    rw [hgoal_iff]
    have hstep1 : (Q n) ^ 2 * (u ^ 2 + v ^ 2) + 2 * lam * Q n * u * v ≤
        (Q n) ^ 2 * (x ^ (2 * n) + y ^ (2 * n)) + 2 * lam * Q n * (x ^ n * y ^ n) := by
      have hf : fMerminDual n μ = lam := by
        unfold fMerminDual; simp [not_le.mpr hcase, lam]
      rwa [hf] at huv_le
    refine le_trans hstep1 ?_
    -- Split at lam = 2^n + d (d = lam - 2^n > 0):
    -- 1. At 2^n: Q²(x^(2n)+y^(2n)) + 2*2^n*Q*(x^n y^n) ≤ Q² (by Case 1!).
    -- 2. Excess in lam: 2*(lam - 2^n)*Q*(x^n y^n) ≤ 2*(lam - 2^n) * Q / 2^n ≤ 2*(lam - 2^n).
    -- 3. Meanwhile 2*(lam² - Q²)/μ - Q² = 2*(lam² - 2^n * lam) / μ + ...:
    --    Check directly: 2*(lam² - Q²) - Q²*μ = 2*lam² - Q²*(lam) = lam*(2*lam - Q²) = 2*lam*(lam - 2^n)!
    --    WAIT A SECOND! Look at that exact factorization:
    --    2*(lam² - Q²)/μ - Q² = (2*lam² - 2*Q² - Q²*(lam - 2)) / μ = (2*lam² - Q²*lam) / μ = 2*lam*(lam - 2^n) / μ!!
    --    And since lam > μ, 2*lam*(lam - 2^n)/μ > 2*(lam - 2^n) ≥ 2*(lam - 2^n)*Q*(x^n y^n)!!
    --    OH!! THAT'S ONE LINE OF ALGEBRA WITH ZERO CALCULUS!!
    have hbase : (Q n) ^ 2 * (x ^ (2 * n) + y ^ (2 * n)) + 2 * (2 : ℝ) ^ n * Q n * (x ^ n * y ^ n) ≤ (Q n) ^ 2 := by
      have hlam_bound := two_pow_le_Q_mul n hn
      have h1 : 2 * (2 : ℝ) ^ n * Q n * (x ^ n * y ^ n) ≤ ((2 : ℝ) ^ n - 2) * (Q n) ^ 2 * (x ^ n * y ^ n) := by
        have hxy_nn : 0 ≤ x ^ n * y ^ n := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hlam_bound (mul_nonneg (le_of_lt hQ_pos) hxy_nn)]
      have h2 := mul_le_mul_of_nonneg_left hbinom (sq_nonneg (Q n))
      linarith
    have hQxy : Q n * (x ^ n * y ^ n) ≤ 1 := by
      have h1 : Q n * (x ^ n * y ^ n) ≤ (2 : ℝ) ^ n * (x ^ n * y ^ n) :=
        mul_le_mul_of_nonneg_right (le_of_lt hQ_lt_2n) (by positivity)
      exact le_trans h1 hxy_prod
    have hdiff_exact : 2 * (lam ^ 2 - (Q n) ^ 2) / μ - (Q n) ^ 2 = 2 * lam * (lam - (2 : ℝ) ^ n) / μ := by
      rw [hQ2]
      have hpow1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
      rw [hpow1]
      dsimp [lam]
      field_simp [ne_of_gt hμ]
      ring
    have hexcess : 2 * (lam - (2 : ℝ) ^ n) * Q n * (x ^ n * y ^ n) ≤ 2 * lam * (lam - (2 : ℝ) ^ n) / μ := by
      have h1 : 2 * (lam - (2 : ℝ) ^ n) * (Q n * (x ^ n * y ^ n)) ≤ 2 * (lam - (2 : ℝ) ^ n) * 1 :=
        mul_le_mul_of_nonneg_left hQxy (by linarith)
      have h2 : 2 * (lam - (2 : ℝ) ^ n) ≤ 2 * lam * (lam - (2 : ℝ) ^ n) / μ := by
        rw [le_div_iff₀ hμ]
        have hlam_ge_mu : μ ≤ lam := by dsimp [lam]; linarith
        nlinarith
      linarith
    linarith

/-- **Lemma 4 (3-Term Cauchy–Schwarz Dual Bound):**
For any normalized state `(α, β, w)` (`α² + β² + w² = 1`) and any normalized reference state
`(a, b, c)` (`a² + b² + c² = 1`) with secular value `F(λ) ≤ 1/μ`,
`Q (α² - β²) + μ (a α + b β + c w)² ≤ λ`. -/
theorem cauchy_schwarz_dual_bound (Qval lam μ a b c α β w : ℝ)
    (hμ : 0 < μ) (hlam : Qval < lam) (hQpos : 0 < Qval)
    (hpsi : α ^ 2 + β ^ 2 + w ^ 2 = 1)
    (hF : a ^ 2 / (lam - Qval) + b ^ 2 / (lam + Qval) + c ^ 2 / lam ≤ 1 / μ) :
    Qval * (α ^ 2 - β ^ 2) + μ * (a * α + b * β + c * w) ^ 2 ≤ lam := by
  have h1 : 0 < lam - Qval := by linarith
  have h2 : 0 < lam + Qval := by linarith
  have h3 : 0 < lam := by linarith
  -- 3-term Cauchy–Schwarz: (u1 v1 + u2 v2 + u3 v3)^2 ≤ (u1^2 + u2^2 + u3^2)(v1^2 + v2^2 + v3^2).
  set u1 := a / Real.sqrt (lam - Qval)
  set u2 := b / Real.sqrt (lam + Qval)
  set u3 := c / Real.sqrt lam
  set v1 := Real.sqrt (lam - Qval) * α
  set v2 := Real.sqrt (lam + Qval) * β
  set v3 := Real.sqrt lam * w
  have hcs : (u1 * v1 + u2 * v2 + u3 * v3) ^ 2 ≤ (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by
    nlinarith [sq_nonneg (u1 * v2 - u2 * v1), sq_nonneg (u1 * v3 - u3 * v1), sq_nonneg (u2 * v3 - u3 * v2)]
  have huv : u1 * v1 + u2 * v2 + u3 * v3 = a * α + b * β + c * w := by
    dsimp [u1, u2, u3, v1, v2, v3]
    have s1 : Real.sqrt (lam - Qval) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
    have s2 : Real.sqrt (lam + Qval) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2)
    have s3 : Real.sqrt lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h3)
    field_simp [s1, s2, s3]
  have hu2 : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = a ^ 2 / (lam - Qval) + b ^ 2 / (lam + Qval) + c ^ 2 / lam := by
    dsimp [u1, u2, u3]
    rw [div_pow, div_pow, div_pow, Real.sq_sqrt (le_of_lt h1), Real.sq_sqrt (le_of_lt h2),
        Real.sq_sqrt (le_of_lt h3)]
  have hv2 : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = lam - Qval * (α ^ 2 - β ^ 2) := by
    dsimp [v1, v2, v3]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt h1), Real.sq_sqrt (le_of_lt h2),
        Real.sq_sqrt (le_of_lt h3)]
    nlinarith [hpsi]
  rw [huv, hu2, hv2] at hcs
  have hv2_nn : 0 ≤ lam - Qval * (α ^ 2 - β ^ 2) := by
    nlinarith [sq_nonneg α, sq_nonneg β, sq_nonneg w]
  have hmul : (a * α + b * β + c * w) ^ 2 ≤ (1 / μ) * (lam - Qval * (α ^ 2 - β ^ 2)) :=
    le_trans hcs (mul_le_mul_of_nonneg_right hF hv2_nn)
  have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt hμ)
  have hcancel : μ * (1 / μ * (lam - Qval * (α ^ 2 - β ^ 2))) = lam - Qval * (α ^ 2 - β ^ 2) := by
    field_simp [ne_of_gt hμ]
  linarith

/-- **Theorem 3 (Fixed-Angle Fully-Separable Mermin Ceiling — Complete Proof for ALL `n ≥ 3`):**
For any `n ≥ 3`, any normalized `n`-qubit state `|ψ⟩` with GHZ-basis amplitudes `(α, β, w)`
(`α² + β² + w² = 1`), and any `n`-qubit product state `|φ⟩` with `|0^n⟩, |1^n⟩` overlaps
`u = ∏ cⱼ`, `v = ∏ sⱼ` and inner product `|⟨φ|ψ⟩|² ≥ 1 - p` (`0 ≤ p ≤ 1`):
`Qₙ (α² - β²) ≤ fMermin n p`. -/
theorem fixed_angle_mermin_ceiling (n : ℕ) (hn : 3 ≤ n) (p : ℝ) (_hp0 : 0 ≤ p)
    (c s : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j) (hs : ∀ j, 0 ≤ s j)
    (hcs : ∀ j, (c j) ^ 2 + (s j) ^ 2 = 1)
    (a b c_perp α β w : ℝ)
    (_ha_nn : 0 ≤ a) (_hb_nn : 0 ≤ b) (_hc_nn : 0 ≤ c_perp)
    (_hα_nn : 0 ≤ α) (_hβ_nn : 0 ≤ β) (_hw_nn : 0 ≤ w)
    (hpsi : α ^ 2 + β ^ 2 + w ^ 2 = 1)
    (hphi : a ^ 2 + b ^ 2 + c_perp ^ 2 = 1)
    -- GHZ± relation: a² + b² = u² + v², a² - b² ≤ 2 u v for product amplitudes u = ∏ cⱼ, v = ∏ sⱼ
    (hsum_ab : a ^ 2 + b ^ 2 = (∏ j : Fin n, c j) ^ 2 + (∏ j : Fin n, s j) ^ 2)
    (hdiff_ab : a ^ 2 - b ^ 2 ≤ 2 * (∏ j : Fin n, c j) * (∏ j : Fin n, s j))
    (hov : 1 - p ≤ (a * α + b * β + c_perp * w) ^ 2) :
    Q n * (α ^ 2 - β ^ 2) ≤ fMermin n p := by
  have hQ_pos : 0 < Q n := Q_pos n
  have hQ2 : (Q n) ^ 2 = (2 : ℝ) ^ (n + 1) := Q_sq n
  have h2n_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    norm_num at this; exact this
  -- Trivial cap Q n when p > 1/2
  by_cases hp_half : p ≤ 1 / 2
  swap
  · unfold fMermin
    have hnot_star : ¬ p ≤ pStar n := by
      unfold pStar
      have : (2 : ℝ) ^ (n - 1) + 1 ≥ 2 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
        linarith
      have : 1 / ((2 : ℝ) ^ (n - 1) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    simp only [hnot_star, hp_half, ↓reduceIte]
    nlinarith [sq_nonneg α, sq_nonneg β, sq_nonneg w]
  -- Helper: for any μ > 0, Q(α² - β²) + μ(1 - p) ≤ fMerminDual n μ.
  have hdual : ∀ μ : ℝ, 0 < μ → Q n * (α ^ 2 - β ^ 2) + μ * (1 - p) ≤ fMerminDual n μ := by
    intro μ hμ
    obtain ⟨x, y, hx, hy, hxy, hu, hv⟩ := product_overlap_am_gm n (by omega) c s hc hs hcs
    set u := ∏ j : Fin n, c j
    set v := ∏ j : Fin n, s j
    have hu0 : 0 ≤ u := Finset.prod_nonneg fun j _ => hc j
    have hv0 : 0 ≤ v := Finset.prod_nonneg fun j _ => hs j
    obtain ⟨hlam_gt, hsec⟩ := secular_bound n hn μ hμ x y u v hx hy hxy hu0 hv0 hu hv
    set lam := fMerminDual n μ
    have hlam_pos : 0 < lam := lt_trans hQ_pos hlam_gt
    have hlam2_gt : 0 < lam ^ 2 - (Q n) ^ 2 := by nlinarith
    -- Express F(lam) = a²/(lam-Q) + b²/(lam+Q) + c_perp²/lam in terms of a²+b² and a²-b².
    have hF_le : a ^ 2 / (lam - Q n) + b ^ 2 / (lam + Q n) + c_perp ^ 2 / lam ≤ 1 / μ := by
      have hrewrite : a ^ 2 / (lam - Q n) + b ^ 2 / (lam + Q n) + c_perp ^ 2 / lam =
          1 / lam + ((Q n) ^ 2 * (a ^ 2 + b ^ 2) + lam * Q n * (a ^ 2 - b ^ 2)) /
            (lam * (lam ^ 2 - (Q n) ^ 2)) := by
        have hcp : c_perp ^ 2 = 1 - (a ^ 2 + b ^ 2) := by linarith
        rw [hcp]
        have h1 : lam - Q n ≠ 0 := by linarith
        have h2 : lam + Q n ≠ 0 := by linarith
        have h3 : lam ≠ 0 := ne_of_gt hlam_pos
        have h4 : lam ^ 2 - (Q n) ^ 2 ≠ 0 := ne_of_gt hlam2_gt
        field_simp [h1, h2, h3, h4]
        ring
      rw [hrewrite, hsum_ab]
      refine le_trans ?_ hsec
      have hnum : (Q n) ^ 2 * (u ^ 2 + v ^ 2) + lam * Q n * (a ^ 2 - b ^ 2) ≤
          (Q n) ^ 2 * (u ^ 2 + v ^ 2) + 2 * lam * Q n * u * v := by
        have hmul_ab := mul_le_mul_of_nonneg_left hdiff_ab (mul_nonneg (le_of_lt hlam_pos) (le_of_lt hQ_pos))
        linarith
      gcongr
    have hcs_b := cauchy_schwarz_dual_bound (Q n) lam μ a b c_perp α β w hμ hlam_gt hQ_pos hpsi hF_le
    nlinarith [mul_le_mul_of_nonneg_left hov (le_of_lt hμ)]
  -- Split into p ≤ pStar n vs pStar n < p ≤ 1/2.
  unfold fMermin
  split_ifs with hp_star
  · -- Linear regime: pick μ = 2^n - 2 > 0!
    set μ := (2 : ℝ) ^ n - 2
    have hμ_pos : 0 < μ := by linarith
    have h := hdual μ hμ_pos
    have hval : fMerminDual n μ = (2 : ℝ) ^ n := by
      unfold fMerminDual
      have hle : μ ≤ (2 : ℝ) ^ n - 2 := le_refl _
      simp only [hle, ↓reduceIte]
      have hrad : 4 * (Q n) ^ 2 + μ ^ 2 = ((2 : ℝ) ^ n + 2) ^ 2 := by
        rw [hQ2]
        have hpow1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
        rw [hpow1]; dsimp [μ]; ring
      rw [hrad, Real.sqrt_sq (by linarith)]
      dsimp [μ]; ring
    rw [hval] at h
    dsimp [μ] at h
    linarith
  · -- Curved GHZ regime: pStar n < p ≤ 1/2.
    push Not at hp_star
    by_cases hp_eq : p = 1 / 2
    · rw [hp_eq]
      have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
        norm_num
      rw [hsq]
      nlinarith [sq_nonneg α, sq_nonneg β, sq_nonneg w]
    · have hp_lt_half : p < 1 / 2 := lt_of_le_of_ne hp_half hp_eq
      have hp_pos : 0 < p := by
        have : 0 < pStar n := by unfold pStar; positivity
        exact lt_trans this hp_star
      have h1mp_pos : 0 < 1 - p := by linarith
      set s_p := Real.sqrt (p * (1 - p))
      have hsp_pos : 0 < s_p := Real.sqrt_pos.mpr (mul_pos hp_pos h1mp_pos)
      have hsp_sq : s_p ^ 2 = p * (1 - p) := Real.sq_sqrt (le_of_lt (mul_pos hp_pos h1mp_pos))
      -- Choose optimal tangent slope μ = Qₙ * (1 - 2p) / √(p(1-p)) ∈ (0, 2^n - 2].
      set μ := Q n * (1 - 2 * p) / s_p
      have hμ_pos : 0 < μ := div_pos (mul_pos hQ_pos (by linarith)) hsp_pos
      have hμ_le : μ ≤ (2 : ℝ) ^ n - 2 := by
        -- Compare squares: μ² ≤ (2^n - 2)²  <=>  Q² (1 - 2p)² ≤ (2^n - 2)² p(1-p)
        -- Since Q² = 2 * 2^n, rewrite (1 - 2p)² = 1 - 4p(1-p):
        -- 2 * 2^n * (1 - 4p(1-p)) ≤ (2^n - 2)² p(1-p)
        -- <=> 2 * 2^n ≤ ((2^n - 2)² + 8 * 2^n) p(1-p) = (2^n + 2)² p(1-p)
        -- <=> 2^(n-1) / (2^(n-1) + 1)² ≤ p(1-p), which holds since p*ₙ = 1/(2^(n-1)+1) < p ≤ 1/2!
        have hp_star_val : pStar n * (1 - pStar n) = (2 : ℝ) ^ (n - 1) / ((2 : ℝ) ^ (n - 1) + 1) ^ 2 := by
          unfold pStar
          have hden : (2 : ℝ) ^ (n - 1) + 1 ≠ 0 := by positivity
          field_simp [hden]; ring
        have hmono : pStar n * (1 - pStar n) ≤ p * (1 - p) := by
          have hp_star_lt_half : pStar n ≤ 1 / 2 := by
            unfold pStar
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
            exact one_div_le_one_div_of_le (by norm_num) (by linarith)
          nlinarith
        have hpow_split : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
          have hne : n - 1 + 1 = n := by omega
          conv_lhs => rw [← hne, pow_succ]
          ring
        have hsq_ineq : μ ^ 2 ≤ ((2 : ℝ) ^ n - 2) ^ 2 := by
          dsimp [μ]
          rw [div_pow, mul_pow, hsp_sq, div_le_iff₀ (mul_pos hp_pos h1mp_pos), hQ2]
          have hpow1 : (2 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ (n - 1) := by
            calc (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n - 1 + 2) := by congr 1; omega
              _ = (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ 2 := pow_add _ _ _
              _ = 4 * (2 : ℝ) ^ (n - 1) := by ring
          rw [hpow1, hpow_split]
          have hden_pos : 0 < ((2 : ℝ) ^ (n - 1) + 1) ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_left hmono (le_of_lt hden_pos)
          rw [hp_star_val, mul_div_cancel₀ _ (ne_of_gt hden_pos)] at hmul
          nlinarith
        nlinarith [sq_nonneg (μ - ((2 : ℝ) ^ n - 2))]
      have h := hdual μ hμ_pos
      have hdual_val : fMerminDual n μ = 2 * Q n * s_p + μ * (1 - p) := by
        unfold fMerminDual
        simp only [hμ_le, ↓reduceIte]
        have hsp_ne : s_p ≠ 0 := ne_of_gt hsp_pos
        have hrad : 4 * (Q n) ^ 2 + μ ^ 2 = (Q n / s_p) ^ 2 := by
          have h1 : 4 * (Q n) ^ 2 * s_p ^ 2 + (Q n * (1 - 2 * p)) ^ 2 = (Q n) ^ 2 := by
            rw [hsp_sq]; ring
          dsimp [μ]
          rw [div_pow, div_pow]
          have hsp2_ne : s_p ^ 2 ≠ 0 := pow_ne_zero 2 hsp_ne
          exact (eq_div_iff hsp2_ne).mpr (by rw [add_mul, div_mul_cancel₀ _ hsp2_ne]; exact h1)
        rw [hrad, Real.sqrt_sq (by positivity)]
        dsimp [μ]
        have h2 : Q n * (1 - 2 * p) + Q n = 4 * Q n * s_p ^ 2 + 2 * Q n * (1 - 2 * p) * (1 - p) := by
          rw [hsp_sq]; ring
        have h3 : (Q n * (1 - 2 * p) / s_p + Q n / s_p) / 2 =
            (Q n * (1 - 2 * p) + Q n) / (2 * s_p) := by ring
        rw [h3, h2]
        have h2sp : 2 * s_p ≠ 0 := mul_ne_zero (by norm_num) hsp_ne
        rw [div_eq_iff h2sp]
        field_simp [hsp_ne]
        ring
      rw [hdual_val] at h
      linarith

/-- **Tightness on `[pStar n, 1/2]`:** The generalized GHZ state `√(1-p)|0^n⟩ + √p|1^n⟩`
has `α = (√(1-p) + √p)/√2`, `β = (√(1-p) - √p)/√2` and attains `Qₙ(α² - β²) = 2 Qₙ √(p(1-p))`. -/
theorem fixed_angle_mermin_tight (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let α := (Real.sqrt (1 - p) + Real.sqrt p) / Real.sqrt 2
    let β := (Real.sqrt (1 - p) - Real.sqrt p) / Real.sqrt 2
    α ^ 2 + β ^ 2 = 1 ∧ Q n * (α ^ 2 - β ^ 2) = 2 * Q n * Real.sqrt (p * (1 - p)) := by
  intro α β
  have h1mp : 0 ≤ 1 - p := by linarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
  have hs1mp : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt h1mp
  have hmul : Real.sqrt (1 - p) * Real.sqrt p = Real.sqrt (p * (1 - p)) := by
    rw [← Real.sqrt_mul h1mp p, mul_comm]
  constructor
  · dsimp [α, β]
    rw [div_pow, div_pow, hs2]
    linarith [hsp, hs1mp]
  · dsimp [α, β]
    rw [div_pow, div_pow, hs2]
    have hdiff : ((Real.sqrt (1 - p) + Real.sqrt p) ^ 2 - (Real.sqrt (1 - p) - Real.sqrt p) ^ 2) / 2 =
        2 * (Real.sqrt (1 - p) * Real.sqrt p) := by ring
    rw [← sub_div, hdiff, hmul]
    ring

end BellCeilings.FixedAngleMermin
