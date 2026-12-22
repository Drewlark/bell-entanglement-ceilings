import BellCeilings.LocalChainModel

/-!
# Macroscopic Saturation, Quantum Reference Frame Comparison, and Three-Party GHZ Chain

Companion module to `LocalChainModel.lean`, establishing:

1. **Exact finite-`m` sandwich & large-`m` saturation (`CS1`):**
   For every `m : ℕ`,
   `1 - 1 / (2m + 1) < c_m² < 1 - 1 / (2m + 2)`,
   so `2√2 (1 - 1 / (2m + 1)) < S_m < 2√2 (1 - 1 / (2m + 2))`,
   `m · (1 - c_m²) → 1 / 2`, and `S_m → 2√2` as `m → ∞` (macroscopic devices with many
   independent contacts saturate Tsirelson's bound automatically without parameter tuning).
2. **Comparison with finite Quantum Reference Frames (`CS2`):**
   - Optimal (entangled / Heisenberg-limited) `U(1)` QRF of size `M` achieves
     `S_opt(M) = 2√2 cos²(π / (M + 2))`, whose shortfall scales quadratically faster as
     `(M + 2)² (1 - cos²(π / (M + 2))) → π²` (`O(1/M²)` vs. `O(1/m)` for the `cos^{2m}` chain
     and product SQL QRFs).
   - At small size (`M = 2`, same Fourier degree as `m = 1`), both product and optimal `U(1)`
     QRFs give `S = √2 < 2`, whereas the `cos²` chain already beats Bell's limit (`S_1 > 2`).
   - In 3D (`S²`), both the optimal spin-`j` coherent projective QRF (`(2j/(2j+1))²`) and our
     3D spherical chain (`((2m+1)/(2m+2))²`) share the exact `1/j` / `1/m` leading shortfall.
3. **Three-party genuinely three-way GHZ chain (`CS3`):**
   With source `1 + cos(α + β + γ)` and the same `cos^{2m}` device–particle links:
   - strictly positive weights (`ghzChainWeight_nonneg`),
   - exact flat setting frequencies `Z_m^{(3)}(x, y, z) = (cosPowNorm m)³` (`ghzChain_flat_Z`),
   - exact zero 1-party and 2-party marginals / full no-signalling
     (`ghzChain_no_signalling_1`, `ghzChain_no_signalling_2`),
   - exact 3-party correlator `E_m^{(3)}(x, y, z) = c_m³ cos(x + y + z)` (`ghzChain_correlator_eq`),
   - exact Mermin `M_3(m) = 4 c_m³ → 4` (already `> 2` at `m = 1`: `ghzChain_mermin_one_gt_two`),
   - exact Svetlichny `S_3(m) = 4√2 c_m³ → 4√2` (already `> 4` at `m = 2`: `ghzChain_svetlichny_two_gt_four`),
   - exact large-`m` shortfall `m · (1 - c_m³) → 3 / 4` (`ghzChain_shortfall_tendsto`).
-/

namespace LocalChainSaturation

open Real MeasureTheory Filter Topology LocalChainModel

/-! ### 1. Exact finite-`m` sandwich and `S_m = 2√2 (1 - 1/(2m) + …)` saturation -/

/-- `avgAbsCos m` is strictly positive for every `m`. -/
lemma avgAbsCos_pos (m : ℕ) : 0 < avgAbsCos m := by
  induction m with
  | zero =>
    rw [avgAbsCos_zero]
    positivity
  | succ m ih =>
    rw [avgAbsCos_succ]
    positivity

/-- Lower bound `(2m + 1) / (2m + 2) ≤ c_m` from `cos² θ ≤ |cos θ|`. -/
theorem avgAbsCos_ge_ratio (m : ℕ) :
    (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) ≤ avgAbsCos m := by
  unfold avgAbsCos
  have hpos : 0 < cosPowNorm m := cosPowNorm_pos m
  rw [le_div_iff₀ hpos, ← cosPowNorm_succ]
  unfold cosPowNorm absCosPowInt
  refine intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    ((Real.continuous_cos.pow _).intervalIntegrable _ _)
    (((continuous_abs.comp Real.continuous_cos).mul (Real.continuous_cos.pow _)).intervalIntegrable _ _)
    fun θ _ => ?_
  have h1 : (Real.cos θ) ^ 2 ≤ |Real.cos θ| := by
    have habs : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hnn : 0 ≤ |Real.cos θ| := abs_nonneg _
    rw [← sq_abs]
    nlinarith
  have hpow : 0 ≤ (Real.cos θ) ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  have h2 : (Real.cos θ) ^ (2 * (m + 1)) = (Real.cos θ) ^ 2 * (Real.cos θ) ^ (2 * m) := by
    rw [show 2 * (m + 1) = 2 + 2 * m by ring, pow_add]
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 hpow

/-- Upper bound `c_m ≤ 1` from `|cos θ| ≤ 1`. -/
theorem avgAbsCos_le_one (m : ℕ) : avgAbsCos m ≤ 1 := by
  unfold avgAbsCos
  have hpos : 0 < cosPowNorm m := cosPowNorm_pos m
  rw [div_le_one hpos]
  unfold absCosPowInt cosPowNorm
  refine intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    (((continuous_abs.comp Real.continuous_cos).mul (Real.continuous_cos.pow _)).intervalIntegrable _ _)
    ((Real.continuous_cos.pow _).intervalIntegrable _ _)
    fun θ _ => ?_
  have hpow : 0 ≤ (Real.cos θ) ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  calc
    |Real.cos θ| * (Real.cos θ) ^ (2 * m)
      ≤ 1 * (Real.cos θ) ^ (2 * m) := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) hpow
    _ = (Real.cos θ) ^ (2 * m) := one_mul _

private lemma tendsto_inv_linear (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => 1 / (a * (m : ℝ) + b)) atTop (nhds 0) := by
  have hlin : Tendsto (fun m : ℕ => a * (m : ℝ) + b) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha).atTop_add tendsto_const_nhds
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp hlin

/-- Exact convergence `c_m → 1` as `m → ∞` (by elementary squeeze, no Stirling needed). -/
theorem avgAbsCos_tendsto_one : Tendsto avgAbsCos atTop (nhds 1) := by
  have hlo : Tendsto (fun m : ℕ => (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) atTop (nhds 1) := by
    have heq : (fun m : ℕ => (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2))
        = (fun m : ℕ => 1 - 1 / (2 * (m : ℝ) + 2)) := by
      funext m
      have hden : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hden]
      ring
    rw [heq]
    simpa using tendsto_const_nhds.sub (tendsto_inv_linear 2 2 (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    avgAbsCos_ge_ratio avgAbsCos_le_one

/-- **Exact finite-`m` lower bound:** `1 - 1 / (2m + 1) < c_m²` for every `m : ℕ`. -/
theorem avgAbsCos_sq_lower (m : ℕ) :
    1 - 1 / (2 * (m : ℝ) + 1) < (avgAbsCos m) ^ 2 := by
  cases m with
  | zero =>
    have h : 0 < (avgAbsCos 0) ^ 2 := sq_pos_of_pos (avgAbsCos_pos 0)
    simpa using h
  | succ k =>
    set seqL : ℕ → ℝ := fun n =>
      (avgAbsCos (n + 1)) ^ 2 / ((2 * ((n + 1 : ℕ) : ℝ)) / (2 * ((n + 1 : ℕ) : ℝ) + 1))
    have hstep : ∀ n : ℕ, seqL (n + 1) < seqL n := by
      intro n
      have hpos : 0 < (avgAbsCos (n + 1)) ^ 2 := sq_pos_of_pos (avgAbsCos_pos (n + 1))
      have h1 : (2 * ((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have h2 : (2 * ((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have h3 : (2 * ((n + 1 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
      have h4 : (2 * ((n + 1 : ℕ) : ℝ) + 3) ≠ 0 := by positivity
      have hratio : seqL (n + 1) / seqL n
          = (16 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) ^ 3) /
            ((2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 3 * (2 * ((n + 1 : ℕ) : ℝ) + 3)) := by
        simp only [seqL]
        rw [avgAbsCos_succ (n + 1)]
        push_cast
        have hc : avgAbsCos (n + 1) ≠ 0 := ne_of_gt (avgAbsCos_pos (n + 1))
        field_simp [hc, h1, h2, h3, h4]
        ring
      have hseq_pos : 0 < seqL n := by
        simp only [seqL]
        positivity
      rw [← div_lt_one hseq_pos, hratio, div_lt_one (by positivity)]
      have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
      nlinarith [sq_nonneg ((n + 1 : ℕ) : ℝ)]
    have hanti : Antitone seqL := antitone_nat_of_succ_le (fun n => le_of_lt (hstep n))
    have hlim : Tendsto seqL atTop (nhds 1) := by
      have hnum : Tendsto (fun n : ℕ => (avgAbsCos (n + 1)) ^ 2) atTop (nhds 1) := by
        have h1 : Tendsto (fun n : ℕ => avgAbsCos (n + 1)) atTop (nhds 1) :=
          avgAbsCos_tendsto_one.comp (tendsto_add_atTop_nat 1)
        simpa using h1.pow 2
      have hden : Tendsto (fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ)) / (2 * ((n + 1 : ℕ) : ℝ) + 1))
          atTop (nhds 1) := by
        have heq : (fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ)) / (2 * ((n + 1 : ℕ) : ℝ) + 1))
            = (fun n : ℕ => 1 - 1 / (2 * (n : ℝ) + 3)) := by
          funext n
          push_cast
          have h0 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
          field_simp [h0]
          ring
        rw [heq]
        simpa using tendsto_const_nhds.sub (tendsto_inv_linear 2 3 (by norm_num))
      have hdiv : Tendsto
          (fun n : ℕ => (avgAbsCos (n + 1)) ^ 2 / ((2 * ((n + 1 : ℕ) : ℝ)) / (2 * ((n + 1 : ℕ) : ℝ) + 1)))
          atTop (nhds (1 / 1)) := hnum.div hden (by norm_num)
      simpa [seqL] using hdiv
    have hge : 1 ≤ seqL (k + 1) :=
      le_of_tendsto hlim (eventually_atTop.mpr ⟨k + 1, fun n hn => hanti hn⟩)
    have hlt : 1 < seqL k := lt_of_le_of_lt hge (hstep k)
    simp only [seqL] at hlt
    have hd_pos : 0 < (2 * ((k + 1 : ℕ) : ℝ)) / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by positivity
    rw [one_lt_div hd_pos] at hlt
    have heq : (2 * ((k + 1 : ℕ) : ℝ)) / (2 * ((k + 1 : ℕ) : ℝ) + 1)
        = 1 - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
      have h0 : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h0]
      ring
    rw [← heq]
    exact hlt

/-- **Exact finite-`m` upper bound:** `c_m² < 1 - 1 / (2m + 2)` for every `m : ℕ`. -/
theorem avgAbsCos_sq_upper (m : ℕ) :
    (avgAbsCos m) ^ 2 < 1 - 1 / (2 * (m : ℝ) + 2) := by
  set seqU : ℕ → ℝ := fun n =>
    (avgAbsCos n) ^ 2 / ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2))
  have hstep : ∀ n : ℕ, seqU n < seqU (n + 1) := by
    intro n
    have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    have h4 : (2 * (n : ℝ) + 4) ≠ 0 := by positivity
    have hratio : seqU (n + 1) / seqU n
        = (16 * ((n : ℝ) + 1) ^ 3 * ((n : ℝ) + 2)) /
          ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) ^ 3) := by
      simp only [seqU, avgAbsCos_succ]
      push_cast
      have hc : avgAbsCos n ≠ 0 := ne_of_gt (avgAbsCos_pos n)
      field_simp [hc, h1, h2, h3, h4]
      ring
    have hseq_pos : 0 < seqU n := by
      simp only [seqU]
      have := avgAbsCos_pos n
      positivity
    rw [← one_lt_div hseq_pos, hratio, one_lt_div (by positivity)]
    have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith [sq_nonneg (n : ℝ)]
  have hmono : Monotone seqU := monotone_nat_of_le_succ (fun n => le_of_lt (hstep n))
  have hlim : Tendsto seqU atTop (nhds 1) := by
    have hnum : Tendsto (fun n : ℕ => (avgAbsCos n) ^ 2) atTop (nhds 1) := by
      simpa using avgAbsCos_tendsto_one.pow 2
    have hden : Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) atTop (nhds 1) := by
      have heq : (fun n : ℕ => (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2))
          = (fun n : ℕ => 1 - 1 / (2 * (n : ℝ) + 2)) := by
        funext n
        have h0 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp [h0]
        ring
      rw [heq]
      simpa using tendsto_const_nhds.sub (tendsto_inv_linear 2 2 (by norm_num))
    have hdiv : Tendsto
        (fun n : ℕ => (avgAbsCos n) ^ 2 / ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)))
        atTop (nhds (1 / 1)) := hnum.div hden (by norm_num)
    simpa [seqU] using hdiv
  have hle : seqU (m + 1) ≤ 1 :=
    ge_of_tendsto hlim (eventually_atTop.mpr ⟨m + 1, fun n hn => hmono hn⟩)
  have hlt : seqU m < 1 := lt_of_lt_of_le (hstep m) hle
  simp only [seqU] at hlt
  have hd_pos : 0 < (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) := by positivity
  rw [div_lt_one hd_pos] at hlt
  have heq : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) = 1 - 1 / (2 * (m : ℝ) + 2) := by
    have h0 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h0]
    ring
  rw [← heq]
  exact hlt

/-- **Exact finite-`m` CHSH sandwich:**
`2√2 (1 - 1/(2m + 1)) < S_m < 2√2 (1 - 1/(2m + 2))` for every `m : ℕ`. -/
theorem chain_chsh_sandwich (m : ℕ) :
    2 * Real.sqrt 2 * (1 - 1 / (2 * (m : ℝ) + 1)) < 2 * Real.sqrt 2 * (avgAbsCos m) ^ 2 ∧
    2 * Real.sqrt 2 * (avgAbsCos m) ^ 2 < 2 * Real.sqrt 2 * (1 - 1 / (2 * (m : ℝ) + 2)) := by
  have hpos : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  exact ⟨mul_lt_mul_of_pos_left (avgAbsCos_sq_lower m) hpos,
         mul_lt_mul_of_pos_left (avgAbsCos_sq_upper m) hpos⟩

/-- **Exact large-`m` shortfall limit:**
`m · (1 - c_m²) → 1 / 2`, i.e., `S_m = 2√2 (1 - 1 / (2m) + o(1/m))`. -/
theorem chain_chsh_shortfall_tendsto :
    Tendsto (fun m : ℕ => (m : ℝ) * (1 - (avgAbsCos m) ^ 2)) atTop (nhds (1 / 2)) := by
  have hlo : Tendsto (fun m : ℕ => (m : ℝ) / (2 * (m : ℝ) + 2)) atTop (nhds (1 / 2)) := by
    have heq : (fun m : ℕ => (m : ℝ) / (2 * (m : ℝ) + 2))
        = (fun m : ℕ => (1 / 2 : ℝ) - 1 / (2 * (m : ℝ) + 2)) := by
      funext m
      have h0 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h0]
      ring
    rw [heq]
    simpa using tendsto_const_nhds.sub (tendsto_inv_linear 2 2 (by norm_num))
  have hhi : Tendsto (fun m : ℕ => (m : ℝ) / (2 * (m : ℝ) + 1)) atTop (nhds (1 / 2)) := by
    have heq : (fun m : ℕ => (m : ℝ) / (2 * (m : ℝ) + 1))
        = (fun m : ℕ => (1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / (2 * (m : ℝ) + 1))) := by
      funext m
      have h0 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h0]
      ring
    rw [heq]
    simpa using tendsto_const_nhds.sub
      ((tendsto_inv_linear 2 1 (by norm_num)).const_mul (1 / 2 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun m => ?_) (fun m => ?_)
  · have hu := avgAbsCos_sq_upper m
    have hm : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have h1 : 1 / (2 * (m : ℝ) + 2) ≤ 1 - (avgAbsCos m) ^ 2 := by linarith
    calc (m : ℝ) / (2 * (m : ℝ) + 2) = (m : ℝ) * (1 / (2 * (m : ℝ) + 2)) := by ring
      _ ≤ (m : ℝ) * (1 - (avgAbsCos m) ^ 2) := mul_le_mul_of_nonneg_left h1 hm
  · have hl := avgAbsCos_sq_lower m
    have hm : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have h1 : 1 - (avgAbsCos m) ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by linarith
    calc (m : ℝ) * (1 - (avgAbsCos m) ^ 2) ≤ (m : ℝ) * (1 / (2 * (m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h1 hm
      _ = (m : ℝ) / (2 * (m : ℝ) + 1) := by ring

/-- Macroscopic saturation: `S_m = 2√2 c_m² → 2√2` as `m → ∞`. -/
theorem chain_chsh_tendsto_tsirelson :
    Tendsto (fun m : ℕ => 2 * Real.sqrt 2 * (avgAbsCos m) ^ 2) atTop (nhds (2 * Real.sqrt 2)) := by
  simpa using (avgAbsCos_tendsto_one.pow 2).const_mul (2 * Real.sqrt 2)

/-! ### 2. Quantum Reference Frame (QRF) comparison -/

/-- **Heisenberg-limited `O(1/M²)` shortfall for an optimal entangled `U(1)` QRF:**
`((M + 2)² · (1 - cos²(π / (M + 2)))) → π²`, quadratically faster than the `O(1/m)` shortfall
of both our `cos^{2m}` chain and product (SQL) quantum reference frames. -/
theorem qrf_u1_opt_shortfall_tendsto :
    Tendsto (fun M : ℕ => ((M : ℝ) + 2) ^ 2 * (1 - (Real.cos (Real.pi / ((M : ℝ) + 2))) ^ 2))
      atTop (nhds (Real.pi ^ 2)) := by
  have hsin_sq : ∀ M : ℕ,
      ((M : ℝ) + 2) ^ 2 * (1 - (Real.cos (Real.pi / ((M : ℝ) + 2))) ^ 2)
        = (Real.pi * (Real.sin (Real.pi / ((M : ℝ) + 2)) / (Real.pi / ((M : ℝ) + 2)))) ^ 2 := by
    intro M
    have h1 : 1 - (Real.cos (Real.pi / ((M : ℝ) + 2))) ^ 2 = (Real.sin (Real.pi / ((M : ℝ) + 2))) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi / ((M : ℝ) + 2))]
    rw [h1]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hM : ((M : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hpi, hM]
  simp_rw [hsin_sq]
  have hslope : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (nhds 1) := by
    have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [slope_def_field, Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using h
  have harg : Tendsto (fun M : ℕ => Real.pi / ((M : ℝ) + 2)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun M => ne_of_gt (by positivity)⟩
    have h := (tendsto_inv_linear 1 2 (by norm_num)).const_mul Real.pi
    simpa [div_eq_mul_inv] using h
  have hlim := (hslope.comp harg).const_mul Real.pi
  simpa using hlim.pow 2

/-- **Small-size separation between `cos²` chain (`m = 1`) and `U(1)` QRFs at equal Fourier
degree (`M = 2`):** Both product and optimal `M = 2` `U(1)` QRFs give `S = 2√2 cos²(π/4) = √2 < 2`,
whereas the `cos²` chain already gives `S_1 > 2`. -/
theorem qrf_small_m_separation :
    2 * Real.sqrt 2 * (Real.cos (Real.pi / 4)) ^ 2 < 2 ∧
    2 < 2 * Real.sqrt 2 * (avgAbsCos 1) ^ 2 := by
  refine ⟨?_, chain_chsh_one_gt_two⟩
  rw [Real.cos_pi_div_four]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 2 < 2 := by
    calc Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  have heq : 2 * Real.sqrt 2 * (Real.sqrt 2 / 2) ^ 2 = Real.sqrt 2 := by
    calc 2 * Real.sqrt 2 * (Real.sqrt 2 / 2) ^ 2 = Real.sqrt 2 * ((Real.sqrt 2) ^ 2 / 2) := by ring
      _ = Real.sqrt 2 * (2 / 2) := by rw [hsq]
      _ = Real.sqrt 2 := by ring
  linarith

/-- **3D coherent QRF vs. 3D spherical chain asymptotic match:**
Both the optimal 3D spin-`j` coherent projective QRF (`(2j / (2j + 1))²`) and our 3D spherical
chain (`((2m + 1) / (2m + 2))²`) have exact `1/m` leading shortfall (`→ 1`). -/
theorem qrf_3d_vs_sphere_chain_shortfall :
    Tendsto (fun j : ℕ => (j : ℝ) * (1 - ((2 * (j : ℝ)) / (2 * (j : ℝ) + 1)) ^ 2)) atTop (nhds 1) ∧
    Tendsto (fun m : ℕ => (m : ℝ) * (1 - ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2)) atTop (nhds 1) := by
  constructor
  · have heq : (fun j : ℕ => (j : ℝ) * (1 - ((2 * (j : ℝ)) / (2 * (j : ℝ) + 1)) ^ 2))
        = (fun j : ℕ => 1 - (3 * (j : ℝ) + 1) / (2 * (j : ℝ) + 1) ^ 2) := by
      funext j
      have h0 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h0]
      ring
    rw [heq]
    have hrem : Tendsto (fun j : ℕ => (3 * (j : ℝ) + 1) / (2 * (j : ℝ) + 1) ^ 2) atTop (nhds 0) := by
      have hsplit : (fun j : ℕ => (3 * (j : ℝ) + 1) / (2 * (j : ℝ) + 1) ^ 2)
          = (fun j : ℕ => (3 / 2 : ℝ) * (1 / (2 * (j : ℝ) + 1))
            - (1 / 2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) ^ 2) := by
        funext j
        have h0 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp [h0]
        ring
      rw [hsplit]
      have hinv := tendsto_inv_linear 2 1 (by norm_num)
      simpa using (hinv.const_mul (3 / 2 : ℝ)).sub ((hinv.pow 2).const_mul (1 / 2 : ℝ))
    simpa using tendsto_const_nhds.sub hrem
  · have heq : (fun m : ℕ => (m : ℝ) * (1 - ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2))
        = (fun m : ℕ => 1 - (5 * (m : ℝ) + 4) / (2 * (m : ℝ) + 2) ^ 2) := by
      funext m
      have h0 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h0]
      ring
    rw [heq]
    have hrem : Tendsto (fun m : ℕ => (5 * (m : ℝ) + 4) / (2 * (m : ℝ) + 2) ^ 2) atTop (nhds 0) := by
      have hsplit : (fun m : ℕ => (5 * (m : ℝ) + 4) / (2 * (m : ℝ) + 2) ^ 2)
          = (fun m : ℕ => (5 / 2 : ℝ) * (1 / (2 * (m : ℝ) + 2))
            - (1 : ℝ) * (1 / (2 * (m : ℝ) + 2)) ^ 2) := by
        funext m
        have h0 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp [h0]
        ring
      rw [hsplit]
      have hinv := tendsto_inv_linear 2 2 (by norm_num)
      simpa using (hinv.const_mul (5 / 2 : ℝ)).sub ((hinv.pow 2).const_mul (1 : ℝ))
    simpa using tendsto_const_nhds.sub hrem

/-! ### 3. Three-party genuinely three-way GHZ chain (`1 + cos(α + β + γ)`) -/

/-- Joint whole-history weight for three parties with genuinely three-way source
`1 + cos(α + β + γ)` and the same `cos^{2m}` device–particle links. -/
noncomputable def ghzChainWeight (m : ℕ) (x y z α β γ : ℝ) : ℝ :=
  (Real.cos (α - x)) ^ (2 * m) * (Real.cos (β - y)) ^ (2 * m) * (Real.cos (γ - z)) ^ (2 * m)
    * (1 + Real.cos (α + β + γ))

/-- Every weight in the 3-party GHZ chain is nonnegative. -/
theorem ghzChainWeight_nonneg (m : ℕ) (x y z α β γ : ℝ) :
    0 ≤ ghzChainWeight m x y z α β γ := by
  unfold ghzChainWeight
  have h1 : 0 ≤ (Real.cos (α - x)) ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  have h2 : 0 ≤ (Real.cos (β - y)) ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  have h3 : 0 ≤ (Real.cos (γ - z)) ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  have h4 : 0 ≤ 1 + Real.cos (α + β + γ) := by linarith [Real.neg_one_le_cos (α + β + γ)]
  positivity

/-- Reusable helper: `∫₀^{2π} cos^{2m}(θ - c) · (1 + cos(d + θ)) dθ = cosPowNorm m`. -/
private lemma integral_cos_pow_mul_one_add_cos (m : ℕ) (c d : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (θ - c)) ^ (2 * m) * (1 + Real.cos (d + θ)))
      = cosPowNorm m := by
  have hexp : ∀ θ : ℝ, (Real.cos (θ - c)) ^ (2 * m) * (1 + Real.cos (d + θ))
      = (Real.cos (θ - c)) ^ (2 * m)
        + Real.cos d * ((Real.cos (θ - c)) ^ (2 * m) * Real.cos θ)
        - Real.sin d * ((Real.cos (θ - c)) ^ (2 * m) * Real.sin θ) := by
    intro θ
    rw [Real.cos_add d θ]
    ring
  simp_rw [hexp]
  have h1 : IntervalIntegrable (fun θ => (Real.cos (θ - c)) ^ (2 * m)) volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).intervalIntegrable _ _
  have h2 : IntervalIntegrable
      (fun θ => Real.cos d * ((Real.cos (θ - c)) ^ (2 * m) * Real.cos θ)) volume 0 (2 * Real.pi) :=
    ((((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul
      Real.continuous_cos).const_mul _).intervalIntegrable _ _
  have h3 : IntervalIntegrable
      (fun θ => Real.sin d * ((Real.cos (θ - c)) ^ (2 * m) * Real.sin θ)) volume 0 (2 * Real.pi) :=
    ((((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul
      Real.continuous_sin).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_pow_mul_cos_eq_zero, integral_cos_pow_mul_sin_eq_zero,
      periodic_integral_shift (cos_pow_two_mul_periodic m) c]
  unfold cosPowNorm
  ring

/-- Reusable helper: `∫₀^{2π} sgnCos(θ - c) cos^{2m}(θ - c) cos(d + θ) dθ = absCosPowInt m · cos(d + c)`. -/
private lemma integral_sgnCos_mul_cos_pow_mul_cos_add (m : ℕ) (c d : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      sgnCos (θ - c) * (Real.cos (θ - c)) ^ (2 * m) * Real.cos (d + θ))
      = absCosPowInt m * Real.cos (d + c) := by
  have hshift_int : ∀ g : ℝ → ℝ, Continuous g →
      IntervalIntegrable (fun θ => sgnCos (θ - c) * g θ) volume 0 (2 * Real.pi) := by
    intro g hg
    have hsub : IntervalIntegrable (fun u => sgnCos u * g (u + c)) volume (0 - c) (2 * Real.pi - c) :=
      intervalIntegrable_sgnCos_mul_continuous (hg.comp (continuous_id.add continuous_const)) _ _
    have := hsub.comp_sub_right c
    simpa [sub_add_cancel] using this
  have hexp : ∀ θ : ℝ,
      sgnCos (θ - c) * (Real.cos (θ - c)) ^ (2 * m) * Real.cos (d + θ)
        = Real.cos d * (sgnCos (θ - c) * (Real.cos (θ - c)) ^ (2 * m) * Real.cos θ)
          - Real.sin d * (sgnCos (θ - c) * (Real.cos (θ - c)) ^ (2 * m) * Real.sin θ) := by
    intro θ
    rw [Real.cos_add d θ]
    ring
  simp_rw [hexp]
  have h1 : IntervalIntegrable
      (fun θ => Real.cos d * (sgnCos (θ - c) * (Real.cos (θ - c)) ^ (2 * m) * Real.cos θ))
      volume 0 (2 * Real.pi) := by
    have h := hshift_int (fun θ => (Real.cos (θ - c)) ^ (2 * m) * Real.cos θ)
      (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul Real.continuous_cos)
    simpa [mul_assoc] using h.const_mul (Real.cos d)
  have h2 : IntervalIntegrable
      (fun θ => Real.sin d * (sgnCos (θ - c) * (Real.cos (θ - c)) ^ (2 * m) * Real.sin θ))
      volume 0 (2 * Real.pi) := by
    have h := hshift_int (fun θ => (Real.cos (θ - c)) ^ (2 * m) * Real.sin θ)
      (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul Real.continuous_sin)
    simpa [mul_assoc] using h.const_mul (Real.sin d)
  rw [intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sgnCos_mul_cos_pow_mul_cos, integral_sgnCos_mul_cos_pow_mul_sin,
      Real.cos_add d c]
  ring

/-- **Exact flat setting frequencies for the 3-party GHZ chain:**
`Z_m^{(3)}(x, y, z) = (cosPowNorm m)³`, strictly independent of `(x, y, z)`. -/
theorem ghzChain_flat_Z (m : ℕ) (x y z : ℝ) :
    (∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
      ghzChainWeight m x y z α β γ) = (cosPowNorm m) ^ 3 := by
  have hγ : ∀ α β : ℝ,
      (∫ γ in (0 : ℝ)..(2 * Real.pi), ghzChainWeight m x y z α β γ)
        = (Real.cos (α - x)) ^ (2 * m) * (Real.cos (β - y)) ^ (2 * m) * cosPowNorm m := by
    intro α β
    have heq : (fun γ => ghzChainWeight m x y z α β γ)
        = (fun γ => ((Real.cos (α - x)) ^ (2 * m) * (Real.cos (β - y)) ^ (2 * m)) *
          ((Real.cos (γ - z)) ^ (2 * m) * (1 + Real.cos ((α + β) + γ)))) := by
      funext γ; unfold ghzChainWeight; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_cos_pow_mul_one_add_cos]
  simp_rw [hγ]
  have hβ : ∀ α : ℝ,
      (∫ β in (0 : ℝ)..(2 * Real.pi),
        (Real.cos (α - x)) ^ (2 * m) * (Real.cos (β - y)) ^ (2 * m) * cosPowNorm m)
        = (Real.cos (α - x)) ^ (2 * m) * (cosPowNorm m) ^ 2 := by
    intro α
    have heq : (fun β => (Real.cos (α - x)) ^ (2 * m) * (Real.cos (β - y)) ^ (2 * m) * cosPowNorm m)
        = (fun β => ((Real.cos (α - x)) ^ (2 * m) * cosPowNorm m) * (Real.cos (β - y)) ^ (2 * m)) := by
      funext β; ring
    rw [heq, intervalIntegral.integral_const_mul, periodic_integral_shift (cos_pow_two_mul_periodic m) y]
    unfold cosPowNorm
    ring
  simp_rw [hβ]
  rw [intervalIntegral.integral_mul_const, periodic_integral_shift (cos_pow_two_mul_periodic m) x]
  unfold cosPowNorm
  ring

/-- **Exact zero 1-party marginals (no-signalling across `A | BC`):** -/
theorem ghzChain_no_signalling_1 (m : ℕ) (x y z : ℝ) :
    (∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
      sgnCos (α - x) * ghzChainWeight m x y z α β γ) = 0 := by
  have hγ : ∀ α β : ℝ,
      (∫ γ in (0 : ℝ)..(2 * Real.pi), sgnCos (α - x) * ghzChainWeight m x y z α β γ)
        = (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m)) * (Real.cos (β - y)) ^ (2 * m) * cosPowNorm m := by
    intro α β
    have heq : (fun γ => sgnCos (α - x) * ghzChainWeight m x y z α β γ)
        = (fun γ => (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * (Real.cos (β - y)) ^ (2 * m)) *
          ((Real.cos (γ - z)) ^ (2 * m) * (1 + Real.cos ((α + β) + γ)))) := by
      funext γ; unfold ghzChainWeight; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_cos_pow_mul_one_add_cos]
  simp_rw [hγ]
  have hβ : ∀ α : ℝ,
      (∫ β in (0 : ℝ)..(2 * Real.pi),
        sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * (Real.cos (β - y)) ^ (2 * m) * cosPowNorm m)
        = (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m)) * (cosPowNorm m) ^ 2 := by
    intro α
    have heq : (fun β => sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * (Real.cos (β - y)) ^ (2 * m) * cosPowNorm m)
        = (fun β => (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * cosPowNorm m) * (Real.cos (β - y)) ^ (2 * m)) := by
      funext β; ring
    rw [heq, intervalIntegral.integral_const_mul, periodic_integral_shift (cos_pow_two_mul_periodic m) y]
    unfold cosPowNorm
    ring
  simp_rw [hβ]
  rw [intervalIntegral.integral_mul_const, integral_sgnCos_mul_cos_pow_eq_zero, zero_mul]

/-- **Exact zero 2-party marginals (no-signalling across `AB | C`, matching GHZ):** -/
theorem ghzChain_no_signalling_2 (m : ℕ) (x y z : ℝ) :
    (∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
      sgnCos (α - x) * sgnCos (β - y) * ghzChainWeight m x y z α β γ) = 0 := by
  have hγ : ∀ α β : ℝ,
      (∫ γ in (0 : ℝ)..(2 * Real.pi),
        sgnCos (α - x) * sgnCos (β - y) * ghzChainWeight m x y z α β γ)
        = (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * cosPowNorm m) *
          (sgnCos (β - y) * (Real.cos (β - y)) ^ (2 * m)) := by
    intro α β
    have heq : (fun γ => sgnCos (α - x) * sgnCos (β - y) * ghzChainWeight m x y z α β γ)
        = (fun γ => (sgnCos (α - x) * sgnCos (β - y) * (Real.cos (α - x)) ^ (2 * m) * (Real.cos (β - y)) ^ (2 * m)) *
          ((Real.cos (γ - z)) ^ (2 * m) * (1 + Real.cos ((α + β) + γ)))) := by
      funext γ; unfold ghzChainWeight; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_cos_pow_mul_one_add_cos]
    ring
  simp_rw [hγ]
  have hβ : ∀ α : ℝ,
      (∫ β in (0 : ℝ)..(2 * Real.pi),
        (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * cosPowNorm m) *
          (sgnCos (β - y) * (Real.cos (β - y)) ^ (2 * m))) = 0 := by
    intro α
    rw [intervalIntegral.integral_const_mul, integral_sgnCos_mul_cos_pow_eq_zero, mul_zero]
  simp_rw [hβ]
  simp

/-- Normalized 3-party correlator `E_m^{(3)}(x, y, z)` of the GHZ chain. -/
noncomputable def ghzChainCorrelator (m : ℕ) (x y z : ℝ) : ℝ :=
  (∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi),
    sgnCos (α - x) * sgnCos (β - y) * sgnCos (γ - z) * ghzChainWeight m x y z α β γ)
    / (cosPowNorm m) ^ 3

/-- **Exact 3-party GHZ correlator theorem:**
`E_m^{(3)}(x, y, z) = c_m³ · cos(x + y + z)` for every `m : ℕ` and all angles `x, y, z`. -/
theorem ghzChain_correlator_eq (m : ℕ) (x y z : ℝ) :
    ghzChainCorrelator m x y z = (avgAbsCos m) ^ 3 * Real.cos (x + y + z) := by
  unfold ghzChainCorrelator avgAbsCos
  have hshift_int : ∀ (c : ℝ) (g : ℝ → ℝ), Continuous g →
      IntervalIntegrable (fun t => sgnCos (t - c) * g t) volume 0 (2 * Real.pi) := by
    intro c g hg
    have hsub : IntervalIntegrable (fun u => sgnCos u * g (u + c)) volume (0 - c) (2 * Real.pi - c) :=
      intervalIntegrable_sgnCos_mul_continuous (hg.comp (continuous_id.add continuous_const)) _ _
    have := hsub.comp_sub_right c
    simpa [sub_add_cancel] using this
  have hγ : ∀ α β : ℝ,
      (∫ γ in (0 : ℝ)..(2 * Real.pi),
        sgnCos (α - x) * sgnCos (β - y) * sgnCos (γ - z) * ghzChainWeight m x y z α β γ)
        = (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * absCosPowInt m) *
          (sgnCos (β - y) * (Real.cos (β - y)) ^ (2 * m) * Real.cos ((α + z) + β)) := by
    intro α β
    have heq : (fun γ => sgnCos (α - x) * sgnCos (β - y) * sgnCos (γ - z) * ghzChainWeight m x y z α β γ)
        = (fun γ => (sgnCos (α - x) * sgnCos (β - y) * (Real.cos (α - x)) ^ (2 * m) * (Real.cos (β - y)) ^ (2 * m)) *
          (sgnCos (γ - z) * (Real.cos (γ - z)) ^ (2 * m)
            + sgnCos (γ - z) * (Real.cos (γ - z)) ^ (2 * m) * Real.cos ((α + β) + γ))) := by
      funext γ; unfold ghzChainWeight; ring
    rw [heq, intervalIntegral.integral_const_mul]
    have i1 : IntervalIntegrable (fun γ => sgnCos (γ - z) * (Real.cos (γ - z)) ^ (2 * m))
        volume 0 (2 * Real.pi) :=
      hshift_int z _ ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _)
    have i2 : IntervalIntegrable
        (fun γ => sgnCos (γ - z) * (Real.cos (γ - z)) ^ (2 * m) * Real.cos ((α + β) + γ))
        volume 0 (2 * Real.pi) := by
      have h := hshift_int z (fun γ => (Real.cos (γ - z)) ^ (2 * m) * Real.cos ((α + β) + γ))
        (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow _).mul
          (Real.continuous_cos.comp (continuous_const.add continuous_id)))
      simpa [mul_assoc] using h
    rw [intervalIntegral.integral_add i1 i2,
        integral_sgnCos_mul_cos_pow_eq_zero, zero_add,
        integral_sgnCos_mul_cos_pow_mul_cos_add]
    have ha : (α + β) + z = (α + z) + β := by ring
    rw [ha]
    ring
  simp_rw [hγ]
  have hβ : ∀ α : ℝ,
      (∫ β in (0 : ℝ)..(2 * Real.pi),
        (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * absCosPowInt m) *
          (sgnCos (β - y) * (Real.cos (β - y)) ^ (2 * m) * Real.cos ((α + z) + β)))
        = (absCosPowInt m) ^ 2 *
          (sgnCos (α - x) * (Real.cos (α - x)) ^ (2 * m) * Real.cos ((y + z) + α)) := by
    intro α
    rw [intervalIntegral.integral_const_mul, integral_sgnCos_mul_cos_pow_mul_cos_add]
    have ha : (α + z) + y = (y + z) + α := by ring
    rw [ha]
    ring
  simp_rw [hβ]
  rw [intervalIntegral.integral_const_mul, integral_sgnCos_mul_cos_pow_mul_cos_add]
  have ha : (y + z) + x = x + y + z := by ring
  rw [ha]
  have hden : cosPowNorm m ≠ 0 := ne_of_gt (cosPowNorm_pos m)
  field_simp [hden]

/-- **Exact Mermin value of the 3-party GHZ chain:** `M_3(m) = 4 c_m³`. -/
theorem ghzChain_mermin_eq (m : ℕ) :
    ghzChainCorrelator m 0 0 0
      - ghzChainCorrelator m 0 (Real.pi / 2) (Real.pi / 2)
      - ghzChainCorrelator m (Real.pi / 2) 0 (Real.pi / 2)
      - ghzChainCorrelator m (Real.pi / 2) (Real.pi / 2) 0
      = 4 * (avgAbsCos m) ^ 3 := by
  simp_rw [ghzChain_correlator_eq]
  have h0 : (0 : ℝ) + 0 + 0 = 0 := by ring
  have h1 : (0 : ℝ) + Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
  have h2 : Real.pi / 2 + 0 + Real.pi / 2 = Real.pi := by ring
  have h3 : Real.pi / 2 + Real.pi / 2 + 0 = Real.pi := by ring
  rw [h0, h1, h2, h3, Real.cos_zero, Real.cos_pi]
  ring

/-- **Exact Svetlichny value of the 3-party GHZ chain:** `S_3(m) = 4√2 c_m³`. -/
theorem ghzChain_svetlichny_eq (m : ℕ) :
    ghzChainCorrelator m 0 0 (Real.pi / 4)
      - ghzChainCorrelator m 0 (Real.pi / 2) (Real.pi / 4)
      - ghzChainCorrelator m (Real.pi / 2) 0 (Real.pi / 4)
      - ghzChainCorrelator m (Real.pi / 2) (Real.pi / 2) (Real.pi / 4)
      + ghzChainCorrelator m 0 0 (-(Real.pi / 4))
      + ghzChainCorrelator m 0 (Real.pi / 2) (-(Real.pi / 4))
      + ghzChainCorrelator m (Real.pi / 2) 0 (-(Real.pi / 4))
      - ghzChainCorrelator m (Real.pi / 2) (Real.pi / 2) (-(Real.pi / 4))
      = 4 * Real.sqrt 2 * (avgAbsCos m) ^ 3 := by
  simp_rw [ghzChain_correlator_eq]
  have a1 : (0 : ℝ) + 0 + Real.pi / 4 = Real.pi / 4 := by ring
  have a2 : (0 : ℝ) + Real.pi / 2 + Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  have a3 : Real.pi / 2 + 0 + Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  have a4 : Real.pi / 2 + Real.pi / 2 + Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
  have a5 : (0 : ℝ) + 0 + -(Real.pi / 4) = -(Real.pi / 4) := by ring
  have a6 : (0 : ℝ) + Real.pi / 2 + -(Real.pi / 4) = Real.pi / 4 := by ring
  have a7 : Real.pi / 2 + 0 + -(Real.pi / 4) = Real.pi / 4 := by ring
  have a8 : Real.pi / 2 + Real.pi / 2 + -(Real.pi / 4) = Real.pi - Real.pi / 4 := by ring
  rw [a1, a2, a3, a4, a5, a6, a7, a8, Real.cos_pi_sub, Real.cos_add_pi, Real.cos_neg,
      Real.cos_pi_div_four]
  ring

/-- Already at `m = 1` (`cos²`), the 3-party GHZ chain beats the local Mermin bound `2`:
`M_3(1) = 2048 / (27 π³) ≈ 2.446 > 2`. -/
theorem ghzChain_mermin_one_gt_two :
    2 < 4 * (avgAbsCos 1) ^ 3 := by
  rw [avgAbsCos_one]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi3 : Real.pi ^ 3 < (3.15 : ℝ) ^ 3 := by
    have h2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hden : (0 : ℝ) < (3 * Real.pi) ^ 3 := by positivity
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ hden]
  nlinarith

/-- At `m = 2` (`cos⁴`), the 3-party GHZ chain beats the biseparable Svetlichny bound `4`:
`S_3(2) ≈ 4.199 > 4`. -/
theorem ghzChain_svetlichny_two_gt_four :
    4 < 4 * Real.sqrt 2 * (avgAbsCos 2) ^ 3 := by
  have hc2 : avgAbsCos 2 = 128 / (45 * Real.pi) := by
    have h := avgAbsCos_succ 1
    rw [avgAbsCos_one] at h
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [h]
    norm_num
    field_simp [hpi]
    ring
  rw [hc2]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi3 : Real.pi ^ 3 < (3.15 : ℝ) ^ 3 := by
    have h2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hsq2 : (1.414 : ℝ) < Real.sqrt 2 := by
    calc (1.414 : ℝ) = Real.sqrt ((1.414 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hden : (0 : ℝ) < (45 * Real.pi) ^ 3 := by positivity
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ hden]
  nlinarith

/-- **3-party macroscopic saturation and exact `3 / (4m)` shortfall:**
`M_3(m) → 4`, `S_3(m) → 4√2`, and `m · (1 - c_m³) → 3 / 4` as `m → ∞`. -/
theorem ghzChain_saturation_and_shortfall :
    Tendsto (fun m : ℕ => 4 * (avgAbsCos m) ^ 3) atTop (nhds 4) ∧
    Tendsto (fun m : ℕ => 4 * Real.sqrt 2 * (avgAbsCos m) ^ 3) atTop (nhds (4 * Real.sqrt 2)) ∧
    Tendsto (fun m : ℕ => (m : ℝ) * (1 - (avgAbsCos m) ^ 3)) atTop (nhds (3 / 4)) := by
  have hc3 : Tendsto (fun m : ℕ => (avgAbsCos m) ^ 3) atTop (nhds 1) := by
    simpa using avgAbsCos_tendsto_one.pow 3
  refine ⟨by simpa using hc3.const_mul 4, by simpa using hc3.const_mul (4 * Real.sqrt 2), ?_⟩
  have hfac : ∀ m : ℕ,
      (m : ℝ) * (1 - (avgAbsCos m) ^ 3)
        = ((m : ℝ) * (1 - (avgAbsCos m) ^ 2)) *
          ((1 + avgAbsCos m + (avgAbsCos m) ^ 2) / (1 + avgAbsCos m)) := by
    intro m
    have hden : 1 + avgAbsCos m ≠ 0 := by linarith [avgAbsCos_pos m]
    field_simp [hden]
    ring
  simp_rw [hfac]
  have hrat : Tendsto
      (fun m : ℕ => (1 + avgAbsCos m + (avgAbsCos m) ^ 2) / (1 + avgAbsCos m))
      atTop (nhds (3 / 2)) := by
    have hnum : Tendsto (fun m : ℕ => 1 + avgAbsCos m + (avgAbsCos m) ^ 2) atTop (nhds 3) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).add avgAbsCos_tendsto_one).add (avgAbsCos_tendsto_one.pow 2)
      norm_num at this
      exact this
    have hden : Tendsto (fun m : ℕ => 1 + avgAbsCos m) atTop (nhds 2) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).add avgAbsCos_tendsto_one
      norm_num at this
      exact this
    exact hnum.div hden (by norm_num)
  have hmul := chain_chsh_shortfall_tendsto.mul hrat
  norm_num at hmul
  exact hmul

end LocalChainSaturation
