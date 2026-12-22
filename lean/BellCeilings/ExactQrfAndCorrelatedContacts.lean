import BellCeilings.LocalChainSaturation

/-!
# Exact 3D Spin-`N` QRF Match, Bias–Quality Diamond, Correlated Heisenberg Contacts, and Physical Contact Definition

Companion module to `LocalChainModel.lean` and `LocalChainSaturation.lean`, resolving four
follow-up questions:

1. **Exact 3D match (`EQ1`):**
   - Measuring a spin-`1/2` against `N` aligned spin-`1/2`s (`j = N / 2`) by total spin
     `J = j ± 1/2` gives exact outcome probabilities
     `P(+1 | u) = 1/(N+1) + (N/(N+1)) · (1+u)/2` and `P(-1 | u) = (N/(N+1)) · (1-u)/2`,
     yielding exact expected outcome `1/(N+1) + (N/(N+1)) · u` (bias `β = 1/(N+1)`,
     quality `η = N/(N+1)`).
   - Our 3D spherical chain with weight `(â·x̂)^{2m}` and hemisphere sign readout has exact
     quality `c_m^{(S²)} = (2m + 1) / (2m + 2)` (`sphereChain_quality_exact`), which is
     **identical** to `N / (N + 1)` at `N = 2m + 1` (`j = m + 1/2`, `sphereChain_eq_qrfQuality_at_odd_N`),
     not merely a leading-order match at `j = m`.
   - `(â·x̂)^{2m}` is **not** the overlap of `2m + 1` aligned spin-`1/2`s (which is `((1+u)/2)^N`,
     nonzero at the equator `u = 0` with symmetric `S²` mean `N / (N + 2)`, matching the
     measure-and-prepare coherent POVM). Instead, `(â·x̂)^{2m}` is the squared overlap of `m`
     aligned spin-`1` (`m_z = 0`) axis states (`2m` spins).
   - Both CHSH bias signs on the singlet are recorded: opposite-sign bias lowers `S` by
     `2 / (N + 1)²` (`1.466` vs. `1.591` at `N = 3`), while same-sign bias raises `S` by
     `2 / (N + 1)²` (already exceeding `2` at `N = 5`, `j = 5/2`: `qrf_chsh_plus_N5_gt_two`).

2. **Outcome bias diamond on `S²` (`EQ2`):**
   - For every rotation-covariant nonnegative local contact weight `(w_+, w_-)` on `S²` with
     flat setting frequencies (`sAvg (u · (w_+ + w_-)) = 0`), we prove exact no-signalling
     and the exact identity `1 - (β + η) = 2 · sAvg ((1 + u) · w_-(u)) / sAvg (w_+ + w_-)`,
     giving the universal diamond `|β| + |η| ≤ 1` (`sphere_bias_quality_diamond`).
   - **Strict smooth gap (`sphere_smooth_strict_gap`):** For any continuous nonnegative densities
     `(w_+, w_-)` on `[-1, 1]` with flat `Z` and `η > 0`, `β + η < 1` strictly — so no smooth
     density attains the QRF boundary point `(1/(N+1), N/(N+1))` simultaneously.
   - **Exact antipodal match (`sphere_antipodal_exact_qrf_match`):** Pairing the actual `N`-spin
     aligned overlap `w_+(u) = ((1+u)/2)^N` with an antipodal point mass `w_- = c · 2δ(u + 1)`
     (`c = N / ((N+1)(N+2))`) enforces flat `Z` and reproduces **both** `β = 1/(N+1)` and
     `η = N/(N+1)` identically for **every** integer `N ≥ 1`.
   - **Smooth approximation (`sphere_smooth_NL_tendsto_qrf`):** Taking `w_+(u) = ((1+u)/2)^N` and
     `w_-(u) = c · ((1-u)/2)^L` gives exact closed-form `β(N,L), η(N,L)` converging to
     `(1/(N+1), N/(N+1))` as `L → ∞`.

3. **Correlated positive contacts reach Heisenberg `O(1/M²)` scaling (`EQ3`):**
   - For any `π`-periodic even nonnegative weight `W(θ) = Q(2θ)` on `S¹`, exact flat `Z` holds
     and `1 - c(Q)` is sandwiched between `(1/4)(1 - ⟨cos φ⟩_Q)` and `(1/2)(1 - ⟨cos φ⟩_Q)`
     (`corrContact_shortfall_sandwich`).
   - The explicit positive sine-state Fejér–Riesz weight
     `Q_sin(m, φ) = |∑_{k=0}^m sin(π(k+1)/(m+2)) e^{ikφ}|² ≥ 0` (degree `M = 2m`) has exact
     first moment `⟨cos φ⟩ = cos(π / (m + 2))` (`sineState_cos_moment_eq`), proving
     `1 - c_sin(m)² ≤ π² / (2(m+2)²)` (`sineState_corrContact_heisenberg_bound`) — reaching the
     `O(1/M²)` Heisenberg rate with strictly positive local weights!
   - Explicit `m = 2` staggered `S¹` product `cos²(θ - π/8) cos²(θ + π/8)` strictly beats
     independent `cos⁴ θ` (`staggered_m2_beats_indep`), and explicit `m = 2` correlated `S²`
     weight `(1 - 10 u²)²` already violates Bell's inequality (`S > 2`, `sphere_corr_m2_beats_two`),
     whereas independent `u⁴` stayed below `2`.

4. **Physical contact definition & `N = 2m + 1` on the circle (`EQ4`):**
   - Defining 1 contact = 1 spin-`1/2` coherent overlap `((1 + cos θ)/2) = cos²(θ/2)` (Fourier
     degree 1 per spin) gives exact circle qualities `N / (N + 1)` symmetrically
     (`circleCoherent_symmetric_quality`) and `(β, η) = (1/(2N+1), 2N/(2N+1))` with antipodal
     `w_-` (`circleCoherent_antipodal_quality_and_bias`).
   - Substituting `N = 2m + 1` into `1/N - 1/(2N²)` matches `1/(2m) - 3/(8m²)` identically
     through second order `O(1/m²)` (`circle_second_order_match_at_odd_N`).
-/

namespace ExactQrfAndCorrelatedContacts

open Real MeasureTheory Filter Topology LocalChainModel LocalChainSaturation

/-! ### 1. Exact 3D spin-`N` total-spin QRF vs. 3D spherical chain (`EQ1`) -/

/-- Total-spin squared eigenvalue `J_+(J_+ + 1)` for `J_+ = N/2 + 1/2`. -/
noncomputable def totalSpinPlusEig (N : ℕ) : ℝ :=
  ((N : ℝ) / 2 + 1 / 2) * ((N : ℝ) / 2 + 3 / 2)

/-- Total-spin squared eigenvalue `J_-(J_- + 1)` for `J_- = N/2 - 1/2`. -/
noncomputable def totalSpinMinusEig (N : ℕ) : ℝ :=
  ((N : ℝ) / 2 - 1 / 2) * ((N : ℝ) / 2 + 1 / 2)

/-- Spectral gap of `J_tot²` between `J = N/2 + 1/2` and `J = N/2 - 1/2` is exactly `N + 1`. -/
theorem totalSpin_spectral_gap (N : ℕ) :
    totalSpinPlusEig N - totalSpinMinusEig N = (N : ℝ) + 1 := by
  unfold totalSpinPlusEig totalSpinMinusEig
  ring

/-- Expectation of `J_tot² = J_ref² + 3/4 + J_ref · σ` for spin-`1/2` along `â` (`u = â·x̂`)
    against `N` aligned spin-`1/2`s (`j = N/2`) along `x̂`. -/
noncomputable def totalSpinExpectation (N : ℕ) (u : ℝ) : ℝ :=
  ((N : ℝ) / 2) * ((N : ℝ) / 2 + 1) + 3 / 4 + ((N : ℝ) / 2) * u

/-- Exact quantum probability of outcome `+1` (`J = N/2 + 1/2`) from spectral projection. -/
noncomputable def qrfProbPlus (N : ℕ) (u : ℝ) : ℝ :=
  (totalSpinExpectation N u - totalSpinMinusEig N) /
    (totalSpinPlusEig N - totalSpinMinusEig N)

/-- Exact quantum probability of outcome `-1` (`J = N/2 - 1/2`). -/
noncomputable def qrfProbMinus (N : ℕ) (u : ℝ) : ℝ :=
  1 - qrfProbPlus N u

/-- Exact quality `η_QRF(N) = N / (N + 1)` of measuring a spin-`1/2` against `N` aligned spins. -/
noncomputable def qrfQuality (N : ℕ) : ℝ := (N : ℝ) / ((N : ℝ) + 1)

/-- Exact outcome bias `β_QRF(N) = 1 / (N + 1)` toward `J = N/2 + 1/2`. -/
noncomputable def qrfBias (N : ℕ) : ℝ := 1 / ((N : ℝ) + 1)

theorem qrfProbPlus_eq (N : ℕ) (u : ℝ) :
    qrfProbPlus N u = qrfBias N + qrfQuality N * ((1 + u) / 2) := by
  unfold qrfProbPlus
  rw [totalSpin_spectral_gap]
  unfold totalSpinExpectation totalSpinMinusEig qrfBias qrfQuality
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]
  ring

theorem qrfProbMinus_eq (N : ℕ) (u : ℝ) :
    qrfProbMinus N u = qrfQuality N * ((1 - u) / 2) := by
  unfold qrfProbMinus
  rw [qrfProbPlus_eq]
  unfold qrfBias qrfQuality
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]
  ring

theorem qrfProb_nonneg (N : ℕ) (u : ℝ) (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    0 ≤ qrfProbPlus N u ∧ 0 ≤ qrfProbMinus N u := by
  rw [qrfProbPlus_eq, qrfProbMinus_eq]
  unfold qrfBias qrfQuality
  have h1 : 0 ≤ 1 + u := by linarith
  have h2 : 0 ≤ 1 - u := by linarith
  constructor <;> positivity

/-- Expected outcome `E[a | u] = 1/(N+1) + (N/(N+1)) · u` (exact bias + exact quality). -/
theorem qrfExpectedOutcome (N : ℕ) (u : ℝ) :
    qrfProbPlus N u - qrfProbMinus N u = qrfBias N + qrfQuality N * u := by
  rw [qrfProbPlus_eq, qrfProbMinus_eq]
  ring

/-- The total-spin QRF sits exactly on the bias–quality boundary `β + η = 1`. -/
theorem qrfBias_add_quality (N : ℕ) : qrfBias N + qrfQuality N = 1 := by
  unfold qrfBias qrfQuality
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Exact 3D spherical chain quality `c_m^{(S²)} = (∫₀¹ u · u^{2m} du) / (∫₀¹ u^{2m} du)`. -/
noncomputable def sphereChainQuality (m : ℕ) : ℝ :=
  (∫ u in (0 : ℝ)..1, u * u ^ (2 * m)) / (∫ u in (0 : ℝ)..1, u ^ (2 * m))

/-- Direct integral proof that `c_m^{(S²)} = (2m + 1) / (2m + 2)`. -/
theorem sphereChain_quality_exact (m : ℕ) :
    sphereChainQuality m = (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) := by
  unfold sphereChainQuality
  have hnum : (∫ u in (0 : ℝ)..1, u * u ^ (2 * m)) = 1 / (2 * (m : ℝ) + 2) := by
    have hpow : (fun u : ℝ => u * u ^ (2 * m)) = (fun u : ℝ => u ^ (2 * m + 1)) := by
      funext u; ring
    rw [hpow, integral_pow]
    push_cast
    ring
  have hden : (∫ u in (0 : ℝ)..1, u ^ (2 * m)) = 1 / (2 * (m : ℝ) + 1) := by
    rw [integral_pow]
    push_cast
    ring
  rw [hnum, hden]
  have h1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h1, h2]

/-- **Exact 3D match (`EQ1`):** `c_m^{(S²)}` is identical to the total-spin QRF quality
    `N / (N + 1)` at `N = 2m + 1` (i.e. `j = m + 1/2`), not merely at leading order! -/
theorem sphereChain_eq_qrfQuality_at_odd_N (m : ℕ) :
    sphereChainQuality m = qrfQuality (2 * m + 1) := by
  rw [sphereChain_quality_exact]
  unfold qrfQuality
  push_cast
  ring

/-- Normalized `S²` polar average `(1/2) ∫_{-1}^1 f(u) du`. -/
noncomputable def sAvg (f : ℝ → ℝ) : ℝ := (1 / 2) * ∫ u in (-1 : ℝ)..1, f u

/-- Squared overlap `|⟨â | x̂⟩|^{2N} = ((1 + u) / 2)^N` of `N` aligned spin-`1/2`s. -/
noncomputable def spinHalfOverlap (N : ℕ) (u : ℝ) : ℝ := ((1 + u) / 2) ^ N

private lemma integral_spinHalfOverlap_shifted (N : ℕ) :
    (∫ u in (-1 : ℝ)..1, ((1 + u) / 2) ^ N) = 2 / ((N : ℝ) + 1) := by
  have h := intervalIntegral.integral_comp_mul_add (f := fun t : ℝ => t ^ N)
    (a := (-1 : ℝ)) (b := (1 : ℝ)) (c := (1 / 2 : ℝ)) (hc := by norm_num) (d := (1 / 2 : ℝ))
  have h1 : (1 / 2 : ℝ) * (-1) + 1 / 2 = 0 := by norm_num
  have h2 : (1 / 2 : ℝ) * 1 + 1 / 2 = 1 := by norm_num
  have hfun : (fun x : ℝ => ((1 / 2 : ℝ) * x + 1 / 2) ^ N) =
      (fun u : ℝ => ((1 + u) / 2) ^ N) := by funext u; congr 1; ring
  rw [h1, h2, hfun, smul_eq_mul] at h
  norm_num at h
  simpa [div_eq_mul_inv] using h

theorem spinHalfOverlap_norm (N : ℕ) :
    sAvg (spinHalfOverlap N) = 1 / ((N : ℝ) + 1) := by
  unfold sAvg spinHalfOverlap
  rw [integral_spinHalfOverlap_shifted]
  ring

theorem spinHalfOverlap_dipole (N : ℕ) :
    sAvg (fun u => u * spinHalfOverlap N u) = (N : ℝ) / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
  unfold sAvg spinHalfOverlap
  have hrew : (fun u : ℝ => u * ((1 + u) / 2) ^ N) =
      (fun u : ℝ => 2 * ((1 + u) / 2) ^ (N + 1) - ((1 + u) / 2) ^ N) := by
    funext u; rw [pow_succ]; ring
  rw [hrew]
  have hint1 : IntervalIntegrable (fun u : ℝ => 2 * ((1 + u) / 2) ^ (N + 1)) volume (-1) 1 :=
    (continuous_const.mul (((continuous_const.add continuous_id).div_const 2).pow _)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun u : ℝ => ((1 + u) / 2) ^ N) volume (-1) 1 :=
    (((continuous_const.add continuous_id).div_const 2).pow _).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    integral_spinHalfOverlap_shifted (N + 1), integral_spinHalfOverlap_shifted N]
  push_cast
  have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

/-- The raw `S²` dipole mean of `N` aligned spin-`1/2`s is `N / (N + 2)` (matching the
    measure-and-prepare coherent POVM `j / (j + 1)`, NOT `N / (N + 1)`). -/
theorem spinHalfOverlap_mean (N : ℕ) :
    sAvg (fun u => u * spinHalfOverlap N u) / sAvg (spinHalfOverlap N) =
      (N : ℝ) / ((N : ℝ) + 2) := by
  rw [spinHalfOverlap_dipole, spinHalfOverlap_norm]
  have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h1, h2]

/-- `(â·x̂)^{2m}` is **not** `|⟨â | x̂⟩|^{2(2m+1)}`: at the equator `u = 0`, the aligned
    spin-`1/2` overlap is strictly positive `(1/2)^{2m+1}` while `0^{2m} = 0` for `m ≥ 1`.
    Instead, `u^{2m} = (u²)^m` is the `m`-copy squared overlap of spin-`1` (`m_z = 0`) axes. -/
theorem chainWeight_ne_spinHalfOverlap_at_equator (m : ℕ) (hm : 1 ≤ m) :
    (0 : ℝ) ^ (2 * m) ≠ spinHalfOverlap (2 * m + 1) 0 := by
  unfold spinHalfOverlap
  have hzero : (0 : ℝ) ^ (2 * m) = 0 := zero_pow (by omega)
  rw [hzero]
  have hpos : (0 : ℝ) < ((1 + 0) / 2) ^ (2 * m + 1) := by positivity
  exact ne_of_lt hpos

/-- Singlet CHSH with opposite-sign QRF bias at `N = 3` (`j = 3/2`): `2√2 (3/4)² - 2(1/4)² = 9√2/8 - 1/8`,
    strictly below the unbiased 3D chain value `9√2/8 ≈ 1.591`. -/
theorem qrf_chsh_minus_N3 :
    2 * Real.sqrt 2 * (qrfQuality 3) ^ 2 - 2 * (qrfBias 3) ^ 2 =
      9 * Real.sqrt 2 / 8 - 1 / 8 := by
  unfold qrfQuality qrfBias
  norm_num
  ring

/-- Singlet CHSH with same-sign QRF bias (`+2/(N+1)²`) already exceeds Bell's limit `2`
    at `N = 5` (`j = 5/2`): `2√2 (5/6)² + 2(1/6)² > 2`. -/
theorem qrf_chsh_plus_N5_gt_two :
    2 < 2 * Real.sqrt 2 * (qrfQuality 5) ^ 2 + 2 * (qrfBias 5) ^ 2 := by
  unfold qrfQuality qrfBias
  have hsq : (35 : ℝ) < 25 * Real.sqrt 2 := by
    have h1 : (35 : ℝ) ^ 2 < (25 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  norm_num
  linarith

/-! ### 2. Exact bias–quality diamond, smooth strict gap, and antipodal QRF match (`EQ2`) -/

/-- For any integrable nonnegative weights `(w_+, w_-)` on `[-1, 1]` with flat setting frequencies
    (`sAvg (u · (w_+ + w_-)) = 0`), the slack to `β + η = 1` is exactly `2 sAvg ((1+u) w_-) / sAvg s`. -/
theorem sphere_bias_quality_identity
    (wp wm : ℝ → ℝ)
    (hwp : IntervalIntegrable wp volume (-1) 1)
    (hwm : IntervalIntegrable wm volume (-1) 1)
    (huwp : IntervalIntegrable (fun u => u * wp u) volume (-1) 1)
    (huwm : IntervalIntegrable (fun u => u * wm u) volume (-1) 1)
    (hs_pos : 0 < sAvg (fun u => wp u + wm u))
    (hflat : sAvg (fun u => u * (wp u + wm u)) = 0) :
    1 - (sAvg (fun u => wp u - wm u) / sAvg (fun u => wp u + wm u) +
          sAvg (fun u => u * (wp u - wm u)) / sAvg (fun u => wp u + wm u)) =
      2 * sAvg (fun u => (1 + u) * wm u) / sAvg (fun u => wp u + wm u) := by
  have hs_ne : sAvg (fun u => wp u + wm u) ≠ 0 := ne_of_gt hs_pos
  have hsum_add : sAvg (fun u => wp u + wm u) = sAvg wp + sAvg wm := by
    unfold sAvg; rw [intervalIntegral.integral_add hwp hwm]; ring
  have hsum_sub : sAvg (fun u => wp u - wm u) = sAvg wp - sAvg wm := by
    unfold sAvg; rw [intervalIntegral.integral_sub hwp hwm]; ring
  have husum_add : sAvg (fun u => u * (wp u + wm u)) =
      sAvg (fun u => u * wp u) + sAvg (fun u => u * wm u) := by
    have hfun : (fun u => u * (wp u + wm u)) = (fun u => u * wp u + u * wm u) := by funext u; ring
    rw [hfun]; unfold sAvg; rw [intervalIntegral.integral_add huwp huwm]; ring
  have husum_sub : sAvg (fun u => u * (wp u - wm u)) =
      sAvg (fun u => u * wp u) - sAvg (fun u => u * wm u) := by
    have hfun : (fun u => u * (wp u - wm u)) = (fun u => u * wp u - u * wm u) := by funext u; ring
    rw [hfun]; unfold sAvg; rw [intervalIntegral.integral_sub huwp huwm]; ring
  have h1u : sAvg (fun u => (1 + u) * wm u) = sAvg wm + sAvg (fun u => u * wm u) := by
    have hfun : (fun u => (1 + u) * wm u) = (fun u => wm u + u * wm u) := by funext u; ring
    rw [hfun]; unfold sAvg; rw [intervalIntegral.integral_add hwm huwm]; ring
  have hu_eq : sAvg (fun u => u * wp u) = -sAvg (fun u => u * wm u) := by linarith
  rw [h1u]
  field_simp [hs_ne]
  linarith

/-- **Universal bias–quality diamond (`EQ2`):** Every flat-`Z` nonnegative local contact
    `(w_+, w_-)` on `S²` satisfies `|β| + |η| ≤ 1`. -/
theorem sphere_bias_quality_diamond
    (wp wm : ℝ → ℝ)
    (hwp : IntervalIntegrable wp volume (-1) 1)
    (hwm : IntervalIntegrable wm volume (-1) 1)
    (huwp : IntervalIntegrable (fun u => u * wp u) volume (-1) 1)
    (huwm : IntervalIntegrable (fun u => u * wm u) volume (-1) 1)
    (hwp_nn : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ wp u)
    (hwm_nn : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ wm u)
    (hs_pos : 0 < sAvg (fun u => wp u + wm u))
    (hflat : sAvg (fun u => u * (wp u + wm u)) = 0) :
    |sAvg (fun u => wp u - wm u) / sAvg (fun u => wp u + wm u)| +
      |sAvg (fun u => u * (wp u - wm u)) / sAvg (fun u => wp u + wm u)| ≤ 1 := by
  have h1 : ∀ f : ℝ → ℝ, IntervalIntegrable f volume (-1) 1 →
      (∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ f u) → 0 ≤ sAvg f := by
    intro f hf hnn
    unfold sAvg
    have hint : 0 ≤ ∫ u in (-1 : ℝ)..1, f u :=
      intervalIntegral.integral_nonneg (by norm_num) hnn
    linarith
  have hsum_add : sAvg (fun u => wp u + wm u) = sAvg wp + sAvg wm := by
    unfold sAvg; rw [intervalIntegral.integral_add hwp hwm]; ring
  have hsum_sub : sAvg (fun u => wp u - wm u) = sAvg wp - sAvg wm := by
    unfold sAvg; rw [intervalIntegral.integral_sub hwp hwm]; ring
  have husum_add : sAvg (fun u => u * (wp u + wm u)) =
      sAvg (fun u => u * wp u) + sAvg (fun u => u * wm u) := by
    have hfun : (fun u => u * (wp u + wm u)) = (fun u => u * wp u + u * wm u) := by funext u; ring
    rw [hfun]; unfold sAvg; rw [intervalIntegral.integral_add huwp huwm]; ring
  have husum_sub : sAvg (fun u => u * (wp u - wm u)) =
      sAvg (fun u => u * wp u) - sAvg (fun u => u * wm u) := by
    have hfun : (fun u => u * (wp u - wm u)) = (fun u => u * wp u - u * wm u) := by funext u; ring
    rw [hfun]; unfold sAvg; rw [intervalIntegral.integral_sub huwp huwm]; ring
  have h_1p_wm : 0 ≤ sAvg wm + sAvg (fun u => u * wm u) := by
    have heq : sAvg wm + sAvg (fun u => u * wm u) = sAvg (fun u => (1 + u) * wm u) := by
      have hfun : (fun u => (1 + u) * wm u) = (fun u => wm u + u * wm u) := by funext u; ring
      rw [hfun]; unfold sAvg; rw [intervalIntegral.integral_add hwm huwm]; ring
    rw [heq]
    refine h1 _ ?_ fun u hu => mul_nonneg (by linarith [hu.1]) (hwm_nn u hu)
    have hfun : (fun u => (1 + u) * wm u) = (fun u => wm u + u * wm u) := by funext u; ring
    rw [hfun]; exact hwm.add huwm
  have h_1m_wm : 0 ≤ sAvg wm - sAvg (fun u => u * wm u) := by
    have heq : sAvg wm - sAvg (fun u => u * wm u) = sAvg (fun u => (1 - u) * wm u) := by
      have hfun : (fun u => (1 - u) * wm u) = (fun u => wm u - u * wm u) := by funext u; ring
      rw [hfun]; unfold sAvg; rw [intervalIntegral.integral_sub hwm huwm]; ring
    rw [heq]
    refine h1 _ ?_ fun u hu => mul_nonneg (by linarith [hu.2]) (hwm_nn u hu)
    have hfun : (fun u => (1 - u) * wm u) = (fun u => wm u - u * wm u) := by funext u; ring
    rw [hfun]; exact hwm.sub huwm
  have h_1p_wp : 0 ≤ sAvg wp + sAvg (fun u => u * wp u) := by
    have heq : sAvg wp + sAvg (fun u => u * wp u) = sAvg (fun u => (1 + u) * wp u) := by
      have hfun : (fun u => (1 + u) * wp u) = (fun u => wp u + u * wp u) := by funext u; ring
      rw [hfun]; unfold sAvg; rw [intervalIntegral.integral_add hwp huwp]; ring
    rw [heq]
    refine h1 _ ?_ fun u hu => mul_nonneg (by linarith [hu.1]) (hwp_nn u hu)
    have hfun : (fun u => (1 + u) * wp u) = (fun u => wp u + u * wp u) := by funext u; ring
    rw [hfun]; exact hwp.add huwp
  have h_1m_wp : 0 ≤ sAvg wp - sAvg (fun u => u * wp u) := by
    have heq : sAvg wp - sAvg (fun u => u * wp u) = sAvg (fun u => (1 - u) * wp u) := by
      have hfun : (fun u => (1 - u) * wp u) = (fun u => wp u - u * wp u) := by funext u; ring
      rw [hfun]; unfold sAvg; rw [intervalIntegral.integral_sub hwp huwp]; ring
    rw [heq]
    refine h1 _ ?_ fun u hu => mul_nonneg (by linarith [hu.2]) (hwp_nn u hu)
    have hfun : (fun u => (1 - u) * wp u) = (fun u => wp u - u * wp u) := by funext u; ring
    rw [hfun]; exact hwp.sub huwp
  set S := sAvg (fun u => wp u + wm u)
  set B := sAvg (fun u => wp u - wm u)
  set E := sAvg (fun u => u * (wp u - wm u))
  have hB1 : B + E ≤ S := by linarith
  have hB2 : B - E ≤ S := by linarith
  have hB3 : -B + E ≤ S := by linarith
  have hB4 : -B - E ≤ S := by linarith
  have habs : |B| + |E| ≤ S := by
    rcases le_or_gt 0 B with hBp | hBn <;> rcases le_or_gt 0 E with hEp | hEn
    · rw [abs_of_nonneg hBp, abs_of_nonneg hEp]; linarith
    · rw [abs_of_nonneg hBp, abs_of_neg hEn]; linarith
    · rw [abs_of_neg hBn, abs_of_nonneg hEp]; linarith
    · rw [abs_of_neg hBn, abs_of_neg hEn]; linarith
  rw [abs_div, abs_div, abs_of_pos hs_pos, ← add_div, div_le_one hs_pos]
  exact habs

/-- **Strict gap for continuous positive densities (`EQ2`):** No continuous nonnegative contact
    `(w_+, w_-)` on `[-1, 1]` with flat `Z` and `η > 0` can reach the QRF boundary `β + η = 1`. -/
theorem sphere_smooth_strict_gap
    (wp wm : ℝ → ℝ)
    (hwp_cont : ContinuousOn wp (Set.Icc (-1 : ℝ) 1))
    (hwm_cont : ContinuousOn wm (Set.Icc (-1 : ℝ) 1))
    (hwp_nn : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ wp u)
    (hwm_nn : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ wm u)
    (hs_pos : 0 < sAvg (fun u => wp u + wm u))
    (hflat : sAvg (fun u => u * (wp u + wm u)) = 0)
    (heta_pos : 0 < sAvg (fun u => u * (wp u - wm u)) / sAvg (fun u => wp u + wm u)) :
    sAvg (fun u => wp u - wm u) / sAvg (fun u => wp u + wm u) +
      sAvg (fun u => u * (wp u - wm u)) / sAvg (fun u => wp u + wm u) < 1 := by
  have hwp : IntervalIntegrable wp volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact hwp_cont.integrableOn_Icc
  have hwm : IntervalIntegrable wm volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact hwm_cont.integrableOn_Icc
  have huwp : IntervalIntegrable (fun u => u * wp u) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact (continuousOn_id.mul hwp_cont).integrableOn_Icc
  have huwm : IntervalIntegrable (fun u => u * wm u) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact (continuousOn_id.mul hwm_cont).integrableOn_Icc
  have hid := sphere_bias_quality_identity wp wm hwp hwm huwp huwm hs_pos hflat
  -- Show there exists u₀ ∈ (-1, 1) with wm u₀ > 0 (otherwise wm = 0 on (-1, 1) ⇒ sAvg (u·wm) = 0 ⇒ η = 0).
  have hex : ∃ u₀ ∈ Set.Ioo (-1 : ℝ) 1, 0 < wm u₀ := by
    by_contra hno
    push Not at hno
    have hzero_ae : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, u * wm u = 0 := by
      intro u hu
      have hle : wm u ≤ 0 := hno u hu
      have hge : 0 ≤ wm u := hwm_nn u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
      rw [le_antisymm hle hge, mul_zero]
    have hwm_int_zero : ∫ u in (-1 : ℝ)..1, u * wm u = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hae : (fun u => u * wm u) =ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] (fun _ => (0 : ℝ)) := by
        change ∀ᵐ u ∂volume.restrict (Set.Ioc (-1 : ℝ) 1), u * wm u = 0
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hne : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]; exact measure_singleton 1
        filter_upwards [hne] with u hu hmem
        have hlt : u < 1 := lt_of_le_of_ne hmem.2 (by simpa using hu)
        exact hzero_ae u ⟨hmem.1, hlt⟩
      rw [integral_congr_ae hae, integral_zero]
    have husum_add : sAvg (fun u => u * (wp u + wm u)) =
        sAvg (fun u => u * wp u) + sAvg (fun u => u * wm u) := by
      have hfun : (fun u => u * (wp u + wm u)) = (fun u => u * wp u + u * wm u) := by funext u; ring
      rw [hfun]; unfold sAvg; rw [intervalIntegral.integral_add huwp huwm]; ring
    have husum_sub : sAvg (fun u => u * (wp u - wm u)) =
        sAvg (fun u => u * wp u) - sAvg (fun u => u * wm u) := by
      have hfun : (fun u => u * (wp u - wm u)) = (fun u => u * wp u - u * wm u) := by funext u; ring
      rw [hfun]; unfold sAvg; rw [intervalIntegral.integral_sub huwp huwm]; ring
    have hwm_savg : sAvg (fun u => u * wm u) = 0 := by unfold sAvg; rw [hwm_int_zero]; ring
    have heta_zero : sAvg (fun u => u * (wp u - wm u)) = 0 := by linarith
    rw [heta_zero, zero_div] at heta_pos
    exact lt_irrefl 0 heta_pos
  rcases hex with ⟨u₀, hu₀, hwm_pos⟩
  have hg_cont : ContinuousOn (fun u => (1 + u) * wm u) (Set.Icc (-1 : ℝ) 1) :=
    (continuousOn_const.add continuousOn_id).mul hwm_cont
  have hg_nn : ∀ u ∈ Set.Ioc (-1 : ℝ) 1, 0 ≤ (1 + u) * wm u := fun u hu =>
    mul_nonneg (by linarith [hu.1]) (hwm_nn u ⟨le_of_lt hu.1, hu.2⟩)
  have hg_pos : 0 < (1 + u₀) * wm u₀ := mul_pos (by linarith [hu₀.1]) hwm_pos
  have hint_pos : 0 < ∫ u in (-1 : ℝ)..1, (1 + u) * wm u :=
    intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hg_cont hg_nn
      ⟨u₀, ⟨le_of_lt hu₀.1, le_of_lt hu₀.2⟩, hg_pos⟩
  have hsavg_pos : 0 < sAvg (fun u => (1 + u) * wm u) := by unfold sAvg; linarith
  have hfrac_pos : 0 < 2 * sAvg (fun u => (1 + u) * wm u) / sAvg (fun u => wp u + wm u) :=
    div_pos (by linarith) hs_pos
  linarith

/-- **Exact antipodal match (`EQ2`):** Pairing the `N`-spin aligned overlap `w_+(u) = ((1+u)/2)^N`
    with an antipodal point mass `c = sAvg (u · w_+)` at `u = -1` gives exact flat `Z`
    (`sAvg (u · w_+) - c = 0`), exact bias `1/(N+1)`, and exact quality `N/(N+1)` for every `N ≥ 1`. -/
theorem sphere_antipodal_exact_qrf_match (N : ℕ) :
    let wp := spinHalfOverlap N
    let c := sAvg (fun u => u * wp u)
    (sAvg wp - c) / (sAvg wp + c) = qrfBias N ∧
    (sAvg (fun u => u * wp u) + c) / (sAvg wp + c) = qrfQuality N := by
  dsimp only
  rw [spinHalfOverlap_norm, spinHalfOverlap_dipole]
  unfold qrfBias qrfQuality
  have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
  constructor <;> (field_simp [h1, h2]; ring)

/-- Smooth `(N, L)` positive family: `w_+(u) = ((1+u)/2)^N`, `w_-(u) = c · ((1-u)/2)^L`
    with `c` fixed for exact flat `Z`. Returns `(β(N,L), η(N,L))`. -/
noncomputable def smoothBiasNL (N L : ℕ) : ℝ :=
  (((L : ℝ) / ((L : ℝ) + 2)) - ((N : ℝ) / ((N : ℝ) + 2))) /
    (((L : ℝ) / ((L : ℝ) + 2)) + ((N : ℝ) / ((N : ℝ) + 2)))

noncomputable def smoothQualityNL (N L : ℕ) : ℝ :=
  (2 * ((N : ℝ) / ((N : ℝ) + 2)) * ((L : ℝ) / ((L : ℝ) + 2))) /
    (((N : ℝ) / ((N : ℝ) + 2)) + ((L : ℝ) / ((L : ℝ) + 2)))

/-- Symmetry check: at `L = N`, the smooth symmetric `N`-spin overlap has zero bias and
    exact quality `N / (N + 2)` (matching the measure-and-prepare coherent spin-`j` POVM). -/
theorem smoothNL_symmetric (N : ℕ) (hN : 1 ≤ N) :
    smoothBiasNL N N = 0 ∧ smoothQualityNL N N = (N : ℝ) / ((N : ℝ) + 2) := by
  unfold smoothBiasNL smoothQualityNL
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden : (N : ℝ) + 2 ≠ 0 := by positivity
  constructor
  · simp
  · field_simp [hden]
    ring

/-- As `L → ∞`, the smooth `(N, L)` positive family converges to the exact QRF pair
    `(1/(N+1), N/(N+1))` for every `N ≥ 1`. -/
theorem sphere_smooth_NL_tendsto_qrf (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun L : ℕ => smoothBiasNL N L) atTop (nhds (qrfBias N)) ∧
    Tendsto (fun L : ℕ => smoothQualityNL N L) atTop (nhds (qrfQuality N)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hr1_pos : (0 : ℝ) < (N : ℝ) / ((N : ℝ) + 2) := by positivity
  have hr2 : Tendsto (fun L : ℕ => (L : ℝ) / ((L : ℝ) + 2)) atTop (nhds 1) := by
    have heq : (fun L : ℕ => (L : ℝ) / ((L : ℝ) + 2)) =
        (fun L : ℕ => 1 - 2 / ((L : ℝ) + 2)) := by
      funext L
      have hd : (L : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hd]
      ring
    rw [heq]
    have hlin : Tendsto (fun L : ℕ => (L : ℝ) + 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun L : ℕ => 2 / ((L : ℝ) + 2)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds (x := (2 : ℝ)).mul (tendsto_inv_atTop_zero.comp hlin)
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hinv
  have hden_ne : (1 : ℝ) + (N : ℝ) / ((N : ℝ) + 2) ≠ 0 := by positivity
  have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
  constructor
  · have hlim := (hr2.sub (tendsto_const_nhds (x := (N : ℝ) / ((N : ℝ) + 2)))).div
      (hr2.add (tendsto_const_nhds (x := (N : ℝ) / ((N : ℝ) + 2)))) hden_ne
    have hval : (1 - (N : ℝ) / ((N : ℝ) + 2)) / (1 + (N : ℝ) / ((N : ℝ) + 2)) = qrfBias N := by
      unfold qrfBias; field_simp [h1, h2]; ring
    rw [hval] at hlim
    exact hlim
  · have hden_ne' : (N : ℝ) / ((N : ℝ) + 2) + 1 ≠ 0 := by positivity
    have hlim := ((tendsto_const_nhds (x := 2 * ((N : ℝ) / ((N : ℝ) + 2)))).mul hr2).div
      ((tendsto_const_nhds (x := (N : ℝ) / ((N : ℝ) + 2))).add hr2) hden_ne'
    have hval : (2 * ((N : ℝ) / ((N : ℝ) + 2)) * 1) / ((N : ℝ) / ((N : ℝ) + 2) + 1) = qrfQuality N := by
      unfold qrfQuality; field_simp [h1, h2]; ring
    rw [hval] at hlim
    exact hlim

/-! ### 3. Correlated positive contacts reach Heisenberg `O(1/M²)` scaling (`EQ3`) -/

/-- Visibility `c(Q) = (∫_{-π}^π cos(φ/2) Q(φ) dφ) / (∫_{-π}^π Q(φ) dφ)` of a `π`-periodic
    even positive weight `W(θ) = Q(2θ)` on `S¹`. -/
noncomputable def corrCircleVis (Q : ℝ → ℝ) : ℝ :=
  (∫ φ in (-Real.pi)..Real.pi, Real.cos (φ / 2) * Q φ) /
    (∫ φ in (-Real.pi)..Real.pi, Q φ)

/-- First Fourier cosine moment `⟨cos φ⟩_Q = (∫_{-π}^π cos φ · Q(φ) dφ) / (∫_{-π}^π Q(φ) dφ)`. -/
noncomputable def corrFirstMoment (Q : ℝ → ℝ) : ℝ :=
  (∫ φ in (-Real.pi)..Real.pi, Real.cos φ * Q φ) /
    (∫ φ in (-Real.pi)..Real.pi, Q φ)

/-- **Universal 2-line shortfall sandwich (`EQ3`):** For every nonnegative continuous weight
    `Q(φ) ≥ 0` on `[-π, π]` with positive integral,
    `(1/4)(1 - ⟨cos φ⟩_Q) ≤ 1 - c(Q) ≤ (1/2)(1 - ⟨cos φ⟩_Q)`. -/
theorem corrContact_shortfall_sandwich (Q : ℝ → ℝ)
    (hQ_cont : Continuous Q)
    (hQ_nn : ∀ φ, 0 ≤ Q φ)
    (hQ_pos : 0 < ∫ φ in (-Real.pi)..Real.pi, Q φ) :
    (1 / 4) * (1 - corrFirstMoment Q) ≤ 1 - corrCircleVis Q ∧
    1 - corrCircleVis Q ≤ (1 / 2) * (1 - corrFirstMoment Q) := by
  have hle_pi : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  have hint_Q : IntervalIntegrable Q volume (-Real.pi) Real.pi :=
    hQ_cont.intervalIntegrable _ _
  have hint_c : IntervalIntegrable (fun φ => Real.cos (φ / 2) * Q φ) volume (-Real.pi) Real.pi :=
    ((Real.continuous_cos.comp (continuous_id.div_const 2)).mul hQ_cont).intervalIntegrable _ _
  have hint_f : IntervalIntegrable (fun φ => Real.cos φ * Q φ) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.mul hQ_cont).intervalIntegrable _ _
  have h1c : 1 - corrCircleVis Q =
      (∫ φ in (-Real.pi)..Real.pi, (1 - Real.cos (φ / 2)) * Q φ) /
        (∫ φ in (-Real.pi)..Real.pi, Q φ) := by
    unfold corrCircleVis
    have hsub : (fun φ => (1 - Real.cos (φ / 2)) * Q φ) = (fun φ => Q φ - Real.cos (φ / 2) * Q φ) := by
      funext φ; ring
    rw [hsub, intervalIntegral.integral_sub hint_Q hint_c, sub_div, div_self (ne_of_gt hQ_pos)]
  have h1f : 1 - corrFirstMoment Q =
      (∫ φ in (-Real.pi)..Real.pi, (1 - Real.cos φ) * Q φ) /
        (∫ φ in (-Real.pi)..Real.pi, Q φ) := by
    unfold corrFirstMoment
    have hsub : (fun φ => (1 - Real.cos φ) * Q φ) = (fun φ => Q φ - Real.cos φ * Q φ) := by
      funext φ; ring
    rw [hsub, intervalIntegral.integral_sub hint_Q hint_f, sub_div, div_self (ne_of_gt hQ_pos)]
  have hpt : ∀ φ ∈ Set.Icc (-Real.pi) Real.pi,
      (1 / 4) * ((1 - Real.cos φ) * Q φ) ≤ (1 - Real.cos (φ / 2)) * Q φ ∧
      (1 - Real.cos (φ / 2)) * Q φ ≤ (1 / 2) * ((1 - Real.cos φ) * Q φ) := by
    intro φ hφ
    have ht_nn : 0 ≤ Real.cos (φ / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have ht_le : Real.cos (φ / 2) ≤ 1 := Real.cos_le_one _
    have hcos_dbl : Real.cos φ = 2 * (Real.cos (φ / 2)) ^ 2 - 1 := by
      have h := Real.cos_two_mul (φ / 2)
      have h2 : 2 * (φ / 2) = φ := by ring
      rw [h2] at h; exact h
    have hq := hQ_nn φ
    have hbase1 : (1 / 4) * (1 - Real.cos φ) ≤ 1 - Real.cos (φ / 2) := by nlinarith
    have hbase2 : 1 - Real.cos (φ / 2) ≤ (1 / 2) * (1 - Real.cos φ) := by nlinarith
    constructor
    · calc (1 / 4) * ((1 - Real.cos φ) * Q φ)
          = ((1 / 4) * (1 - Real.cos φ)) * Q φ := by ring
        _ ≤ (1 - Real.cos (φ / 2)) * Q φ := mul_le_mul_of_nonneg_right hbase1 hq
    · calc (1 - Real.cos (φ / 2)) * Q φ
          ≤ ((1 / 2) * (1 - Real.cos φ)) * Q φ := mul_le_mul_of_nonneg_right hbase2 hq
        _ = (1 / 2) * ((1 - Real.cos φ) * Q φ) := by ring
  have hint_1c : IntervalIntegrable (fun φ => (1 - Real.cos (φ / 2)) * Q φ) volume (-Real.pi) Real.pi :=
    ((continuous_const.sub (Real.continuous_cos.comp (continuous_id.div_const 2))).mul hQ_cont).intervalIntegrable _ _
  have hint_1f : IntervalIntegrable (fun φ => (1 - Real.cos φ) * Q φ) volume (-Real.pi) Real.pi :=
    ((continuous_const.sub Real.continuous_cos).mul hQ_cont).intervalIntegrable _ _
  rw [h1c, h1f]
  constructor
  · rw [mul_div_assoc', ← intervalIntegral.integral_const_mul]
    exact div_le_div_of_nonneg_right
      (intervalIntegral.integral_mono_on hle_pi (hint_1f.const_mul _) hint_1c
        fun φ hφ => (hpt φ hφ).1) (le_of_lt hQ_pos)
  · rw [mul_div_assoc', ← intervalIntegral.integral_const_mul]
    exact div_le_div_of_nonneg_right
      (intervalIntegral.integral_mono_on hle_pi hint_1c (hint_1f.const_mul _)
        fun φ hφ => (hpt φ hφ).2) (le_of_lt hQ_pos)

/-- Sine-state coefficients `ψ_k = sin(π (k + 1) / (m + 2))` for `k = 0, …, m`. -/
noncomputable def sineCoeff (m : ℕ) (k : ℕ) : ℝ :=
  Real.sin (Real.pi * ((k : ℝ) + 1) / ((m : ℝ) + 2))

/-- Explicit positive sine-state Fejér–Riesz weight of degree `m` in `φ = 2θ`
    (degree `M = 2m` in `θ`), written purely over `ℝ` as `|∑_{k=0}^m ψ_k e^{ikφ}|² ≥ 0`. -/
noncomputable def sineStatePoly (m : ℕ) (φ : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (m + 1), sineCoeff m k * Real.cos ((k : ℝ) * φ)) ^ 2 +
  (∑ k ∈ Finset.range (m + 1), sineCoeff m k * Real.sin ((k : ℝ) * φ)) ^ 2

theorem sineStatePoly_nonneg (m : ℕ) (φ : ℝ) : 0 ≤ sineStatePoly m φ := by
  unfold sineStatePoly; positivity

theorem sineStatePoly_continuous (m : ℕ) : Continuous (sineStatePoly m) := by
  unfold sineStatePoly
  fun_prop

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hint_all : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simpa using (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume a b)
    | @insert j u hj ihu =>
      intro hfu
      have hfj := hfu j (Finset.mem_insert_self j u)
      have hfu' := ihu (fun k hk => hfu k (Finset.mem_insert_of_mem hk))
      have hstep : (fun x => ∑ i ∈ insert j u, f i x) = (fun x => f j x + ∑ i ∈ u, f i x) := by
        funext x; exact Finset.sum_insert hj
      rw [hstep]
      exact hfj.add hfu'
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b :=
      hint_all s (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hstep : (fun x => ∑ j ∈ insert i s, f j x) = (fun x => f i x + ∑ j ∈ s, f j x) := by
      funext x; exact Finset.sum_insert hi
    rw [hstep, intervalIntegral.integral_add hfi hfs, Finset.sum_insert hi,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-- Algebraic expansion `Q_sin(m, φ) = ∑_{j,k} ψ_j ψ_k cos((j - k) φ)`. -/
lemma sineStatePoly_expand (m : ℕ) (φ : ℝ) :
    sineStatePoly m φ =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
        sineCoeff m j * sineCoeff m k * Real.cos (((j : ℝ) - (k : ℝ)) * φ) := by
  unfold sineStatePoly
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcos : Real.cos (((j : ℝ) - (k : ℝ)) * φ) =
      Real.cos ((j : ℝ) * φ) * Real.cos ((k : ℝ) * φ) +
      Real.sin ((j : ℝ) * φ) * Real.sin ((k : ℝ) * φ) := by
    rw [sub_mul, Real.cos_sub]
  rw [hcos]
  ring

private lemma integral_cos_int_mul (n : ℤ) :
    (∫ φ in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * φ)) =
      if n = 0 then 2 * Real.pi else 0 := by
  by_cases hn : n = 0
  · subst hn; simp; ring
  · simp only [hn, ↓reduceIte]
    have hne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t => Real.sin ((n : ℝ) * t) / (n : ℝ)) (Real.cos ((n : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t => (n : ℝ) * t) (n : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (n : ℝ)
      have h2 : HasDerivAt (fun t => Real.sin ((n : ℝ) * t)) (Real.cos ((n : ℝ) * x) * (n : ℝ)) x :=
        (Real.hasDerivAt_sin ((n : ℝ) * x)).comp x h1
      have h3 : HasDerivAt (fun t => Real.sin ((n : ℝ) * t) / (n : ℝ))
          (Real.cos ((n : ℝ) * x) * (n : ℝ) / (n : ℝ)) x := h2.div_const (n : ℝ)
      simpa [mul_div_cancel_right₀ _ hne] using h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hs1 : Real.sin ((n : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi n
    have hs2 : Real.sin ((n : ℝ) * (-Real.pi)) = 0 := by
      rw [mul_neg, Real.sin_neg, hs1, neg_zero]
    rw [hs1, hs2]
    ring

/-- Normalization `∫_{-π}^π Q_sin(m, φ) dφ = 2π ∑_{k=0}^m ψ_k²`. -/
theorem sineStatePoly_integral (m : ℕ) :
    (∫ φ in (-Real.pi)..Real.pi, sineStatePoly m φ) =
      2 * Real.pi * ∑ k ∈ Finset.range (m + 1), (sineCoeff m k) ^ 2 := by
  have hfun : ∀ φ, sineStatePoly m φ =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
        sineCoeff m j * sineCoeff m k * Real.cos (((j : ℝ) - (k : ℝ)) * φ) :=
    sineStatePoly_expand m
  simp_rw [hfun]
  rw [intervalIntegral_sum _ _ _ _ (fun j _ => (by fun_prop : Continuous fun φ =>
    ∑ k ∈ Finset.range (m + 1), sineCoeff m j * sineCoeff m k * Real.cos (((j : ℝ) - (k : ℝ)) * φ)).intervalIntegrable _ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [intervalIntegral_sum _ _ _ _ (fun k _ => (by fun_prop : Continuous fun φ =>
    sineCoeff m j * sineCoeff m k * Real.cos (((j : ℝ) - (k : ℝ)) * φ)).intervalIntegrable _ _)]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (∫ φ in (-Real.pi)..Real.pi,
        sineCoeff m j * sineCoeff m k * Real.cos (((j : ℝ) - (k : ℝ)) * φ)) =
      if k = j then 2 * Real.pi * (sineCoeff m j) ^ 2 else 0 := by
    intro k _
    rw [intervalIntegral.integral_const_mul]
    have hint := integral_cos_int_mul ((j : ℤ) - (k : ℤ))
    have hcast : (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) = (j : ℝ) - (k : ℝ) := by push_cast; ring
    rw [hcast] at hint
    rw [hint]
    by_cases hkj : k = j
    · subst hkj; simp; ring
    · have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
      simp [hkj, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ j, if_pos hj]

/-- Strict positivity of `∫_{-π}^π Q_sin(m, φ) dφ`. -/
theorem sineStatePoly_integral_pos (m : ℕ) :
    0 < ∫ φ in (-Real.pi)..Real.pi, sineStatePoly m φ := by
  rw [sineStatePoly_integral]
  have hsum_pos : 0 < ∑ k ∈ Finset.range (m + 1), (sineCoeff m k) ^ 2 := by
    refine Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    unfold sineCoeff
    have harg1 : 0 < Real.pi * ((0 : ℝ) + 1) / ((m : ℝ) + 2) := by positivity
    have harg2 : Real.pi * ((0 : ℝ) + 1) / ((m : ℝ) + 2) < Real.pi := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
      nlinarith [Real.pi_pos]
    exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi harg1 harg2)
  exact mul_pos (by positivity) hsum_pos

/-- First cosine integral `∫_{-π}^π cos φ · Q_sin(m, φ) dφ = 2π ∑_{k=0}^{m-1} ψ_k ψ_{k+1}`. -/
theorem sineStatePoly_cos_integral (m : ℕ) :
    (∫ φ in (-Real.pi)..Real.pi, Real.cos φ * sineStatePoly m φ) =
      2 * Real.pi * ∑ k ∈ Finset.range m, sineCoeff m k * sineCoeff m (k + 1) := by
  have hfun : ∀ φ, Real.cos φ * sineStatePoly m φ =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
        (sineCoeff m j * sineCoeff m k / 2) *
          (Real.cos ((((j : ℤ) - (k : ℤ) + 1 : ℤ) : ℝ) * φ) +
           Real.cos ((((j : ℤ) - (k : ℤ) - 1 : ℤ) : ℝ) * φ)) := by
    intro φ
    rw [sineStatePoly_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hprod : 2 * Real.cos φ * Real.cos (((j : ℝ) - (k : ℝ)) * φ) =
        Real.cos ((((j : ℤ) - (k : ℤ) + 1 : ℤ) : ℝ) * φ) +
        Real.cos ((((j : ℤ) - (k : ℤ) - 1 : ℤ) : ℝ) * φ) := by
      push_cast
      have h1 : ((j : ℝ) - (k : ℝ) + 1) * φ = ((j : ℝ) - (k : ℝ)) * φ + φ := by ring
      have h2 : ((j : ℝ) - (k : ℝ) - 1) * φ = ((j : ℝ) - (k : ℝ)) * φ - φ := by ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring
    calc
      Real.cos φ * (sineCoeff m j * sineCoeff m k * Real.cos (((j : ℝ) - (k : ℝ)) * φ))
        = (sineCoeff m j * sineCoeff m k / 2) * (2 * Real.cos φ * Real.cos (((j : ℝ) - (k : ℝ)) * φ)) := by ring
      _ = (sineCoeff m j * sineCoeff m k / 2) *
            (Real.cos ((((j : ℤ) - (k : ℤ) + 1 : ℤ) : ℝ) * φ) +
             Real.cos ((((j : ℤ) - (k : ℤ) - 1 : ℤ) : ℝ) * φ)) := by rw [hprod]
  simp_rw [hfun]
  rw [intervalIntegral_sum _ _ _ _ (fun j _ => (by fun_prop : Continuous fun φ =>
    ∑ k ∈ Finset.range (m + 1), (sineCoeff m j * sineCoeff m k / 2) *
      (Real.cos ((((j : ℤ) - (k : ℤ) + 1 : ℤ) : ℝ) * φ) +
       Real.cos ((((j : ℤ) - (k : ℤ) - 1 : ℤ) : ℝ) * φ))).intervalIntegrable _ _)]
  have hstep : ∀ j ∈ Finset.range (m + 1),
      (∫ φ in (-Real.pi)..Real.pi, ∑ k ∈ Finset.range (m + 1),
        (sineCoeff m j * sineCoeff m k / 2) *
          (Real.cos ((((j : ℤ) - (k : ℤ) + 1 : ℤ) : ℝ) * φ) +
           Real.cos ((((j : ℤ) - (k : ℤ) - 1 : ℤ) : ℝ) * φ))) =
      Real.pi * (if j + 1 < m + 1 then sineCoeff m j * sineCoeff m (j + 1) else 0) +
      Real.pi * (if 1 ≤ j then sineCoeff m j * sineCoeff m (j - 1) else 0) := by
    intro j hj
    rw [intervalIntegral_sum _ _ _ _ (fun k _ => (by fun_prop : Continuous fun φ =>
      (sineCoeff m j * sineCoeff m k / 2) *
        (Real.cos ((((j : ℤ) - (k : ℤ) + 1 : ℤ) : ℝ) * φ) +
         Real.cos ((((j : ℤ) - (k : ℤ) - 1 : ℤ) : ℝ) * φ))).intervalIntegrable _ _)]
    have hinner : ∀ k ∈ Finset.range (m + 1),
        (∫ φ in (-Real.pi)..Real.pi,
          (sineCoeff m j * sineCoeff m k / 2) *
            (Real.cos ((((j : ℤ) - (k : ℤ) + 1 : ℤ) : ℝ) * φ) +
             Real.cos ((((j : ℤ) - (k : ℤ) - 1 : ℤ) : ℝ) * φ))) =
        (if k = j + 1 then Real.pi * (sineCoeff m j * sineCoeff m (j + 1)) else 0) +
        (if j = k + 1 then Real.pi * (sineCoeff m j * sineCoeff m k) else 0) := by
      intro k _
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          ((by fun_prop : Continuous fun φ : ℝ => Real.cos ((((j : ℤ) - (k : ℤ) + 1 : ℤ) : ℝ) * φ)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun φ : ℝ => Real.cos ((((j : ℤ) - (k : ℤ) - 1 : ℤ) : ℝ) * φ)).intervalIntegrable _ _),
        integral_cos_int_mul, integral_cos_int_mul]
      have h1 : ((j : ℤ) - (k : ℤ) + 1 = 0) ↔ (k = j + 1) := by omega
      have h2 : ((j : ℤ) - (k : ℤ) - 1 = 0) ↔ (j = k + 1) := by omega
      simp only [h1, h2]
      by_cases hc1 : k = j + 1
      · subst hc1
        have hc2 : ¬ (j = j + 1 + 1) := by omega
        simp [hc2]; ring
      · by_cases hc2 : j = k + 1
        · subst hc2
          have hc1' : ¬ (k = k + 1 + 1) := by omega
          simp [hc1']; ring
        · simp [hc1, hc2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    congr 1
    · simp only [Finset.sum_ite_eq', Finset.mem_range]
      split_ifs <;> ring
    · have h2eq : ∀ k ∈ Finset.range (m + 1),
          (if j = k + 1 then Real.pi * (sineCoeff m j * sineCoeff m k) else 0) =
          (if k = j - 1 ∧ 1 ≤ j then Real.pi * (sineCoeff m j * sineCoeff m (j - 1)) else 0) := by
        intro k _
        split_ifs with hA hB
        · have hk : k = j - 1 := by omega
          rw [hk]
        · exfalso; exact hB ⟨by omega, by omega⟩
        · exfalso; exact hA (by omega)
        · rfl
      rw [Finset.sum_congr rfl h2eq]
      by_cases h1j : 1 ≤ j
      · simp only [h1j, and_true, ↓reduceIte]
        have hmem : j - 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hj; omega)
        simp [Finset.sum_ite_eq', hmem]
      · simp [h1j]
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  have hA : (∑ j ∈ Finset.range (m + 1),
      Real.pi * (if j + 1 < m + 1 then sineCoeff m j * sineCoeff m (j + 1) else 0)) =
      Real.pi * ∑ k ∈ Finset.range m, sineCoeff m k * sineCoeff m (k + 1) := by
    rw [Finset.sum_range_succ]
    simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k + 1 < m + 1 := by have := Finset.mem_range.mp hk; omega
    simp [hk']
  have hB : (∑ j ∈ Finset.range (m + 1),
      Real.pi * (if 1 ≤ j then sineCoeff m j * sineCoeff m (j - 1) else 0)) =
      Real.pi * ∑ k ∈ Finset.range m, sineCoeff m k * sineCoeff m (k + 1) := by
    rw [Finset.sum_range_succ']
    have h0 : ¬ (1 ≤ (0 : ℕ)) := by omega
    simp only [h0, ↓reduceIte, mul_zero, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : 1 ≤ k + 1 := by omega
    simp only [h1, ↓reduceIte, Nat.add_sub_cancel]
    ring
  rw [hA, hB]
  ring

/-- Discrete sine-eigenvalue identity:
    `∑_{k=0}^{m-1} ψ_k ψ_{k+1} = cos(π / (m + 2)) · ∑_{k=0}^m ψ_k²`. -/
theorem sineCoeff_eigenvalue_identity (m : ℕ) :
    (∑ k ∈ Finset.range m, sineCoeff m k * sineCoeff m (k + 1)) =
      Real.cos (Real.pi / ((m : ℝ) + 2)) *
        ∑ k ∈ Finset.range (m + 1), (sineCoeff m k) ^ 2 := by
  set ω : ℝ := Real.pi / ((m : ℝ) + 2)
  have hstep : ∀ k : ℕ,
      2 * Real.cos ω * sineCoeff m k =
        Real.sin (((k : ℝ) + 2) * ω) + Real.sin ((k : ℝ) * ω) := by
    intro k
    unfold sineCoeff
    have h1 : Real.pi * ((k : ℝ) + 1) / ((m : ℝ) + 2) = ((k : ℝ) + 1) * ω := by
      dsimp [ω]; ring
    rw [h1]
    have ha : ((k : ℝ) + 2) * ω = ((k : ℝ) + 1) * ω + ω := by ring
    have hb : (k : ℝ) * ω = ((k : ℝ) + 1) * ω - ω := by ring
    rw [ha, hb, Real.sin_add, Real.sin_sub]
    ring
  have h2sum :
      2 * Real.cos ω * (∑ k ∈ Finset.range (m + 1), (sineCoeff m k) ^ 2) =
        (∑ k ∈ Finset.range (m + 1), sineCoeff m k * Real.sin (((k : ℝ) + 2) * ω)) +
        (∑ k ∈ Finset.range (m + 1), sineCoeff m k * Real.sin ((k : ℝ) * ω)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hstep k
    calc
      2 * Real.cos ω * (sineCoeff m k) ^ 2
        = sineCoeff m k * (2 * Real.cos ω * sineCoeff m k) := by ring
      _ = sineCoeff m k * (Real.sin (((k : ℝ) + 2) * ω) + Real.sin ((k : ℝ) * ω)) := by rw [hk]
      _ = sineCoeff m k * Real.sin (((k : ℝ) + 2) * ω) +
          sineCoeff m k * Real.sin ((k : ℝ) * ω) := by ring
  have hS1 : (∑ k ∈ Finset.range (m + 1), sineCoeff m k * Real.sin (((k : ℝ) + 2) * ω)) =
      ∑ k ∈ Finset.range m, sineCoeff m k * sineCoeff m (k + 1) := by
    rw [Finset.sum_range_succ]
    have htop : Real.sin (((m : ℝ) + 2) * ω) = 0 := by
      have hpi : ((m : ℝ) + 2) * ω = Real.pi := by
        dsimp only [ω]; field_simp [(by positivity : (m : ℝ) + 2 ≠ 0)]
      rw [hpi, Real.sin_pi]
    rw [htop, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have harg : Real.sin (((k : ℝ) + 2) * ω) = sineCoeff m (k + 1) := by
      unfold sineCoeff
      have heq : ((k : ℝ) + 2) * ω = Real.pi * (((k + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 2) := by
        dsimp only [ω]; push_cast; ring
      rw [heq]
    rw [harg]
  have hS2 : (∑ k ∈ Finset.range (m + 1), sineCoeff m k * Real.sin ((k : ℝ) * ω)) =
      ∑ k ∈ Finset.range m, sineCoeff m k * sineCoeff m (k + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, Real.sin_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have harg : Real.sin (((k + 1 : ℕ) : ℝ) * ω) = sineCoeff m k := by
      unfold sineCoeff
      have heq : ((k + 1 : ℕ) : ℝ) * ω = Real.pi * ((k : ℝ) + 1) / ((m : ℝ) + 2) := by
        dsimp only [ω]; push_cast; ring
      rw [heq]
    rw [harg, mul_comm]
  have hhalf : 2 * (∑ k ∈ Finset.range m, sineCoeff m k * sineCoeff m (k + 1)) =
      2 * (Real.cos ω * ∑ k ∈ Finset.range (m + 1), (sineCoeff m k) ^ 2) := by
    calc 2 * (∑ k ∈ Finset.range m, sineCoeff m k * sineCoeff m (k + 1))
        = (∑ k ∈ Finset.range m, sineCoeff m k * sineCoeff m (k + 1)) +
          (∑ k ∈ Finset.range m, sineCoeff m k * sineCoeff m (k + 1)) := by ring
      _ = (∑ k ∈ Finset.range (m + 1), sineCoeff m k * Real.sin (((k : ℝ) + 2) * ω)) +
          (∑ k ∈ Finset.range (m + 1), sineCoeff m k * Real.sin ((k : ℝ) * ω)) := by rw [hS1, hS2]
      _ = 2 * Real.cos ω * (∑ k ∈ Finset.range (m + 1), (sineCoeff m k) ^ 2) := h2sum.symm
      _ = 2 * (Real.cos ω * ∑ k ∈ Finset.range (m + 1), (sineCoeff m k) ^ 2) := by ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hhalf

/-- Exact first cosine moment of the sine-state Fejér–Riesz weight: `⟨cos φ⟩ = cos(π / (m + 2))`. -/
theorem sineState_cos_moment_eq (m : ℕ) :
    corrFirstMoment (sineStatePoly m) = Real.cos (Real.pi / ((m : ℝ) + 2)) := by
  unfold corrFirstMoment
  rw [sineStatePoly_cos_integral, sineStatePoly_integral, sineCoeff_eigenvalue_identity]
  have hpos : 0 < 2 * Real.pi * ∑ k ∈ Finset.range (m + 1), (sineCoeff m k) ^ 2 := by
    rw [← sineStatePoly_integral]; exact sineStatePoly_integral_pos m
  have hsum_ne : ∑ k ∈ Finset.range (m + 1), (sineCoeff m k) ^ 2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hpi_ne, hsum_ne]

/-- **Heisenberg `O(1/m²)` scaling for correlated positive contacts (`EQ3`):**
    The explicit positive degree-`2m` sine-state weight `Q_sin(m, 2θ) ≥ 0` satisfies
    `1 - c_sin(m)² ≤ π² / (2 (m + 2)²)` and `S_sin(m) ≥ 2√2 (1 - π² / (2 (m + 2)²))`. -/
theorem sineState_corrContact_heisenberg_bound (m : ℕ) :
    1 - (corrCircleVis (sineStatePoly m)) ^ 2 ≤ Real.pi ^ 2 / (2 * ((m : ℝ) + 2) ^ 2) := by
  have hs := (corrContact_shortfall_sandwich (sineStatePoly m)
    (sineStatePoly_continuous m) (sineStatePoly_nonneg m) (sineStatePoly_integral_pos m)).2
  rw [sineState_cos_moment_eq] at hs
  have hle1 : corrCircleVis (sineStatePoly m) ≤ 1 := by
    have hlow := (corrContact_shortfall_sandwich (sineStatePoly m)
      (sineStatePoly_continuous m) (sineStatePoly_nonneg m) (sineStatePoly_integral_pos m)).1
    rw [sineState_cos_moment_eq] at hlow
    have hcos : Real.cos (Real.pi / ((m : ℝ) + 2)) ≤ 1 := Real.cos_le_one _
    linarith
  have hnn : 0 ≤ corrCircleVis (sineStatePoly m) := by
    have hcos : -1 ≤ Real.cos (Real.pi / ((m : ℝ) + 2)) := Real.neg_one_le_cos _
    linarith
  -- 1 - c² = (1 - c)(1 + c) ≤ 2 (1 - c) ≤ 1 - cos(π / (m+2)) = 2 sin²(π / (2(m+2))) ≤ π² / (2(m+2)²)
  have h1c2 : 1 - (corrCircleVis (sineStatePoly m)) ^ 2 ≤ 1 - Real.cos (Real.pi / ((m : ℝ) + 2)) := by
    nlinarith
  have hsin_id : 1 - Real.cos (Real.pi / ((m : ℝ) + 2)) =
      2 * (Real.sin (Real.pi / (2 * ((m : ℝ) + 2)))) ^ 2 := by
    have h := Real.cos_two_mul (Real.pi / (2 * ((m : ℝ) + 2)))
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have h2 : 2 * (Real.pi / (2 * ((m : ℝ) + 2))) = Real.pi / ((m : ℝ) + 2) := by
      field_simp [hm2]
    rw [h2] at h
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / (2 * ((m : ℝ) + 2)))]
  have hx_nn : 0 ≤ Real.pi / (2 * ((m : ℝ) + 2)) := by positivity
  have hsin_nn : 0 ≤ Real.sin (Real.pi / (2 * ((m : ℝ) + 2))) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi hx_nn ?_
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 2))]
    nlinarith [Real.pi_pos]
  have hsin_le : Real.sin (Real.pi / (2 * ((m : ℝ) + 2))) ≤ Real.pi / (2 * ((m : ℝ) + 2)) :=
    Real.sin_le hx_nn
  have hsq : (Real.sin (Real.pi / (2 * ((m : ℝ) + 2)))) ^ 2 ≤
      (Real.pi / (2 * ((m : ℝ) + 2))) ^ 2 :=
    sq_le_sq' (by linarith) hsin_le
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  calc
    1 - (corrCircleVis (sineStatePoly m)) ^ 2
      ≤ 1 - Real.cos (Real.pi / ((m : ℝ) + 2)) := h1c2
    _ = 2 * (Real.sin (Real.pi / (2 * ((m : ℝ) + 2)))) ^ 2 := hsin_id
    _ ≤ 2 * (Real.pi / (2 * ((m : ℝ) + 2))) ^ 2 := by linarith
    _ = Real.pi ^ 2 / (2 * ((m : ℝ) + 2) ^ 2) := by field_simp [hm2]

/-- Explicit `m = 2` staggered positive weight `cos²(θ - π/8) cos²(θ + π/8)` (`Q(φ) = (cos φ + 1/√2)²`)
    strictly beats independent aligned `cos⁴ θ` (`c_2 = 128 / (45π)`). -/
theorem staggered_m2_beats_indep :
    avgAbsCos 2 < (2 / Real.pi) * (29 / 30 + Real.sqrt 2 / 3) := by
  have hc2 : avgAbsCos 2 = 128 / (45 * Real.pi) := by
    rw [avgAbsCos_succ, avgAbsCos_succ, avgAbsCos_zero]
    field_simp [(ne_of_gt Real.pi_pos)]
    ring
  rw [hc2]
  have hsq : (41 : ℝ) < 30 * Real.sqrt 2 := by
    have h1 : (41 : ℝ) ^ 2 < (30 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnum : (128 / 45 : ℝ) < 2 * (29 / 30 + Real.sqrt 2 / 3) := by linarith
  calc
    128 / (45 * Real.pi) = (128 / 45) / Real.pi := by ring
    _ < (2 * (29 / 30 + Real.sqrt 2 / 3)) / Real.pi := div_lt_div_of_pos_right hnum hpi
    _ = (2 / Real.pi) * (29 / 30 + Real.sqrt 2 / 3) := by ring

/-- **3D correlated `m = 2` beats Bell's limit (`EQ3`):**
    Whereas independent `u⁴` on `S²` stayed below `2` (`S = 25√2 / 18 ≈ 1.964`), the explicit
    degree-4 even nonnegative correlated weight `W(u) = (1 - 10 u²)² ≥ 0` has exact rational
    visibility `73 / 86` and exact CHSH `2√2 (73 / 86)² > 2`! -/
theorem sphere_corr_m2_vis_eq :
    (∫ u in (0 : ℝ)..1, u * (1 - 10 * u ^ 2) ^ 2) /
      (∫ u in (0 : ℝ)..1, (1 - 10 * u ^ 2) ^ 2) = 73 / 86 := by
  have hnum : (∫ u in (0 : ℝ)..1, u * (1 - 10 * u ^ 2) ^ 2) = 73 / 6 := by
    have hfun : (fun u : ℝ => u * (1 - 10 * u ^ 2) ^ 2) =
        (fun u : ℝ => (u ^ 1 - 20 * u ^ 3) + 100 * u ^ 5) := by funext u; ring
    rw [hfun,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun u : ℝ => u ^ 1 - 20 * u ^ 3).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ => 100 * u ^ 5).intervalIntegrable _ _),
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun u : ℝ => u ^ 1).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ => 20 * u ^ 3).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow, integral_pow]
    norm_num
  have hden : (∫ u in (0 : ℝ)..1, (1 - 10 * u ^ 2) ^ 2) = 43 / 3 := by
    have hfun : (fun u : ℝ => (1 - 10 * u ^ 2) ^ 2) =
        (fun u : ℝ => ((1 : ℝ) - 20 * u ^ 2) + 100 * u ^ 4) := by funext u; ring
    rw [hfun,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun u : ℝ => (1 : ℝ) - 20 * u ^ 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ => 100 * u ^ 4).intervalIntegrable _ _),
      intervalIntegral.integral_sub
        (intervalIntegrable_const)
        ((by fun_prop : Continuous fun u : ℝ => 20 * u ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, integral_pow, integral_pow]
    norm_num
  rw [hnum, hden]
  norm_num

theorem sphere_corr_m2_beats_two :
    2 < 2 * Real.sqrt 2 * ((73 : ℝ) / 86) ^ 2 := by
  have hsq : (86 : ℝ) ^ 4 < 2 * (73 : ℝ) ^ 4 := by norm_num
  have h1 : (1 : ℝ) < Real.sqrt 2 * ((73 : ℝ) / 86) ^ 2 := by
    have h2 : (1 : ℝ) ^ 2 < (Real.sqrt 2 * ((73 : ℝ) / 86) ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  linarith

/-! ### 4. Physical spin-`1/2` coherent contact on `S¹` & 2nd-order `N = 2m + 1` match (`EQ4`) -/

/-- Normalization of `N` aligned spin-`1/2` coherent contacts `cos^{2N}(θ/2)` on `[0, 2π]`. -/
lemma circleCoherent_integral (N : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (θ / 2)) ^ (2 * N)) = cosPowNorm N := by
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun φ : ℝ => (Real.cos φ) ^ (2 * N)) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (c := (1 / 2 : ℝ)) (hc := by norm_num)
  have h1 : (1 / 2 : ℝ) * 0 = 0 := by norm_num
  have h2 : (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi := by ring
  have hfun : (fun x : ℝ => (Real.cos ((1 / 2 : ℝ) * x)) ^ (2 * N)) =
      (fun θ : ℝ => (Real.cos (θ / 2)) ^ (2 * N)) := by funext θ; congr 2; ring
  rw [h1, h2, hfun, smul_eq_mul] at hsub
  have h2inv : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  rw [h2inv] at hsub
  have hpi : (∫ φ in (0 : ℝ)..(2 * Real.pi), (Real.cos φ) ^ (2 * N)) =
      2 * ∫ φ in (0 : ℝ)..Real.pi, (Real.cos φ) ^ (2 * N) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun φ : ℝ => (Real.cos φ) ^ (2 * N)).intervalIntegrable (μ := volume) 0 Real.pi)
      ((by fun_prop : Continuous fun φ : ℝ => (Real.cos φ) ^ (2 * N)).intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
    have hshift : (∫ φ in Real.pi..(2 * Real.pi), (Real.cos φ) ^ (2 * N)) =
        ∫ φ in (0 : ℝ)..Real.pi, (Real.cos φ) ^ (2 * N) := by
      have h := intervalIntegral.integral_comp_add_right
        (f := fun φ : ℝ => (Real.cos φ) ^ (2 * N)) (a := (0 : ℝ)) (b := Real.pi) (d := Real.pi)
      have ha : (0 : ℝ) + Real.pi = Real.pi := by ring
      have hb : Real.pi + Real.pi = 2 * Real.pi := by ring
      rw [ha, hb] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      rw [Real.cos_add_pi, pow_mul, neg_sq, ← pow_mul]
    linarith
  unfold cosPowNorm
  linarith

/-- **Physical spin-`1/2` contact on `S¹` (`EQ4`):**
    `N` aligned spin-`1/2` coherent contacts `w_+(θ) = cos^{2N}(θ/2)` have exact circle cosine
    moment `N / (N + 1)` — so symmetrically (`w_- = sin^{2N}(θ/2)`) they give `β = 0, η = N/(N+1)`. -/
theorem circleCoherent_symmetric_quality (N : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * (Real.cos (θ / 2)) ^ (2 * N)) /
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (θ / 2)) ^ (2 * N)) =
      (N : ℝ) / ((N : ℝ) + 1) := by
  have hrew : (fun θ : ℝ => Real.cos θ * (Real.cos (θ / 2)) ^ (2 * N)) =
      (fun θ : ℝ => 2 * (Real.cos (θ / 2)) ^ (2 * (N + 1)) - (Real.cos (θ / 2)) ^ (2 * N)) := by
    funext θ
    have hdbl : Real.cos θ = 2 * (Real.cos (θ / 2)) ^ 2 - 1 := by
      have h := Real.cos_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h; exact h
    rw [hdbl, show 2 * (N + 1) = 2 + 2 * N by ring, pow_add]
    ring
  rw [hrew,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ : ℝ => 2 * (Real.cos (θ / 2)) ^ (2 * (N + 1))).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ => (Real.cos (θ / 2)) ^ (2 * N)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    circleCoherent_integral (N + 1), circleCoherent_integral N, cosPowNorm_succ]
  have hpos : cosPowNorm N ≠ 0 := ne_of_gt (cosPowNorm_pos N)
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hpos, hden]
  ring

/-- With antipodal `w_-` balancing `w_+(θ) = cos^{2N}(θ/2)` on `S¹`, exact flat `Z` yields
    `β = 1 / (2N + 1)` and `η = 2N / (2N + 1)` (matching the `N`-qubit product `U(1)` QRF's
    `1/N` leading shortfall). -/
theorem circleCoherent_antipodal_quality_and_bias (N : ℕ) :
    let r : ℝ := (N : ℝ) / ((N : ℝ) + 1)
    (1 - r) / (1 + r) = 1 / (2 * (N : ℝ) + 1) ∧
    (2 * r) / (1 + r) = (2 * (N : ℝ)) / (2 * (N : ℝ) + 1) := by
  dsimp only
  have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
  constructor <;> (field_simp [h1, h2]; ring)

/-- Exact second-order algebraic match on `S¹` (`EQ4`): substituting `N = 2m + 1` into the
    `U(1)` product QRF's expansion `1/N - 1/(2N²)` matches the circle chain's `1/(2m) - 3/(8m²)`
    identically through `O(1/m²)`, leaving an `O(1/m³)` residual. -/
theorem circle_second_order_match_at_odd_N (m : ℕ) (hm : 1 ≤ m) :
    (1 / (2 * (m : ℝ) + 1) - 1 / (2 * (2 * (m : ℝ) + 1) ^ 2)) -
      (1 / (2 * (m : ℝ)) - 3 / (8 * (m : ℝ) ^ 2)) =
      (8 * (m : ℝ) + 3) / (8 * (m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) ^ 2) := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h2m1_ne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm_ne, h2m1_ne]
  ring

end ExactQrfAndCorrelatedContacts
