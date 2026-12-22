import Mathlib

/-!
# Forward-Only Random Matrix Sources (Weyl / Dyson / Krishnapur)

This module formalises the exact geometric, differential, and algebraic identities connecting
forward-only random matrix ensembles to Bell correlations without future conditioning:

1. **Weyl / `SU(2) ≅ S³` Jacobian (`DW1`):** In hyperspherical coordinates `(ψ, θ, φ)` on `S³`
   (eigen-angle half-difference `ψ = (α - β)/2` and Bloch axis `(θ, φ)`), the metric Gram
   determinant is `sin⁴ ψ · sin² θ`, giving volume element `sin² ψ · sin θ = ((1 - cos(α - β))/2) sin θ`,
   matching `‖e^{iα} - e^{iβ}‖² = 2(1 - cos(α - β))` (Weyl 1925, 1939; Dyson 1962). Relabelling
   one side's outcomes gives `1 + cos(α - β)`, exact flat setting frequencies, and `S = 2√2`.
2. **Doob–Dyson intertwining (`DW2`):** For any `C²` radial function `f(ψ)` and `sin ψ ≠ 0`,
   `(1 / sin ψ) (∂_ψ² + 1)(sin ψ · f) = f'' + 2 cot ψ · f'`, identifying the radial Laplacian on
   `SU(2) ≅ S³` (forward-only Dyson Brownian motion, zero exclusion, survival probability 1) with
   Doob's `h`-transform (`h(ψ) = sin ψ`) of the killed two-sided taboo walk, with exact `SU(2)`
   character eigenvalues `-n(n + 2)` (spectral gap `3`, or `8` on parity-even `SO(3)`).
3. **Zero distant-angle leakage (`DW3`):** Summing `1 - cos(α - β)` over antipodal pairs `{x, x + π}`
   is independent of `β`, so `I(X; β) = I(Y; α) = I(X; Y) = 0` (while `circle_sharp_readout_rigidity`
   in `TabooBornSpinor.lean` still forces `I(X; α) = log₂(N/2)` per lab at `V = 1`).
4. **Extensions (`DW4`):**
   - *Partly entangled states `|ψ_γ⟩`:* The exact same unmodified Haar `U(2)` coupling
     `(1 + cos Δ)/2` reproduces every `|ψ_γ⟩` with exact flat `Z ≡ 4` via local Möbius-weighted
     readouts.
   - *3D spin (`S² × S²`):* Under inverse stereographic projection `ℂ → S²`,
     `(1 - a · b)/2 = ‖z - w‖² / ((1 + ‖z‖²)(1 + ‖w‖²))`, turning Krishnapur's (2009) complex
     spherical ensemble `A⁻¹ B` into the exact 3D singlet coupling `1 - a · b` with flat `Z ≡ 4`.
   - *Three parties (`U(3)`):* The Weyl `U(3)` coupling `∏_{i<j}(1 - cos(θ_i - θ_j))` is invariant
     under global `π`-shifts, forcing every 3-party correlator `E(x, y, z) = 0` and non-flat
     normaliser `Z(x, y, z) = 8(1 - cos(x - y) cos(y - z) cos(z - x))`.
-/

namespace DysonWeylSource

open Real Complex

/-! ### 1. Weyl / `SU(2) ≅ S³` Jacobian and `1 - cos(α - β)` coupling -/

/-- Exact Weyl–Vandermonde identity on the unit circle:
`‖e^{iα} - e^{iβ}‖² = 2 (1 - cos(α - β))`. -/
theorem weyl_vandermonde_sq (α β : ℝ) :
    ‖Complex.exp (Complex.I * α) - Complex.exp (Complex.I * β)‖ ^ 2
      = 2 * (1 - Real.cos (α - β)) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h1 : (Complex.exp (Complex.I * α)).re = Real.cos α := by
    rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re α
  have h2 : (Complex.exp (Complex.I * α)).im = Real.sin α := by
    rw [mul_comm]; exact Complex.exp_ofReal_mul_I_im α
  have h3 : (Complex.exp (Complex.I * β)).re = Real.cos β := by
    rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re β
  have h4 : (Complex.exp (Complex.I * β)).im = Real.sin β := by
    rw [mul_comm]; exact Complex.exp_ofReal_mul_I_im β
  simp only [Complex.sub_re, Complex.sub_im, h1, h2, h3, h4]
  rw [Real.cos_sub]
  have ha := Real.sin_sq_add_cos_sq α
  have hb := Real.sin_sq_add_cos_sq β
  nlinarith

/-- Half-angle identity `sin²(Δ / 2) = (1 - cos Δ) / 2`. -/
theorem sin_sq_half_eq (Δ : ℝ) :
    (Real.sin (Δ / 2)) ^ 2 = (1 - Real.cos Δ) / 2 := by
  have h := Real.cos_two_mul (Δ / 2)
  have h2 : 2 * (Δ / 2) = Δ := by ring
  rw [h2] at h
  have hsc := Real.sin_sq_add_cos_sq (Δ / 2)
  linarith

/-- Hyperspherical chart on `SU(2) ≅ S³ ⊂ ℝ⁴`, parameterized by eigen-angle half-difference `ψ`
and Bloch eigen-axis `(θ, φ)`. -/
noncomputable def s3Chart (ψ θ φ : ℝ) : Fin 4 → ℝ
  | 0 => Real.cos ψ
  | 1 => Real.sin ψ * Real.sin θ * Real.cos φ
  | 2 => Real.sin ψ * Real.sin θ * Real.sin φ
  | 3 => Real.sin ψ * Real.cos θ

/-- Every point of `s3Chart` lies on the unit 3-sphere `S³`. -/
theorem s3Chart_norm_sq (ψ θ φ : ℝ) :
    ∑ i : Fin 4, (s3Chart ψ θ φ i) ^ 2 = 1 := by
  rw [Fin.sum_univ_four]
  simp only [s3Chart]
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 := Real.sin_sq_add_cos_sq θ
  have h3 := Real.sin_sq_add_cos_sq ψ
  nlinarith [sq_nonneg (Real.sin ψ), sq_nonneg (Real.sin θ), sq_nonneg (Real.sin ψ * Real.sin θ)]

/-- Exact tangent vectors `∂_ψ q`, `∂_θ q`, `∂_φ q` of the hyperspherical chart on `S³`. -/
noncomputable def s3dPsi (ψ θ φ : ℝ) : Fin 4 → ℝ
  | 0 => -Real.sin ψ
  | 1 => Real.cos ψ * Real.sin θ * Real.cos φ
  | 2 => Real.cos ψ * Real.sin θ * Real.sin φ
  | 3 => Real.cos ψ * Real.cos θ

noncomputable def s3dTheta (ψ θ φ : ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => Real.sin ψ * Real.cos θ * Real.cos φ
  | 2 => Real.sin ψ * Real.cos θ * Real.sin φ
  | 3 => -(Real.sin ψ * Real.sin θ)

noncomputable def s3dPhi (ψ θ φ : ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => -(Real.sin ψ * Real.sin θ * Real.sin φ)
  | 2 => Real.sin ψ * Real.sin θ * Real.cos φ
  | 3 => 0

/-- Coordinate-wise `HasDerivAt` verification that `s3dPsi`, `s3dTheta`, `s3dPhi` are the exact
partial derivatives of `s3Chart`. -/
theorem s3Chart_hasDerivAt_psi (ψ θ φ : ℝ) (i : Fin 4) :
    HasDerivAt (fun t => s3Chart t θ φ i) (s3dPsi ψ θ φ i) ψ := by
  fin_cases i
  · simpa [s3Chart, s3dPsi] using Real.hasDerivAt_cos ψ
  · have h := ((Real.hasDerivAt_sin ψ).mul_const (Real.sin θ)).mul_const (Real.cos φ)
    simpa [s3Chart, s3dPsi] using h
  · have h := ((Real.hasDerivAt_sin ψ).mul_const (Real.sin θ)).mul_const (Real.sin φ)
    simpa [s3Chart, s3dPsi] using h
  · have h := (Real.hasDerivAt_sin ψ).mul_const (Real.cos θ)
    simpa [s3Chart, s3dPsi] using h

theorem s3Chart_hasDerivAt_theta (ψ θ φ : ℝ) (i : Fin 4) :
    HasDerivAt (fun t => s3Chart ψ t φ i) (s3dTheta ψ θ φ i) θ := by
  fin_cases i
  · simpa [s3Chart, s3dTheta] using hasDerivAt_const θ (Real.cos ψ)
  · have h := ((Real.hasDerivAt_sin θ).const_mul (Real.sin ψ)).mul_const (Real.cos φ)
    simpa [s3Chart, s3dTheta] using h
  · have h := ((Real.hasDerivAt_sin θ).const_mul (Real.sin ψ)).mul_const (Real.sin φ)
    simpa [s3Chart, s3dTheta] using h
  · have h := (Real.hasDerivAt_cos θ).const_mul (Real.sin ψ)
    simp only [s3Chart, s3dTheta]
    convert h using 1
    ring

theorem s3Chart_hasDerivAt_phi (ψ θ φ : ℝ) (i : Fin 4) :
    HasDerivAt (fun t => s3Chart ψ θ t i) (s3dPhi ψ θ φ i) φ := by
  fin_cases i
  · simpa [s3Chart, s3dPhi] using hasDerivAt_const φ (Real.cos ψ)
  · have h := (Real.hasDerivAt_cos φ).const_mul (Real.sin ψ * Real.sin θ)
    simp only [s3Chart, s3dPhi]
    convert h using 1
    ring
  · have h := (Real.hasDerivAt_sin φ).const_mul (Real.sin ψ * Real.sin θ)
    simpa [s3Chart, s3dPhi] using h
  · simpa [s3Chart, s3dPhi] using hasDerivAt_const φ (Real.sin ψ * Real.cos θ)

/-- The `3 × 3` induced Riemannian metric (Gram matrix `Jᵀ J`) on `S³ ≅ SU(2)`. -/
noncomputable def s3Tangent (ψ θ φ : ℝ) : Fin 3 → Fin 4 → ℝ
  | 0 => s3dPsi ψ θ φ
  | 1 => s3dTheta ψ θ φ
  | 2 => s3dPhi ψ θ φ

noncomputable def s3MetricGram (ψ θ φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b => ∑ i : Fin 4, s3Tangent ψ θ φ a i * s3Tangent ψ θ φ b i

/-- **Exact `SU(2) ≅ S³` volume Jacobian theorem:**
`det(Jᵀ J) = sin⁴ ψ · sin² θ`, so the Riemannian volume density is
`√det(Jᵀ J) = sin² ψ · sin θ = ((1 - cos(2ψ)) / 2) · sin θ`. -/
theorem s3_metric_gram_eq_diag (ψ θ φ : ℝ) :
    s3MetricGram ψ θ φ = Matrix.diagonal ![1, (Real.sin ψ) ^ 2, (Real.sin ψ) ^ 2 * (Real.sin θ) ^ 2] := by
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 := Real.sin_sq_add_cos_sq θ
  have h3 := Real.sin_sq_add_cos_sq ψ
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [s3MetricGram, s3Tangent, s3dPsi, s3dTheta, s3dPhi, Matrix.diagonal, Fin.sum_univ_four]
  · calc
      Real.sin ψ * Real.sin ψ
          + Real.cos ψ * Real.sin θ * Real.cos φ * (Real.cos ψ * Real.sin θ * Real.cos φ)
          + Real.cos ψ * Real.sin θ * Real.sin φ * (Real.cos ψ * Real.sin θ * Real.sin φ)
          + Real.cos ψ * Real.cos θ * (Real.cos ψ * Real.cos θ)
        = (Real.sin ψ) ^ 2
          + (Real.cos ψ) ^ 2 * ((Real.sin θ) ^ 2 * ((Real.sin φ) ^ 2 + (Real.cos φ) ^ 2) + (Real.cos θ) ^ 2) := by ring
      _ = (Real.sin ψ) ^ 2 + (Real.cos ψ) ^ 2 * ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) := by rw [h1]; ring
      _ = (Real.sin ψ) ^ 2 + (Real.cos ψ) ^ 2 := by rw [h2]; ring
      _ = 1 := h3
  · calc
      Real.cos ψ * Real.sin θ * Real.cos φ * (Real.sin ψ * Real.cos θ * Real.cos φ)
          + Real.cos ψ * Real.sin θ * Real.sin φ * (Real.sin ψ * Real.cos θ * Real.sin φ)
          + -(Real.cos ψ * Real.cos θ * (Real.sin ψ * Real.sin θ))
        = Real.cos ψ * Real.sin ψ * Real.sin θ * Real.cos θ * (((Real.sin φ) ^ 2 + (Real.cos φ) ^ 2) - 1) := by ring
      _ = 0 := by rw [h1]; ring
  · ring
  · calc
      Real.sin ψ * Real.cos θ * Real.cos φ * (Real.cos ψ * Real.sin θ * Real.cos φ)
          + Real.sin ψ * Real.cos θ * Real.sin φ * (Real.cos ψ * Real.sin θ * Real.sin φ)
          + -(Real.sin ψ * Real.sin θ * (Real.cos ψ * Real.cos θ))
        = Real.cos ψ * Real.sin ψ * Real.sin θ * Real.cos θ * (((Real.sin φ) ^ 2 + (Real.cos φ) ^ 2) - 1) := by ring
      _ = 0 := by rw [h1]; ring
  · calc
      Real.sin ψ * Real.cos θ * Real.cos φ * (Real.sin ψ * Real.cos θ * Real.cos φ)
          + Real.sin ψ * Real.cos θ * Real.sin φ * (Real.sin ψ * Real.cos θ * Real.sin φ)
          + Real.sin ψ * Real.sin θ * (Real.sin ψ * Real.sin θ)
        = (Real.sin ψ) ^ 2 * ((Real.cos θ) ^ 2 * ((Real.sin φ) ^ 2 + (Real.cos φ) ^ 2) + (Real.sin θ) ^ 2) := by ring
      _ = (Real.sin ψ) ^ 2 * ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) := by rw [h1]; ring
      _ = (Real.sin ψ) ^ 2 := by rw [h2]; ring
  · ring
  · ring
  · ring
  · calc
      Real.sin ψ * Real.sin θ * Real.sin φ * (Real.sin ψ * Real.sin θ * Real.sin φ)
          + Real.sin ψ * Real.sin θ * Real.cos φ * (Real.sin ψ * Real.sin θ * Real.cos φ)
        = (Real.sin ψ) ^ 2 * (Real.sin θ) ^ 2 * ((Real.sin φ) ^ 2 + (Real.cos φ) ^ 2) := by ring
      _ = (Real.sin ψ) ^ 2 * (Real.sin θ) ^ 2 := by rw [h1]; ring

theorem s3_metric_gram_det (ψ θ φ : ℝ) :
    (s3MetricGram ψ θ φ).det = (Real.sin ψ) ^ 4 * (Real.sin θ) ^ 2 := by
  rw [s3_metric_gram_eq_diag, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Relabelling one side's angle by `π` turns the Haar `U(2)` eigen-angle density
`1 - cos(α - β)` into `1 + cos(α - β)`. -/
theorem relabeled_unitary_coupling (α β : ℝ) :
    1 - Real.cos (α - (β + Real.pi)) = 1 + Real.cos (α - β) := by
  have h : α - (β + Real.pi) = (α - β) - Real.pi := by ring
  rw [h, Real.cos_sub_pi]
  ring

/-- The Haar `U(2)` coupling `K(α, β) = 1 - cos(α - β)` has **exactly flat setting frequencies**
`Z(x, y) = 4` for every pair of antipodal measurement axes `(x, y)`. -/
theorem unitary_coupling_flat_Z (x y : ℝ) :
    (1 - Real.cos (x - y)) + (1 - Real.cos (x - (y + Real.pi)))
      + (1 - Real.cos ((x + Real.pi) - y)) + (1 - Real.cos ((x + Real.pi) - (y + Real.pi))) = 4 := by
  have h1 : x - (y + Real.pi) = (x - y) - Real.pi := by ring
  have h2 : (x + Real.pi) - y = (x - y) + Real.pi := by ring
  have h3 : (x + Real.pi) - (y + Real.pi) = x - y := by ring
  rw [h1, h2, h3, Real.cos_sub_pi, Real.cos_add_pi]
  ring

/-- With Bob's outcomes relabelled (`b ↦ -b`), the Haar `U(2)` coupling yields the exact
quantum correlator `E(x, y) = cos(x - y)`. -/
theorem unitary_coupling_relabeled_correlator (x y : ℝ) :
    (-(1 - Real.cos (x - y)) + (1 - Real.cos (x - (y + Real.pi)))
      + (1 - Real.cos ((x + Real.pi) - y)) - (1 - Real.cos ((x + Real.pi) - (y + Real.pi)))) / 4
      = Real.cos (x - y) := by
  have h1 : x - (y + Real.pi) = (x - y) - Real.pi := by ring
  have h2 : (x + Real.pi) - y = (x - y) + Real.pi := by ring
  have h3 : (x + Real.pi) - (y + Real.pi) = x - y := by ring
  rw [h1, h2, h3, Real.cos_sub_pi, Real.cos_add_pi]
  ring

/-- At the canonical CHSH angles `(0, π/2; π/4, -π/4)`, the relabelled Haar `U(2)` correlator
attains exact Tsirelson's bound `2√2`. -/
theorem unitary_coupling_chsh_tsirelson :
    Real.cos (0 - Real.pi / 4) + Real.cos (0 - (-(Real.pi / 4)))
      + Real.cos (Real.pi / 2 - Real.pi / 4) - Real.cos (Real.pi / 2 - (-(Real.pi / 4)))
      = 2 * Real.sqrt 2 := by
  have h1 : (0 : ℝ) - Real.pi / 4 = -(Real.pi / 4) := by ring
  have h2 : (0 : ℝ) - -(Real.pi / 4) = Real.pi / 4 := by ring
  have h3 : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
  have h4 : Real.pi / 2 - -(Real.pi / 4) = Real.pi - Real.pi / 4 := by ring
  rw [h1, h2, h3, h4, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_four]
  ring

/-! ### 2. Doob–Dyson intertwining and `SU(2)` radial character spectrum -/

/-- **Exact Doob `h`-transform / Dyson radial-Laplacian intertwining identity:**
For `h(ψ) = sin ψ` and any twice-differentiable `f`,
`((h · f)'' + h · f) / h = f'' + 2 cot ψ · f'`.
This identifies the forward-only radial Laplacian on `SU(2) ≅ S³` (Dyson Brownian motion, no
exclusion, no future conditioning) with Doob's `h`-transform of the killed two-sided taboo walk. -/
theorem doob_dyson_intertwining {f f' : ℝ → ℝ} {f'' ψ : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : HasDerivAt f' f'' ψ)
    (hsin : Real.sin ψ ≠ 0) :
    (deriv (deriv (fun x => Real.sin x * f x)) ψ + Real.sin ψ * f ψ) / Real.sin ψ
      = f'' + 2 * (Real.cos ψ / Real.sin ψ) * f' ψ := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun t => Real.sin t * f t)
      (Real.cos x * f x + Real.sin x * f' x) x := by
    intro x
    exact (Real.hasDerivAt_sin x).mul (hf x)
  have hd1 : deriv (fun x => Real.sin x * f x) = fun x => Real.cos x * f x + Real.sin x * f' x :=
    funext fun x => (h1 x).deriv
  have h2 : HasDerivAt (fun x => Real.cos x * f x + Real.sin x * f' x)
      ((-Real.sin ψ) * f ψ + Real.cos ψ * f' ψ + (Real.cos ψ * f' ψ + Real.sin ψ * f'')) ψ := by
    exact ((Real.hasDerivAt_cos ψ).mul (hf ψ)).add ((Real.hasDerivAt_sin ψ).mul hf')
  rw [hd1, h2.deriv]
  field_simp [hsin]
  ring

/-- **Exact `SU(2)` character eigenvalue identity:**
With `h(ψ) · χ_n(ψ) = sin((n + 1) ψ)`, the shifted second derivative satisfies
`(sin((n + 1) ψ))'' + sin((n + 1) ψ) = -n(n + 2) sin((n + 1) ψ)`, so the radial Laplacian on
`SU(2)` has eigenvalues `-n(n + 2)` (`n = 0, 1, 2, …`; spectral gap `3`, or `8` on even `SO(3)`
modes), giving exponential forward-only convergence to Haar measure. -/
theorem su2_character_eigenvalue (n : ℕ) (ψ : ℝ) :
    deriv (deriv (fun x => Real.sin (((n : ℝ) + 1) * x))) ψ
      + Real.sin (((n : ℝ) + 1) * ψ)
      = -((n : ℝ) * ((n : ℝ) + 2)) * Real.sin (((n : ℝ) + 1) * ψ) := by
  set c : ℝ := (n : ℝ) + 1
  have h1 : ∀ x : ℝ, HasDerivAt (fun t => Real.sin (c * t)) (Real.cos (c * x) * c) x := by
    intro x
    have hlin : HasDerivAt (fun t => c * t) c x := by
      simpa using (hasDerivAt_id' x).const_mul c
    exact (Real.hasDerivAt_sin (c * x)).comp x hlin
  have hd1 : deriv (fun x => Real.sin (c * x)) = fun x => Real.cos (c * x) * c :=
    funext fun x => (h1 x).deriv
  have h2 : HasDerivAt (fun x => Real.cos (c * x) * c) ((-(Real.sin (c * ψ)) * c) * c) ψ := by
    have hlin : HasDerivAt (fun t => c * t) c ψ := by
      simpa using (hasDerivAt_id' ψ).const_mul c
    exact ((Real.hasDerivAt_cos (c * ψ)).comp ψ hlin).mul_const c
  rw [hd1, h2.deriv]
  simp only [c]
  ring

/-! ### 3. Setting-dependence structure: zero distant-angle leakage -/

/-- Summing `1 - cos(α - β)` over Alice's antipodal pair `{x, x + π}` is identically `2`,
independent of Bob's eigen-angle `β`. Hence `P(X = x | β)` is strictly uniform and
`I(X; β) = I(Y; α) = 0`. -/
theorem setting_independent_of_distant_angle (x β : ℝ) :
    ((1 - Real.cos (x - β)) + (1 - Real.cos ((x + Real.pi) - β))) / 2 = 1 := by
  have h : (x + Real.pi) - β = (x - β) + Real.pi := by ring
  rw [h, Real.cos_add_pi]
  ring

/-! ### 4. Extensions: partly entangled states, 3D spin (`S²`), and three-party `U(3)` -/

/-- Local Möbius weight `w_γ(θ) = 2(cos γ cos²(θ/2) + sin γ sin²(θ/2))` for `|ψ_γ⟩`. -/
noncomputable def mobiusWeight (γ θ : ℝ) : ℝ :=
  2 * (Real.cos γ * (Real.cos (θ / 2)) ^ 2 + Real.sin γ * (Real.sin (θ / 2)) ^ 2)

/-- Unit Bloch vector `u_γ(θ) ∈ S¹ ⊂ ℝ²` obtained by applying `diag(√(2 cos γ), √(2 sin γ))` to
`(|0⟩ cos(θ/2) + |1⟩ sin(θ/2))` and normalizing. -/
noncomputable def mobiusBlochX (γ θ : ℝ) : ℝ :=
  2 * (Real.cos γ * (Real.cos (θ / 2)) ^ 2 - Real.sin γ * (Real.sin (θ / 2)) ^ 2) / mobiusWeight γ θ

noncomputable def mobiusBlochY (γ θ : ℝ) : ℝ :=
  4 * Real.sqrt (Real.cos γ * Real.sin γ) * Real.cos (θ / 2) * Real.sin (θ / 2) / mobiusWeight γ θ

theorem mobiusWeight_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < Real.pi / 2) (θ : ℝ) :
    0 < mobiusWeight γ θ := by
  have hc : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hγ1⟩
  have hs : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 (by linarith)
  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
  unfold mobiusWeight
  by_cases h0 : Real.cos (θ / 2) = 0
  · have hsin1 : (Real.sin (θ / 2)) ^ 2 = 1 := by rw [h0] at hsc; linarith
    rw [h0, hsin1]
    linarith
  · have hcp : 0 < (Real.cos (θ / 2)) ^ 2 := sq_pos_of_ne_zero h0
    have hsp : 0 ≤ (Real.sin (θ / 2)) ^ 2 := sq_nonneg _
    have h1 : 0 < Real.cos γ * (Real.cos (θ / 2)) ^ 2 := mul_pos hc hcp
    have h2 : 0 ≤ Real.sin γ * (Real.sin (θ / 2)) ^ 2 := mul_nonneg (le_of_lt hs) hsp
    linarith

/-- `u_γ(θ)` lies on the unit circle `S¹` for every `γ ∈ (0, π/2)` and every `θ`. -/
theorem mobiusBloch_unit {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < Real.pi / 2) (θ : ℝ) :
    (mobiusBlochX γ θ) ^ 2 + (mobiusBlochY γ θ) ^ 2 = 1 := by
  have hc : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hγ1⟩
  have hs : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 (by linarith)
  have hw : mobiusWeight γ θ ≠ 0 := ne_of_gt (mobiusWeight_pos hγ0 hγ1 θ)
  have hsq : Real.sqrt (Real.cos γ * Real.sin γ) ^ 2 = Real.cos γ * Real.sin γ :=
    Real.sq_sqrt (by positivity)
  unfold mobiusBlochX mobiusBlochY
  field_simp [hw]
  unfold mobiusWeight
  rw [hsq]
  ring

/-- **Unmodified Haar `U(2)` reproduces every partly entangled state `|ψ_γ⟩`:**
With the exact same Haar `U(2)` coupling `(1 + u_A · u_B) / 2 = (1 + cos Δ) / 2` and local
Möbius-weighted readouts `(w_γ(θ), u_γ(θ))`, the joint weight equals `4 |⟨θ_A, θ_B | ψ_γ⟩|²`
identically. -/
theorem partly_entangled_from_haar_u2 {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < Real.pi / 2)
    (θ_A θ_B : ℝ) :
    mobiusWeight γ θ_A * mobiusWeight γ θ_B *
      ((1 + (mobiusBlochX γ θ_A * mobiusBlochX γ θ_B
             + mobiusBlochY γ θ_A * mobiusBlochY γ θ_B)) / 2)
      = 4 * (Real.cos γ * Real.cos (θ_A / 2) * Real.cos (θ_B / 2)
             + Real.sin γ * Real.sin (θ_A / 2) * Real.sin (θ_B / 2)) ^ 2 := by
  have hc : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hγ1⟩
  have hs : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 (by linarith)
  have hwA : mobiusWeight γ θ_A ≠ 0 := ne_of_gt (mobiusWeight_pos hγ0 hγ1 θ_A)
  have hwB : mobiusWeight γ θ_B ≠ 0 := ne_of_gt (mobiusWeight_pos hγ0 hγ1 θ_B)
  have hsq : Real.sqrt (Real.cos γ * Real.sin γ) ^ 2 = Real.cos γ * Real.sin γ :=
    Real.sq_sqrt (by positivity)
  unfold mobiusBlochX mobiusBlochY
  field_simp [hwA, hwB]
  unfold mobiusWeight
  rw [hsq]
  ring

/-- Summing `4 |⟨θ_A + aπ, θ_B + bπ | ψ_γ⟩|²` over `a, b ∈ {0, 1}` is identically `4`,
so the Möbius-weighted readout on unmodified Haar `U(2)` has **exact flat setting frequencies**. -/
theorem partly_entangled_mobius_flat_Z (γ θ_A θ_B : ℝ) :
    4 * (Real.cos γ * Real.cos (θ_A / 2) * Real.cos (θ_B / 2)
         + Real.sin γ * Real.sin (θ_A / 2) * Real.sin (θ_B / 2)) ^ 2
    + 4 * (Real.cos γ * Real.cos (θ_A / 2) * Real.cos ((θ_B + Real.pi) / 2)
           + Real.sin γ * Real.sin (θ_A / 2) * Real.sin ((θ_B + Real.pi) / 2)) ^ 2
    + 4 * (Real.cos γ * Real.cos ((θ_A + Real.pi) / 2) * Real.cos (θ_B / 2)
           + Real.sin γ * Real.sin ((θ_A + Real.pi) / 2) * Real.sin (θ_B / 2)) ^ 2
    + 4 * (Real.cos γ * Real.cos ((θ_A + Real.pi) / 2) * Real.cos ((θ_B + Real.pi) / 2)
           + Real.sin γ * Real.sin ((θ_A + Real.pi) / 2) * Real.sin ((θ_B + Real.pi) / 2)) ^ 2
      = 4 := by
  have hA1 : (θ_A + Real.pi) / 2 = θ_A / 2 + Real.pi / 2 := by ring
  have hB1 : (θ_B + Real.pi) / 2 = θ_B / 2 + Real.pi / 2 := by ring
  rw [hA1, hB1, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have hA := Real.sin_sq_add_cos_sq (θ_A / 2)
  have hB := Real.sin_sq_add_cos_sq (θ_B / 2)
  have hG := Real.sin_sq_add_cos_sq γ
  calc
    4 * (Real.cos γ * Real.cos (θ_A / 2) * Real.cos (θ_B / 2)
         + Real.sin γ * Real.sin (θ_A / 2) * Real.sin (θ_B / 2)) ^ 2
    + 4 * (Real.cos γ * Real.cos (θ_A / 2) * -Real.sin (θ_B / 2)
           + Real.sin γ * Real.sin (θ_A / 2) * Real.cos (θ_B / 2)) ^ 2
    + 4 * (Real.cos γ * -Real.sin (θ_A / 2) * Real.cos (θ_B / 2)
           + Real.sin γ * Real.cos (θ_A / 2) * Real.sin (θ_B / 2)) ^ 2
    + 4 * (Real.cos γ * -Real.sin (θ_A / 2) * -Real.sin (θ_B / 2)
           + Real.sin γ * Real.cos (θ_A / 2) * Real.cos (θ_B / 2)) ^ 2
      = 4 * ((Real.sin γ) ^ 2 + (Real.cos γ) ^ 2)
          * ((Real.sin (θ_A / 2)) ^ 2 + (Real.cos (θ_A / 2)) ^ 2)
          * ((Real.sin (θ_B / 2)) ^ 2 + (Real.cos (θ_B / 2)) ^ 2) := by ring
    _ = 4 := by rw [hG, hA, hB]; ring

/-- Inverse stereographic projection `ℂ → S² ⊂ ℝ³`. -/
noncomputable def stereoInv (z : ℂ) : Fin 3 → ℝ
  | 0 => 2 * z.re / (1 + ‖z‖ ^ 2)
  | 1 => 2 * z.im / (1 + ‖z‖ ^ 2)
  | 2 => (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)

/-- Every image of `stereoInv` lies on the unit 2-sphere `S²`. -/
theorem stereoInv_unit (z : ℂ) :
    ∑ i : Fin 3, (stereoInv z i) ^ 2 = 1 := by
  rw [Fin.sum_univ_three]
  simp only [stereoInv]
  have hd : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have hns : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  field_simp [hd]
  rw [hns]
  ring

/-- **Exact stereographic chordal-distance identity (Krishnapur spherical ensemble → 3D singlet):**
`(1 - a · b) / 2 = ‖z - w‖² / ((1 + ‖z‖²)(1 + ‖w‖²))`.
Hence the `n = 2` complex spherical ensemble `M = A⁻¹ B` (Krishnapur 2009), whose eigenvalue
density on `ℂ²` is proportional to `‖z - w‖² / ((1 + ‖z‖²)³ (1 + ‖w‖²)³)`, pushes forward
under stereographic projection to the exact 3D singlet density `(1 - a · b) / (4π)²` on `S² × S²`. -/
theorem stereoInv_chordal_identity (z w : ℂ) :
    (1 - ∑ i : Fin 3, stereoInv z i * stereoInv w i) / 2
      = ‖z - w‖ ^ 2 / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  rw [Fin.sum_univ_three]
  simp only [stereoInv]
  have hdz : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have hdw : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
  have hnz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnsub : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  field_simp [hdz, hdw]
  rw [hnz, hnw, hnsub]
  ring

/-- The 3D spherical singlet coupling `1 - a · b` has exact flat setting frequencies `Z(a, b) = 4`
and relabelled correlator `E(a, b) = a · b` for all 3D directions `a, b ∈ ℝ³`. -/
theorem sphere_singlet_flat_Z_and_correlator (a b : Fin 3 → ℝ) :
    ((1 - ∑ i : Fin 3, a i * b i) + (1 - ∑ i : Fin 3, a i * (-b i))
      + (1 - ∑ i : Fin 3, (-a i) * b i) + (1 - ∑ i : Fin 3, (-a i) * (-b i)) = 4) ∧
    ((-(1 - ∑ i : Fin 3, a i * b i) + (1 - ∑ i : Fin 3, a i * (-b i))
      + (1 - ∑ i : Fin 3, (-a i) * b i) - (1 - ∑ i : Fin 3, (-a i) * (-b i))) / 4
      = ∑ i : Fin 3, a i * b i) := by
  simp only [mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib]
  constructor <;> ring

/-- The Weyl `U(3)` three-party eigen-angle coupling `∏_{i<j} (1 - cos(θ_i - θ_j))`. -/
noncomputable def u3Coupling (α β γ : ℝ) : ℝ :=
  (1 - Real.cos (α - β)) * (1 - Real.cos (β - γ)) * (1 - Real.cos (γ - α))

/-- `u3Coupling` is invariant under the simultaneous antipodal shift `(α, β, γ) ↦ (α+π, β+π, γ+π)`. -/
theorem u3_global_pi_shift (α β γ : ℝ) :
    u3Coupling (α + Real.pi) (β + Real.pi) (γ + Real.pi) = u3Coupling α β γ := by
  unfold u3Coupling
  have h1 : (α + Real.pi) - (β + Real.pi) = α - β := by ring
  have h2 : (β + Real.pi) - (γ + Real.pi) = β - γ := by ring
  have h3 : (γ + Real.pi) - (α + Real.pi) = γ - α := by ring
  rw [h1, h2, h3]

/-- **Three-party `U(3)` parity-vanishing theorem:**
For every triple of measurement angles `(x, y, z)`, the antipodal three-party correlator on the
Haar `U(3)` coupling vanishes identically (`E(x, y, z) = 0`, hence `M₃ = S₃ = 0`), while the
setting-triple normaliser equals `8(1 - cos(x - y) cos(y - z) cos(z - x))` (non-flat). -/
theorem u3_correlator_zero_and_normalizer (x y z : ℝ) :
    (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
      ((-1 : ℝ) ^ (a.val + b.val + c.val)) *
        u3Coupling (x + (a.val : ℝ) * Real.pi)
                   (y + (b.val : ℝ) * Real.pi)
                   (z + (c.val : ℝ) * Real.pi) = 0) ∧
    (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
      u3Coupling (x + (a.val : ℝ) * Real.pi)
                 (y + (b.val : ℝ) * Real.pi)
                 (z + (c.val : ℝ) * Real.pi)
      = 8 * (1 - Real.cos (x - y) * Real.cos (y - z) * Real.cos (z - x))) := by
  have expand : ∀ u v : ℝ,
      ((u + Real.pi) - v = (u - v) + Real.pi) ∧
      (u - (v + Real.pi) = (u - v) - Real.pi) ∧
      ((u + Real.pi) - (v + Real.pi) = u - v) := fun u v => ⟨by ring, by ring, by ring⟩
  constructor
  · simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      zero_mul, one_mul, add_zero, zero_add, pow_zero, pow_one, pow_two, pow_succ,
      u3Coupling]
    have hxy := expand x y
    have hyz := expand y z
    have hzx := expand z x
    rw [hxy.1, hxy.2.1, hxy.2.2, hyz.1, hyz.2.1, hyz.2.2, hzx.1, hzx.2.1, hzx.2.2,
        Real.cos_add_pi, Real.cos_sub_pi, Real.cos_add_pi, Real.cos_sub_pi,
        Real.cos_add_pi, Real.cos_sub_pi]
    ring
  · simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      zero_mul, one_mul, add_zero, u3Coupling]
    have hxy := expand x y
    have hyz := expand y z
    have hzx := expand z x
    rw [hxy.1, hxy.2.1, hxy.2.2, hyz.1, hyz.2.1, hyz.2.2, hzx.1, hzx.2.1, hzx.2.2,
        Real.cos_add_pi, Real.cos_sub_pi, Real.cos_add_pi, Real.cos_sub_pi,
        Real.cos_add_pi, Real.cos_sub_pi]
    ring

end DysonWeylSource
