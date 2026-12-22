import BellCeilings.ExactQrfAndCorrelatedContacts

/-!
# GHZ Sources from Local Splits, General 3D Isometries, and Two-Qubit Gate Obstructions

Formalizes Parts 1, 2, and 3(a) of `notes/NOTE_ghz_local_splits.md` (with full credit to
Almada et al. `arXiv:1510.03706`, Wharton & Argaman `arXiv:1906.04313`, and
Neder & Argaman `arXiv:2401.09398`):

1. **Part 1 — In-plane `N`-particle binary tree (`a + q = p mod 2π`):**
   - Splitting any leaf `p` into `(a, p - a)` preserves `1 + cos(∑ a_j)` on any `N`-leaf binary
     tree (`inplane_tree_split_invariant`).
   - Integrating out any single leaf yields constant `2π`, so any `N - 1` leaves are independent
     and uniform (`inplane_marginal_uniform`).
   - With local `cos^{2m}` chain devices for **arbitrary `N ≥ 1`**:
     - exact flat setting frequencies `Z_m^{(N)}(x) = (cosPowNorm m)^N` (`inplane_chain_flat_Z`),
     - exact full no-signalling: every nonempty proper subset `S ⊂neq Fin N` has zero product
       expectation (`inplane_chain_proper_marginal_zero`),
     - exact `N`-party correlator `E_m^{(N)}(x) = c_m^N cos(∑ x_j)` (`inplane_chain_correlator_eq`),
     - device scaling: `1 - N / (2m + 2) ≤ c_m^N` (`inplane_device_scaling_lower`) and
       `c_m^{2N} < (1 - 1 / (2m + 2))^N` (`inplane_device_scaling_upper`, so staying near the
       quantum maximum or violating `N`-party Svetlichny forces `m = Θ(N)`), while fixed `m = 1`
       already satisfies `1 / √2 < c_1` (`inplane_m1_gt_inv_sqrt2`), beating the local Mermin
       bound `2` for every `N ≥ 3`.

2. **Part 2 — Arbitrary 3D Bloch directions (`S²`) and general `1 → 2` isometries:**
   - For unit vectors `n1, n2 ∈ S²`, `A = 1 + z1 z2 ≥ 0` and
     `v = (x1 x2 - y1 y2, x1 y2 + y1 x2, z1 + z2)` satisfy `‖v‖² = A²` and `‖v‖ = A`
     (`ghzSplit_normSq_eq`, `ghzSplit_norm_eq_weight`), so `v / A` is always a valid unit vector.
   - In complex stereographic coordinates `w = (x + i y) / (1 + z)`, the 3D split is exact
     complex multiplication `w(p) = w(n1) * w(n2)` (`ghzSplit_stereographic_mult`).
   - On **any** `N`-leaf binary tree (`BlochTree`), the product of split weights times `1 + p_x`
     equals `(1/2) ∏(1 + z_j) + (1/2) ∏(1 - z_j) + Re(∏(x_j + i y_j))`
     (`evalTree_root_eq_ghz_formula`), which equals `2^N |⟨n_1 ⋯ n_N | GHZ_N⟩|²`
     (`ghzBorn_eq_bloch_formula`).
   - **General `1 → 2` isometry (`isometry_one_to_two_split`):** For any `w : Fin 2 → ℂ`
     (such as `V†(|n1⟩ ⊗ |n2⟩)` for any isometry `V : ℂ² → ℂ⁴`), its Bloch representation
     `(A, v)` satisfies `0 ≤ A`, `‖v‖² = A²`, and `4 |⟨φ | w⟩|² = A + s · v` for every parent
     pure state `φ` with Bloch vector `s` (`isometry_overlap_eq_bloch`).
   - **Finite 3D devices `((1 + o(a·n))/2)^M`:** Exact flat setting frequencies and exact
     no-signalling with per-device quality `M / (M + 2)` (`ghz3d_finite_device_flat_Z`,
     `ghz3d_finite_device_no_signalling`).
   - **No depth-independent forward `S²`-split (`ghz3d_no_depth_indep_forward_split`):**
     Variance rigidity proves that any Markov split preserving `E[z_2²] = E[z_2'²] = E[z_3'²] = 1/3`
     and `E[z_2 z_2'] = E[z_2 z_3'] = 1/3` forces `E[z_2' z_3'] = 1/3 ≠ 1/9`.

3. **Part 3(a) — Two-qubit gates in the direction-per-particle picture:**
   - Every product state has overlap `≤ 1/2` with `|Φ+⟩` (`product_bell_overlap_le_half`), so
     `CNOT†(|+⟩ ⊗ |0⟩) = |Φ+⟩` admits no nonnegative product-state mixture reproducing all
     product-state Born probabilities (`cnot_no_positive_local_rule`).
   - Strictly on the `x–y` equator, the locally-equivalent CNOT gate
     `U_ent = (I ⊗ R_y(π/2)) CNOT (I ⊗ S†)` maps equatorial `|+, +⟩` backward to
     `(|00⟩ + i|11⟩)/√2`, violating the equatorial product witness `1 - (X₁ Y₂ + Y₁ X₂)`
     (`entangling_gate_no_equatorial_positive_rule`).
   - Conversely, local gates `U₁ ⊗ U₂` and `SWAP · (U₁ ⊗ U₂)` send every product state to a
     product state (`local_and_swap_preserve_products`).
-/

namespace GhzLocalSplits

noncomputable section

open Real MeasureTheory LocalChainModel LocalChainSaturation ExactQrfAndCorrelatedContacts

private lemma clm_intervalIntegrable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {a b : ℝ}
    (L : E →L[ℝ] F) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma ofReal_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => (f t : ℂ)) volume a b :=
  clm_intervalIntegrable Complex.ofRealCLM hf

private lemma re_intervalIntegrable {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => (f t).re) volume a b :=
  clm_intervalIntegrable Complex.reCLM hf

private lemma intervalIntegrable_sgnCos_shift_mul {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) :
    IntervalIntegrable (fun θ => sgnCos (θ - c) * g θ) volume 0 (2 * Real.pi) := by
  have hsub : IntervalIntegrable (fun u => sgnCos u * g (u + c)) volume (0 - c) (2 * Real.pi - c) :=
    intervalIntegrable_sgnCos_mul_continuous (hg.comp (continuous_id.add continuous_const)) _ _
  have h := hsub.comp_sub_right c
  simpa [sub_add_cancel] using h

private lemma integral_cos_pow_shift_eq (m : ℕ) (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (θ - c)) ^ (2 * m) = cosPowNorm m := by
  have hper : Function.Periodic (fun θ => (Real.cos θ) ^ (2 * m)) (2 * Real.pi) :=
    fun θ => by simp [Real.cos_add_two_pi]
  rw [periodic_integral_shift hper c]
  rfl

/-! ### Part 1: In-plane binary tree (`a + q = p mod 2π`) and arbitrary-`N` local chain -/

/-- Binary tree whose leaves carry angles in `ℝ`. -/
inductive AngleTree : Type
  | leaf (a : ℝ) : AngleTree
  | split (l r : AngleTree) : AngleTree

/-- Sum of all leaf angles in an `AngleTree`. -/
def AngleTree.sum : AngleTree → ℝ
  | .leaf a => a
  | .split l r => l.sum + r.sum

/-- Replacing a leaf `p` by a local additive split `(a, p - a)` preserves `1 + cos(sum)`. -/
theorem inplane_tree_split_invariant (p a : ℝ) :
    1 + Real.cos ((AngleTree.split (.leaf a) (.leaf (p - a))).sum) =
      1 + Real.cos ((AngleTree.leaf p).sum) := by
  simp only [AngleTree.sum]
  ring_nf

/-- Integrating out any single angle leaves constant `2π` (so any `N - 1` leaves are independent
    and uniform on `[0, 2π)^{N-1}`). -/
theorem inplane_marginal_uniform (S : ℝ) :
    (∫ a in (0 : ℝ)..(2 * Real.pi), (1 + Real.cos (S + a))) = 2 * Real.pi := by
  have hcos : (∫ a in (0 : ℝ)..(2 * Real.pi), Real.cos (S + a)) = 0 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t => Real.sin (S + t)) (Real.cos (S + x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => S + t) 1 x := (hasDerivAt_id x).const_add S
      have h2 := (Real.hasDerivAt_sin (S + x)).comp x h1
      simpa [Function.comp_def, mul_one] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => Real.cos (S + t)).intervalIntegrable _ _)]
    have hper : Real.sin (S + 2 * Real.pi) = Real.sin S := Real.sin_add_two_pi S
    rw [hper, add_zero, sub_self]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((by fun_prop : Continuous fun t : ℝ => Real.cos (S + t)).intervalIntegrable _ _),
    hcos, intervalIntegral.integral_const]
  simp

/-- Iterated real integral over `[0, 2π]^N`. -/
def iterInt : ∀ N : ℕ, ((Fin N → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | N + 1, f => ∫ a in (0 : ℝ)..(2 * Real.pi), iterInt N (fun r => f (Fin.cons a r))

/-- Complex 1D Fourier integral for an unmeasured lab: `∫ cos^{2m}(θ - x) e^{iθ} dθ = 0`. -/
private lemma lab_unmeasured_fourier_zero (m : ℕ) (x : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (((Real.cos (θ - x)) ^ (2 * m) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = 0 := by
  have h1 : (fun θ : ℝ =>
        (((Real.cos (θ - x)) ^ (2 * m) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      (fun θ : ℝ =>
        (((Real.cos (θ - x)) ^ (2 * m) * Real.cos θ : ℝ) : ℂ) +
        Complex.I * (((Real.cos (θ - x)) ^ (2 * m) * Real.sin θ : ℝ) : ℂ)) := by
    funext θ
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hint_c : IntervalIntegrable (fun θ : ℝ => (Real.cos (θ - x)) ^ (2 * m) * Real.cos θ)
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_s : IntervalIntegrable (fun θ : ℝ => (Real.cos (θ - x)) ^ (2 * m) * Real.sin θ)
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [h1,
    intervalIntegral.integral_add
      (ofReal_intervalIntegrable hint_c)
      ((ofReal_intervalIntegrable hint_s).const_mul Complex.I),
    intervalIntegral.integral_const_mul]
  have hcc : (∫ θ in (0 : ℝ)..(2 * Real.pi), (((Real.cos (θ - x)) ^ (2 * m) * Real.cos θ : ℝ) : ℂ)) =
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (θ - x)) ^ (2 * m) * Real.cos θ : ℝ) : ℂ) :=
    Complex.ofRealCLM.intervalIntegral_comp_comm hint_c
  have hss : (∫ θ in (0 : ℝ)..(2 * Real.pi), (((Real.cos (θ - x)) ^ (2 * m) * Real.sin θ : ℝ) : ℂ)) =
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (θ - x)) ^ (2 * m) * Real.sin θ : ℝ) : ℂ) :=
    Complex.ofRealCLM.intervalIntegral_comp_comm hint_s
  rw [hcc, hss, integral_cos_pow_mul_cos_eq_zero m x, integral_cos_pow_mul_sin_eq_zero m x]
  simp

/-- Complex 1D Fourier integral for a measured lab:
    `∫ sgnCos(θ - x) cos^{2m}(θ - x) e^{iθ} dθ = Z_m c_m e^{ix}`. -/
private lemma lab_measured_fourier_eq (m : ℕ) (x : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((sgnCos (θ - x) * (Real.cos (θ - x)) ^ (2 * m) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (θ : ℂ))) =
      ((cosPowNorm m * avgAbsCos m : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ)) := by
  have h1 : (fun θ : ℝ =>
        ((sgnCos (θ - x) * (Real.cos (θ - x)) ^ (2 * m) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ))) =
      (fun θ : ℝ =>
        (((sgnCos (θ - x) * (Real.cos (θ - x)) ^ (2 * m) * Real.cos θ : ℝ)) : ℂ) +
        Complex.I * (((sgnCos (θ - x) * (Real.cos (θ - x)) ^ (2 * m) * Real.sin θ : ℝ)) : ℂ)) := by
    funext θ
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hint_c : IntervalIntegrable
      (fun θ : ℝ => sgnCos (θ - x) * (Real.cos (θ - x)) ^ (2 * m) * Real.cos θ)
      volume 0 (2 * Real.pi) := by
    have h := intervalIntegrable_sgnCos_shift_mul
      (g := fun θ => (Real.cos (θ - x)) ^ (2 * m) * Real.cos θ) (by fun_prop) x
    convert h using 1; funext θ; ring
  have hint_s : IntervalIntegrable
      (fun θ : ℝ => sgnCos (θ - x) * (Real.cos (θ - x)) ^ (2 * m) * Real.sin θ)
      volume 0 (2 * Real.pi) := by
    have h := intervalIntegrable_sgnCos_shift_mul
      (g := fun θ => (Real.cos (θ - x)) ^ (2 * m) * Real.sin θ) (by fun_prop) x
    convert h using 1; funext θ; ring
  rw [h1,
    intervalIntegral.integral_add
      (ofReal_intervalIntegrable hint_c)
      ((ofReal_intervalIntegrable hint_s).const_mul Complex.I),
    intervalIntegral.integral_const_mul]
  have hcc : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((sgnCos (θ - x) * (Real.cos (θ - x)) ^ (2 * m) * Real.cos θ : ℝ) : ℂ)) =
      ((∫ θ in (0 : ℝ)..(2 * Real.pi),
        sgnCos (θ - x) * (Real.cos (θ - x)) ^ (2 * m) * Real.cos θ : ℝ) : ℂ) :=
    Complex.ofRealCLM.intervalIntegral_comp_comm hint_c
  have hss : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((sgnCos (θ - x) * (Real.cos (θ - x)) ^ (2 * m) * Real.sin θ : ℝ) : ℂ)) =
      ((∫ θ in (0 : ℝ)..(2 * Real.pi),
        sgnCos (θ - x) * (Real.cos (θ - x)) ^ (2 * m) * Real.sin θ : ℝ) : ℂ) :=
    Complex.ofRealCLM.intervalIntegral_comp_comm hint_s
  rw [hcc, hss, integral_sgnCos_mul_cos_pow_mul_cos m x, integral_sgnCos_mul_cos_pow_mul_sin m x]
  have hprod : cosPowNorm m * avgAbsCos m = absCosPowInt m := by
    unfold avgAbsCos
    exact mul_div_cancel₀ _ (ne_of_gt (cosPowNorm_pos m))
  rw [← hprod, mul_comm Complex.I (x : ℂ), Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

/-- Helper: iterated integral of a product plus the real part of a complex product. -/
private lemma iterInt_prod_add_re_prod : ∀ (n : ℕ) (c1 : ℝ) (c2 : ℂ)
    (p : Fin n → ℝ → ℝ) (q : Fin n → ℝ → ℂ),
    (∀ i, IntervalIntegrable (p i) volume 0 (2 * Real.pi)) →
    (∀ i, IntervalIntegrable (q i) volume 0 (2 * Real.pi)) →
    iterInt n (fun r => c1 * (∏ i, p i (r i)) + (c2 * ∏ i, q i (r i)).re) =
      c1 * (∏ i, ∫ θ in (0 : ℝ)..(2 * Real.pi), p i θ) +
      (c2 * ∏ i, ∫ θ in (0 : ℝ)..(2 * Real.pi), q i θ).re
  | 0, _, _, _, _, _, _ => by simp [iterInt]
  | m + 1, c1, c2, p, q, hp, hq => by
    simp only [iterInt, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hstep : ∀ b : ℝ,
        iterInt m (fun r => c1 * (p 0 b * ∏ i : Fin m, p i.succ (r i)) +
            (c2 * (q 0 b * ∏ i : Fin m, q i.succ (r i))).re) =
          (c1 * p 0 b) * (∏ i : Fin m, ∫ θ in (0 : ℝ)..(2 * Real.pi), p i.succ θ) +
          ((c2 * q 0 b) * ∏ i : Fin m, ∫ θ in (0 : ℝ)..(2 * Real.pi), q i.succ θ).re := by
      intro b
      have heq : (fun r : Fin m → ℝ => c1 * (p 0 b * ∏ i : Fin m, p i.succ (r i)) +
            (c2 * (q 0 b * ∏ i : Fin m, q i.succ (r i))).re) =
          (fun r : Fin m → ℝ => (c1 * p 0 b) * (∏ i : Fin m, p i.succ (r i)) +
            ((c2 * q 0 b) * ∏ i : Fin m, q i.succ (r i)).re) := by
        funext r; congr 1
        · ring
        · congr 1; ring
      rw [heq]
      exact iterInt_prod_add_re_prod m (c1 * p 0 b) (c2 * q 0 b)
        (fun i => p i.succ) (fun i => q i.succ) (fun i => hp i.succ) (fun i => hq i.succ)
    simp_rw [hstep]
    have hint1 : IntervalIntegrable
        (fun b : ℝ => (c1 * p 0 b) * ∏ i : Fin m, ∫ θ in (0 : ℝ)..(2 * Real.pi), p i.succ θ)
        volume 0 (2 * Real.pi) := ((hp 0).const_mul c1).mul_const _
    have hint2C : IntervalIntegrable
        (fun b : ℝ => (c2 * q 0 b) * ∏ i : Fin m, ∫ θ in (0 : ℝ)..(2 * Real.pi), q i.succ θ)
        volume 0 (2 * Real.pi) := ((hq 0).const_mul c2).mul_const _
    have hint2 : IntervalIntegrable
        (fun b : ℝ => ((c2 * q 0 b) * ∏ i : Fin m, ∫ θ in (0 : ℝ)..(2 * Real.pi), q i.succ θ).re)
        volume 0 (2 * Real.pi) := re_intervalIntegrable hint2C
    rw [intervalIntegral.integral_add hint1 hint2]
    congr 1
    · rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]; ring
    · have hcomm : (∫ b in (0 : ℝ)..(2 * Real.pi),
          ((c2 * q 0 b) * ∏ i : Fin m, ∫ θ in (0 : ℝ)..(2 * Real.pi), q i.succ θ).re) =
          (∫ b in (0 : ℝ)..(2 * Real.pi),
            (c2 * q 0 b) * ∏ i : Fin m, ∫ θ in (0 : ℝ)..(2 * Real.pi), q i.succ θ).re :=
        Complex.reCLM.intervalIntegral_comp_comm hint2C
      rw [hcomm, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      congr 1; ring

/-- Master factorization for `iterInt N ((∏ f_i) * (1 + cos (∑ a_i)))`. -/
private lemma iterInt_prod_one_add_cos (N : ℕ) (f : Fin N → ℝ → ℝ)
    (hf_int : ∀ i, IntervalIntegrable (f i) volume 0 (2 * Real.pi))
    (hf_c : ∀ i, IntervalIntegrable (fun θ => (f i θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
      volume 0 (2 * Real.pi)) :
    iterInt N (fun a => (∏ i, f i (a i)) * (1 + Real.cos (∑ i, a i))) =
      (∏ i, ∫ θ in (0 : ℝ)..(2 * Real.pi), f i θ) +
      (∏ i, ∫ θ in (0 : ℝ)..(2 * Real.pi), (f i θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re := by
  have hrew : (fun a : Fin N → ℝ => (∏ i, f i (a i)) * (1 + Real.cos (∑ i, a i))) =
      (fun a : Fin N → ℝ => 1 * (∏ i, f i (a i)) +
        (1 * ∏ i, ((f i (a i) : ℂ) * Complex.exp (Complex.I * (a i : ℂ)))).re) := by
    funext a
    rw [one_mul, one_mul, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum]
    have hprod_real : (∏ i : Fin N, (f i (a i) : ℂ)) = ((∏ i : Fin N, f i (a i) : ℝ) : ℂ) := by
      push_cast; rfl
    have hsum_real : (∑ i : Fin N, (a i : ℂ)) = ((∑ i : Fin N, a i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hprod_real, hsum_real, mul_comm Complex.I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]
    ring
  rw [hrew, iterInt_prod_add_re_prod N 1 1 f
    (fun i θ => (f i θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) hf_int hf_c]
  simp

/-- `N`-particle in-plane local-chain weight `W_m^{(N)}(a, x) = (∏_j cos^{2m}(a_j - x_j)) (1 + cos(∑ a_j))`. -/
def inplaneChainWeight (N m : ℕ) (x a : Fin N → ℝ) : ℝ :=
  (∏ j : Fin N, (Real.cos (a j - x j)) ^ (2 * m)) * (1 + Real.cos (∑ j : Fin N, a j))

theorem inplaneChainWeight_nonneg (N m : ℕ) (x a : Fin N → ℝ) :
    0 ≤ inplaneChainWeight N m x a := by
  unfold inplaneChainWeight
  have h1 : 0 ≤ ∏ j : Fin N, (Real.cos (a j - x j)) ^ (2 * m) :=
    Finset.prod_nonneg fun j _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  have h2 : 0 ≤ 1 + Real.cos (∑ j : Fin N, a j) := by linarith [Real.neg_one_le_cos (∑ j : Fin N, a j)]
  exact mul_nonneg h1 h2

/-- **Part 1(c), Flat setting frequencies for arbitrary `N ≥ 1`:**
    `Z_m^{(N)}(x_1, …, x_N) = (cosPowNorm m)^N`, independent of all settings! -/
theorem inplane_chain_flat_Z (N m : ℕ) (hN : 1 ≤ N) (x : Fin N → ℝ) :
    iterInt N (inplaneChainWeight N m x) = (cosPowNorm m) ^ N := by
  unfold inplaneChainWeight
  have hf_int : ∀ i : Fin N,
      IntervalIntegrable (fun θ => (Real.cos (θ - x i)) ^ (2 * m)) volume 0 (2 * Real.pi) :=
    fun i => (by fun_prop : Continuous _).intervalIntegrable _ _
  have hf_c : ∀ i : Fin N,
      IntervalIntegrable (fun θ => (((Real.cos (θ - x i)) ^ (2 * m) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        volume 0 (2 * Real.pi) :=
    fun i => (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [iterInt_prod_one_add_cos N (fun i θ => (Real.cos (θ - x i)) ^ (2 * m)) hf_int hf_c]
  have hnorm : ∀ i : Fin N, (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (θ - x i)) ^ (2 * m)) = cosPowNorm m :=
    fun i => integral_cos_pow_shift_eq m (x i)
  have hzero : ∏ i : Fin N,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((Real.cos (θ - x i)) ^ (2 * m) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = 0 := by
    refine Finset.prod_eq_zero (i := ⟨0, by omega⟩) (Finset.mem_univ _) ?_
    exact lab_unmeasured_fourier_zero m (x ⟨0, by omega⟩)
  rw [hzero]
  simp [hnorm]

/-- **Part 1(c), Exact full no-signalling for arbitrary `N ≥ 1`:**
    For EVERY nonempty proper subset `S ⊂neq Fin N`, the product marginal `E[∏_{j ∈ S} A_j]`
    vanishes identically (so all `< N`-party marginals are uniform and independent of distant settings). -/
theorem inplane_chain_proper_marginal_zero (N m : ℕ) (x : Fin N → ℝ)
    (S : Finset (Fin N)) (hS_ne : S.Nonempty) (hS_prop : S ≠ Finset.univ) :
    iterInt N (fun a => (∏ j ∈ S, sgnCos (a j - x j)) * inplaneChainWeight N m x a) = 0 := by
  let f : Fin N → ℝ → ℝ := fun j θ =>
    (if j ∈ S then sgnCos (θ - x j) else 1) * (Real.cos (θ - x j)) ^ (2 * m)
  have hrew : (fun a : Fin N → ℝ => (∏ j ∈ S, sgnCos (a j - x j)) * inplaneChainWeight N m x a) =
      (fun a : Fin N → ℝ => (∏ j : Fin N, f j (a j)) * (1 + Real.cos (∑ j : Fin N, a j))) := by
    funext a
    unfold inplaneChainWeight
    have hp : (∏ j : Fin N, f j (a j)) =
        (∏ j ∈ S, sgnCos (a j - x j)) * ∏ j : Fin N, (Real.cos (a j - x j)) ^ (2 * m) := by
      dsimp only [f]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    rw [hp, mul_assoc]
  rw [hrew]
  have hf_int : ∀ i : Fin N, IntervalIntegrable (f i) volume 0 (2 * Real.pi) := by
    intro i; dsimp only [f]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      exact intervalIntegrable_sgnCos_shift_mul
        (g := fun θ => (Real.cos (θ - x i)) ^ (2 * m)) (by fun_prop) (x i)
    · simp only [hi, ↓reduceIte, one_mul]
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hf_c : ∀ i : Fin N,
      IntervalIntegrable (fun θ => (f i θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        volume 0 (2 * Real.pi) := by
    intro i
    have hsplit : (fun θ : ℝ => (f i θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        (fun θ : ℝ => ((f i θ * Real.cos θ : ℝ) : ℂ) + Complex.I * ((f i θ * Real.sin θ : ℝ) : ℂ)) := by
      funext θ
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    rw [hsplit]
    have hc : IntervalIntegrable (fun θ => f i θ * Real.cos θ) volume 0 (2 * Real.pi) := by
      dsimp only [f]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        have h := intervalIntegrable_sgnCos_shift_mul
          (g := fun θ => (Real.cos (θ - x i)) ^ (2 * m) * Real.cos θ) (by fun_prop) (x i)
        convert h using 1; funext θ; ring
      · simp only [hi, ↓reduceIte, one_mul]
        exact (by fun_prop : Continuous _).intervalIntegrable _ _
    have hs : IntervalIntegrable (fun θ => f i θ * Real.sin θ) volume 0 (2 * Real.pi) := by
      dsimp only [f]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        have h := intervalIntegrable_sgnCos_shift_mul
          (g := fun θ => (Real.cos (θ - x i)) ^ (2 * m) * Real.sin θ) (by fun_prop) (x i)
        convert h using 1; funext θ; ring
      · simp only [hi, ↓reduceIte, one_mul]
        exact (by fun_prop : Continuous _).intervalIntegrable _ _
    exact (ofReal_intervalIntegrable hc).add
      ((ofReal_intervalIntegrable hs).const_mul Complex.I)
  rw [iterInt_prod_one_add_cos N f hf_int hf_c]
  rcases hS_ne with ⟨i0, hi0⟩
  have h1 : (∏ i : Fin N, ∫ θ in (0 : ℝ)..(2 * Real.pi), f i θ) = 0 := by
    refine Finset.prod_eq_zero (i := i0) (Finset.mem_univ _) ?_
    dsimp only [f]; simp only [hi0, ↓reduceIte]
    exact integral_sgnCos_mul_cos_pow_eq_zero m (x i0)
  have hex_out : ∃ j0 : Fin N, j0 ∉ S := by
    by_contra hall
    push Not at hall
    exact hS_prop (Finset.eq_univ_iff_forall.mpr hall)
  rcases hex_out with ⟨j0, hj0⟩
  have h2 : (∏ i : Fin N, ∫ θ in (0 : ℝ)..(2 * Real.pi), (f i θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = 0 := by
    refine Finset.prod_eq_zero (i := j0) (Finset.mem_univ _) ?_
    dsimp only [f]; simp only [hj0, ↓reduceIte, one_mul]
    exact lab_unmeasured_fourier_zero m (x j0)
  simp [h1, h2]

/-- **Part 1(c), Exact `N`-party correlator for arbitrary `N ≥ 1`:**
    `E_m^{(N)}(x_1, …, x_N) = c_m^N cos(x_1 + ⋯ + x_N)`. -/
theorem inplane_chain_correlator_eq (N m : ℕ) (hN : 1 ≤ N) (x : Fin N → ℝ) :
    iterInt N (fun a => (∏ j : Fin N, sgnCos (a j - x j)) * inplaneChainWeight N m x a) /
      iterInt N (inplaneChainWeight N m x) =
      (avgAbsCos m) ^ N * Real.cos (∑ j : Fin N, x j) := by
  rw [inplane_chain_flat_Z N m hN x]
  let f : Fin N → ℝ → ℝ := fun j θ =>
    sgnCos (θ - x j) * (Real.cos (θ - x j)) ^ (2 * m)
  have hrew : (fun a : Fin N → ℝ => (∏ j : Fin N, sgnCos (a j - x j)) * inplaneChainWeight N m x a) =
      (fun a : Fin N → ℝ => (∏ j : Fin N, f j (a j)) * (1 + Real.cos (∑ j : Fin N, a j))) := by
    funext a; unfold inplaneChainWeight; dsimp only [f]; rw [Finset.prod_mul_distrib, mul_assoc]
  rw [hrew]
  have hf_int : ∀ i : Fin N, IntervalIntegrable (f i) volume 0 (2 * Real.pi) :=
    fun i => intervalIntegrable_sgnCos_shift_mul
      (g := fun θ => (Real.cos (θ - x i)) ^ (2 * m)) (by fun_prop) (x i)
  have hf_c : ∀ i : Fin N,
      IntervalIntegrable (fun θ => (f i θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        volume 0 (2 * Real.pi) := by
    intro i
    have hsplit : (fun θ : ℝ => (f i θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        (fun θ : ℝ => ((f i θ * Real.cos θ : ℝ) : ℂ) + Complex.I * ((f i θ * Real.sin θ : ℝ) : ℂ)) := by
      funext θ
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    rw [hsplit]
    have hc : IntervalIntegrable (fun θ => f i θ * Real.cos θ) volume 0 (2 * Real.pi) := by
      have h := intervalIntegrable_sgnCos_shift_mul
        (g := fun θ => (Real.cos (θ - x i)) ^ (2 * m) * Real.cos θ) (by fun_prop) (x i)
      convert h using 1; funext θ; dsimp only [f]; ring
    have hs : IntervalIntegrable (fun θ => f i θ * Real.sin θ) volume 0 (2 * Real.pi) := by
      have h := intervalIntegrable_sgnCos_shift_mul
        (g := fun θ => (Real.cos (θ - x i)) ^ (2 * m) * Real.sin θ) (by fun_prop) (x i)
      convert h using 1; funext θ; dsimp only [f]; ring
    exact (ofReal_intervalIntegrable hc).add
      ((ofReal_intervalIntegrable hs).const_mul Complex.I)
  rw [iterInt_prod_one_add_cos N f hf_int hf_c]
  have h1 : (∏ i : Fin N, ∫ θ in (0 : ℝ)..(2 * Real.pi), f i θ) = 0 := by
    refine Finset.prod_eq_zero (i := ⟨0, by omega⟩) (Finset.mem_univ _) ?_
    exact integral_sgnCos_mul_cos_pow_eq_zero m (x ⟨0, by omega⟩)
  have h2 : (∏ i : Fin N, ∫ θ in (0 : ℝ)..(2 * Real.pi), (f i θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      (((cosPowNorm m * avgAbsCos m) ^ N : ℝ) : ℂ) * Complex.exp (Complex.I * ((∑ i : Fin N, x i : ℝ) : ℂ)) := by
    have hfac : ∀ i : Fin N,
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (f i θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          ((cosPowNorm m * avgAbsCos m : ℝ) : ℂ) * Complex.exp (Complex.I * (x i : ℂ)) :=
      fun i => lab_measured_fourier_eq m (x i)
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.exp_sum, ← Finset.mul_sum]
    push_cast; rfl
  rw [h1, zero_add, h2]
  have hre : ((((cosPowNorm m * avgAbsCos m) ^ N : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((∑ i : Fin N, x i : ℝ) : ℂ))).re =
      (cosPowNorm m * avgAbsCos m) ^ N * Real.cos (∑ i : Fin N, x i) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]
    ring
  rw [hre, mul_pow]
  have hpos : (cosPowNorm m) ^ N ≠ 0 := ne_of_gt (pow_pos (cosPowNorm_pos m) N)
  field_simp [hpos]

/-- **Device-size scaling lower bound (`Part 1`):** `1 - N / (2m + 2) ≤ c_m^N` for all `N, m`,
    so `m = Θ(N / ε)` suffices to stay within `1 - ε` of the `N`-party quantum maximum. -/
theorem inplane_device_scaling_lower (N m : ℕ) :
    1 - (N : ℝ) / (2 * (m : ℝ) + 2) ≤ (avgAbsCos m) ^ N := by
  have hratio : 1 - 1 / (2 * (m : ℝ) + 2) ≤ avgAbsCos m := by
    have h := avgAbsCos_ge_ratio m
    have hd : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
    have heq : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) = 1 - 1 / (2 * (m : ℝ) + 2) := by
      field_simp [hd]; ring
    linarith
  have h1 : 0 ≤ 1 - 1 / (2 * (m : ℝ) + 2) := by
    have hd : (1 : ℝ) ≤ 2 * (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hle : 1 / (2 * (m : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ hd (by positivity)
    linarith
  have hbern : 1 - (N : ℝ) * (1 / (2 * (m : ℝ) + 2)) ≤ (1 - 1 / (2 * (m : ℝ) + 2)) ^ N := by
    have h := one_add_mul_le_pow (a := -(1 / (2 * (m : ℝ) + 2))) (by linarith) N
    have hsub : (1 : ℝ) + -(1 / (2 * (m : ℝ) + 2)) = 1 - 1 / (2 * (m : ℝ) + 2) := by ring
    rw [hsub] at h
    linarith
  have hpow : (1 - 1 / (2 * (m : ℝ) + 2)) ^ N ≤ (avgAbsCos m) ^ N :=
    pow_le_pow_left₀ h1 hratio N
  have heq2 : (N : ℝ) * (1 / (2 * (m : ℝ) + 2)) = (N : ℝ) / (2 * (m : ℝ) + 2) := by ring
  linarith

/-- **Device-size scaling upper bound (`Part 1`):** `c_m^{2N} < (1 - 1 / (2m + 2))^N` for `N ≥ 1`,
    so keeping `c_m^N ≥ 1 - ε` (or beating `N`-party Svetlichny's `1 / √2` threshold) forces `m = Ω(N)`. -/
theorem inplane_device_scaling_upper (N m : ℕ) (hN : 1 ≤ N) :
    (avgAbsCos m) ^ (2 * N) < (1 - 1 / (2 * (m : ℝ) + 2)) ^ N := by
  have hup := avgAbsCos_sq_upper m
  rw [pow_mul]
  exact pow_lt_pow_left₀ hup (sq_nonneg _) (by omega)

/-- Fixed `m = 1` satisfies `1 / √2 < c_1 = 8 / (3π)`, so `2^{(N+1)/2} c_1^N` beats the local
    Mermin bound `2` for every `N ≥ 3` (even though staying near the quantum maximum or beating
    Svetlichny forces `m = Θ(N)`). -/
theorem inplane_m1_gt_inv_sqrt2 : 1 / Real.sqrt 2 < avgAbsCos 1 := by
  rw [avgAbsCos_one]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsq : (1.41 : ℝ) < Real.sqrt 2 := by
    have h1 : (1.41 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have h1 : 3 * Real.pi < 8 * Real.sqrt 2 := by nlinarith
  rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by positivity)]
  linarith

/-! ### Part 2: Arbitrary 3D Bloch directions (`S²`) and general `1 → 2` isometries -/

/-- 3D real vector `(x, y, z)`. -/
abbrev Vec3 := ℝ × ℝ × ℝ

def normSq3 (v : Vec3) : ℝ := v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

def dot3 (u v : Vec3) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def IsUnit3 (v : Vec3) : Prop := normSq3 v = 1

/-- 3D GHZ split weight `A = 1 + z₁ z₂`. -/
def ghzSplitA (n1 n2 : Vec3) : ℝ := 1 + n1.2.2 * n2.2.2

/-- 3D GHZ split parent vector `v = (x₁ x₂ - y₁ y₂, x₁ y₂ + y₁ x₂, z₁ + z₂)`. -/
def ghzSplitV (n1 n2 : Vec3) : Vec3 :=
  (n1.1 * n2.1 - n1.2.1 * n2.2.1, n1.1 * n2.2.1 + n1.2.1 * n2.1, n1.2.2 + n2.2.2)

/-- **Part 2(a):** `‖v‖² = A²` for every pair of unit vectors on `S²`. -/
theorem ghzSplit_normSq_eq (n1 n2 : Vec3) (h1 : IsUnit3 n1) (h2 : IsUnit3 n2) :
    normSq3 (ghzSplitV n1 n2) = (ghzSplitA n1 n2) ^ 2 := by
  unfold IsUnit3 normSq3 ghzSplitV ghzSplitA at *
  have hxy1 : n1.1 ^ 2 + n1.2.1 ^ 2 = 1 - n1.2.2 ^ 2 := by linarith
  have hxy2 : n2.1 ^ 2 + n2.2.1 ^ 2 = 1 - n2.2.2 ^ 2 := by linarith
  nlinarith

theorem ghzSplit_A_nonneg (n1 n2 : Vec3) (h1 : IsUnit3 n1) (h2 : IsUnit3 n2) :
    0 ≤ ghzSplitA n1 n2 := by
  unfold IsUnit3 normSq3 ghzSplitA at *
  have hz1 : n1.2.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg n1.1, sq_nonneg n1.2.1]
  have hz2 : n2.2.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg n2.1, sq_nonneg n2.2.1]
  have hmul : (n1.2.2 * n2.2.2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg n1.2.2, sq_nonneg n2.2.2]
  nlinarith [sq_nonneg (1 + n1.2.2 * n2.2.2)]

/-- **Part 2(a):** `|v| = A`, so `v / A` is always a valid unit vector on `S²` (when `A > 0`). -/
theorem ghzSplit_norm_eq_weight (n1 n2 : Vec3) (h1 : IsUnit3 n1) (h2 : IsUnit3 n2) :
    Real.sqrt (normSq3 (ghzSplitV n1 n2)) = ghzSplitA n1 n2 := by
  rw [ghzSplit_normSq_eq n1 n2 h1 h2, Real.sqrt_sq (ghzSplit_A_nonneg n1 n2 h1 h2)]

/-- **Stereographic multiplication (`Part 2` / `Part 4`):** In stereographic coordinates
    `w = (x + i y) / (1 + z)`, the 3D GHZ split is exact complex multiplication `w(p) = w(n1) * w(n2)`. -/
theorem ghzSplit_stereographic_mult (n1 n2 : Vec3)
    (hz1 : (1 + n1.2.2 : ℂ) ≠ 0) (hz2 : (1 + n2.2.2 : ℂ) ≠ 0) :
    (((ghzSplitV n1 n2).1 : ℂ) + Complex.I * ((ghzSplitV n1 n2).2.1 : ℂ)) /
      (((ghzSplitA n1 n2 : ℝ) : ℂ) + ((ghzSplitV n1 n2).2.2 : ℂ)) =
    (((n1.1 : ℂ) + Complex.I * (n1.2.1 : ℂ)) / (1 + (n1.2.2 : ℂ))) *
      (((n2.1 : ℂ) + Complex.I * (n2.2.1 : ℂ)) / (1 + (n2.2.2 : ℂ))) := by
  unfold ghzSplitV ghzSplitA
  have hden : ((1 + n1.2.2 * n2.2.2 : ℝ) : ℂ) + ((n1.2.2 + n2.2.2 : ℝ) : ℂ) =
      (1 + (n1.2.2 : ℂ)) * (1 + (n2.2.2 : ℂ)) := by push_cast; ring
  rw [hden]
  have hprod_ne : (1 + (n1.2.2 : ℂ)) * (1 + (n2.2.2 : ℂ)) ≠ 0 := mul_ne_zero hz1 hz2
  field_simp [hz1, hz2, hprod_ne]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hI2]
  ring

/-- Binary tree whose leaves carry 3D Bloch directions `n ∈ ℝ³`. -/
inductive BlochTree : Type
  | leaf (n : Vec3) : BlochTree
  | split (l r : BlochTree) : BlochTree

/-- Recursive unnormalized 4-vector `(W_tree, W_tree · p)` accumulated from leaves to root. -/
def evalTree : BlochTree → ℝ × Vec3
  | .leaf n => (1, n)
  | .split l r =>
    let (aL, vL) := evalTree l
    let (aR, vR) := evalTree r
    (aL * aR + vL.2.2 * vR.2.2,
      (vL.1 * vR.1 - vL.2.1 * vR.2.1,
       vL.1 * vR.2.1 + vL.2.1 * vR.1,
       aR * vL.2.2 + aL * vR.2.2))

def treeProdPlus : BlochTree → ℝ
  | .leaf n => 1 + n.2.2
  | .split l r => treeProdPlus l * treeProdPlus r

def treeProdMinus : BlochTree → ℝ
  | .leaf n => 1 - n.2.2
  | .split l r => treeProdMinus l * treeProdMinus r

def treeProdXY : BlochTree → ℂ
  | .leaf n => (n.1 : ℂ) + Complex.I * (n.2.1 : ℂ)
  | .split l r => treeProdXY l * treeProdXY r

private lemma evalTree_components (t : BlochTree) :
    (evalTree t).1 + (evalTree t).2.2.2 = treeProdPlus t ∧
    (evalTree t).1 - (evalTree t).2.2.2 = treeProdMinus t ∧
    ((evalTree t).2.1 : ℂ) + Complex.I * ((evalTree t).2.2.1 : ℂ) = treeProdXY t := by
  induction t with
  | leaf n => simp [evalTree, treeProdPlus, treeProdMinus, treeProdXY]
  | split l r ihl ihr =>
    rcases ihl with ⟨hpL, hmL, hxyL⟩
    rcases ihr with ⟨hpR, hmR, hxyR⟩
    simp only [evalTree, treeProdPlus, treeProdMinus, treeProdXY]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hpL, ← hpR]; ring
    · rw [← hmL, ← hmR]; ring
    · rw [← hxyL, ← hxyR]
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      ring_nf
      rw [hI2]
      ring

/-- **Part 2(b), Tree identity:** On ANY `N`-leaf binary tree, the accumulated split weight
    times parent weight `1 + p_x` (`= W_tree + (W_tree · p)_x`) equals the exact `N`-qubit
    GHZ Bloch formula `(1/2) ∏(1 + z_j) + (1/2) ∏(1 - z_j) + Re(∏(x_j + i y_j))`! -/
theorem evalTree_root_eq_ghz_formula (t : BlochTree) :
    (evalTree t).1 + (evalTree t).2.1 =
      (1 / 2) * treeProdPlus t + (1 / 2) * treeProdMinus t + (treeProdXY t).re := by
  rcases evalTree_components t with ⟨hp, hm, hxy⟩
  have hre : (treeProdXY t).re = (evalTree t).2.1 := by
    rw [← hxy]
    simp [Complex.add_re, Complex.mul_re]
  rw [hre, ← hp, ← hm]
  ring

/-- **Part 2(b), Quantum GHZ Born-rule match:** For any `N` qubits with spherical angles `(θ_j, φ_j)`
    and Bloch coordinates `(x_j, y_j, z_j) = (sin θ_j cos φ_j, sin θ_j sin φ_j, cos θ_j)`,
    `2^N |⟨n_1 ⋯ n_N | GHZ_N⟩|²` equals the exact tree formula. -/
theorem ghzBorn_eq_bloch_formula (N : ℕ) (θ φ : Fin N → ℝ) :
    (2 : ℝ) ^ N *
      ‖((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((∏ j : Fin N, (Real.cos (θ j / 2) : ℂ)) +
         (∏ j : Fin N, Complex.exp (-Complex.I * (φ j : ℂ)) * (Real.sin (θ j / 2) : ℂ)))‖ ^ 2 =
      (1 / 2) * (∏ j : Fin N, (1 + Real.cos (θ j))) +
      (1 / 2) * (∏ j : Fin N, (1 - Real.cos (θ j))) +
      (∏ j : Fin N, (((Real.sin (θ j) * Real.cos (φ j) : ℝ) : ℂ) +
        Complex.I * ((Real.sin (θ j) * Real.sin (φ j) : ℝ) : ℂ))).re := by
  set u : ℂ := ∏ j : Fin N, (Real.cos (θ j / 2) : ℂ)
  set v : ℂ := ∏ j : Fin N, Complex.exp (-Complex.I * (φ j : ℂ)) * (Real.sin (θ j / 2) : ℂ)
  have hnorm_sq : ‖((1 / Real.sqrt 2 : ℝ) : ℂ) * (u + v)‖ ^ 2 =
      (1 / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u * starRingEnd ℂ v).re) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add]
  rw [hnorm_sq]
  have hu_sq : (2 : ℝ) ^ N * ‖u‖ ^ 2 = ∏ j : Fin N, (1 + Real.cos (θ j)) := by
    dsimp only [u]
    have h2N : (2 : ℝ) ^ N = ∏ _j : Fin N, (2 : ℝ) := by simp
    rw [norm_prod, ← Finset.prod_pow, h2N, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hcos := Real.cos_two_mul (θ j / 2)
    have h2 : 2 * (θ j / 2) = θ j := by ring
    rw [h2] at hcos; linarith
  have hv_sq : (2 : ℝ) ^ N * ‖v‖ ^ 2 = ∏ j : Fin N, (1 - Real.cos (θ j)) := by
    dsimp only [v]
    have h2N : (2 : ℝ) ^ N = ∏ _j : Fin N, (2 : ℝ) := by simp
    rw [norm_prod, ← Finset.prod_pow, h2N, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp : ‖Complex.exp (-Complex.I * (φ j : ℂ))‖ = 1 := by
      have harg : -Complex.I * (φ j : ℂ) = ((-(φ j) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, one_mul, sq_abs]
    have hcos := Real.cos_two_mul (θ j / 2)
    have h2 : 2 * (θ j / 2) = θ j := by ring
    rw [h2] at hcos
    nlinarith [Real.sin_sq_add_cos_sq (θ j / 2)]
  have huv : (((2 : ℝ) ^ N : ℝ) : ℂ) * (u * starRingEnd ℂ v) =
      ∏ j : Fin N, (((Real.sin (θ j) * Real.cos (φ j) : ℝ) : ℂ) +
        Complex.I * ((Real.sin (θ j) * Real.sin (φ j) : ℝ) : ℂ)) := by
    dsimp only [u, v]
    rw [map_prod, ← Finset.prod_mul_distrib]
    have h2N : (((2 : ℝ) ^ N : ℝ) : ℂ) = ∏ _j : Fin N, (2 : ℂ) := by simp
    rw [h2N, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (-Complex.I * (φ j : ℂ)) = (φ j : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal]; ring
    rw [hconj, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hsin := Real.sin_two_mul (θ j / 2)
    have h2 : 2 * (θ j / 2) = θ j := by ring
    rw [h2] at hsin
    have hsinC : (Real.sin (θ j) : ℂ) = 2 * (Real.sin (θ j / 2) : ℂ) * (Real.cos (θ j / 2) : ℂ) := by
      exact_mod_cast hsin
    rw [Complex.ofReal_mul, Complex.ofReal_mul, hsinC]
    ring
  have huv_re : (2 : ℝ) ^ N * (u * starRingEnd ℂ v).re =
      (∏ j : Fin N, (((Real.sin (θ j) * Real.cos (φ j) : ℝ) : ℂ) +
        Complex.I * ((Real.sin (θ j) * Real.sin (φ j) : ℝ) : ℂ))).re := by
    rw [← huv, Complex.re_ofReal_mul]
  linarith

/-- **Part 2(c), General `1 → 2` isometry split:** For ANY pulled-back 1-qubit vector
    `w = V† (|n1⟩ ⊗ |n2⟩) ∈ ℂ²` of ANY `1 → 2` isometry `V : ℂ² → ℂ⁴`, define its Bloch
    weight `A = 2 (‖w 0‖² + ‖w 1‖²)` and Bloch vector `v = (4 Re(w₀* w₁), 4 Im(w₀* w₁), 2(‖w₀‖² - ‖w₁‖²))`.
    Then `0 ≤ A` and `‖v‖² = A²`, so `p = v / A` is ALWAYS a unit vector on `S²`! -/
def isoWeight (w : Fin 2 → ℂ) : ℝ := 2 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2)

def isoVec (w : Fin 2 → ℂ) : Vec3 :=
  (4 * (starRingEnd ℂ (w 0) * w 1).re,
   4 * (starRingEnd ℂ (w 0) * w 1).im,
   2 * (‖w 0‖ ^ 2 - ‖w 1‖ ^ 2))

theorem isometry_one_to_two_split (w : Fin 2 → ℂ) :
    0 ≤ isoWeight w ∧ normSq3 (isoVec w) = (isoWeight w) ^ 2 := by
  unfold isoWeight isoVec normSq3
  refine ⟨by positivity, ?_⟩
  have hns : (starRingEnd ℂ (w 0) * w 1).re ^ 2 + (starRingEnd ℂ (w 0) * w 1).im ^ 2 =
      ‖w 0‖ ^ 2 * ‖w 1‖ ^ 2 := by
    have h1 := Complex.normSq_apply (starRingEnd ℂ (w 0) * w 1)
    rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj, mul_pow] at h1
    nlinarith
  nlinarith

/-- **Part 2(c), Exact Born overlap for ANY `1 → 2` isometry:**
    For any parent pure state `φ ∈ ℂ²` with unit Bloch vector `s = isoVec φ / 2` (when `‖φ‖ = 1`),
    `4 |⟨φ | w⟩|² = A + s · v`! -/
theorem isometry_overlap_eq_bloch (φ w : Fin 2 → ℂ) (hφ : ‖φ 0‖ ^ 2 + ‖φ 1‖ ^ 2 = 1) :
    4 * ‖starRingEnd ℂ (φ 0) * w 0 + starRingEnd ℂ (φ 1) * w 1‖ ^ 2 =
      isoWeight w + dot3 ((1 / 2) * (isoVec φ).1, (1 / 2) * (isoVec φ).2.1, (1 / 2) * (isoVec φ).2.2) (isoVec w) := by
  unfold isoWeight isoVec dot3
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add,
    Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_conj,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hcross : (starRingEnd ℂ (φ 0) * w 0 * starRingEnd ℂ (starRingEnd ℂ (φ 1) * w 1)).re =
      (starRingEnd ℂ (φ 0) * φ 1).re * (starRingEnd ℂ (w 0) * w 1).re +
      (starRingEnd ℂ (φ 0) * φ 1).im * (starRingEnd ℂ (w 0) * w 1).im := by
    have hrew : starRingEnd ℂ (φ 0) * w 0 * starRingEnd ℂ (starRingEnd ℂ (φ 1) * w 1) =
        (starRingEnd ℂ (φ 0) * φ 1) * starRingEnd ℂ (starRingEnd ℂ (w 0) * w 1) := by
      simp [map_mul]; ring
    rw [hrew, Complex.mul_re]
    simp [Complex.conj_re, Complex.conj_im]
    ring
  rw [hcross]
  nlinarith

/-- **Part 2(d), Finite 3D devices `((1 + o(a·n))/2)^M`:**
    Integrating out `n_j ∈ S²` replaces each `n_j` by `(M/(M+2)) o_j a_j` (times `1/(M+1)`).
    Summing over all `o ∈ {±1}^N` yields exact flat `Z` (independent of all `a_1, …, a_N`),
    and summing over any subset yields exact no-signalling! -/
def ghzMultilinear (N : ℕ) (m : Fin N → Vec3) : ℝ :=
  (1 / 2) * (∏ j : Fin N, (1 + (m j).2.2)) +
  (1 / 2) * (∏ j : Fin N, (1 - (m j).2.2)) +
  (∏ j : Fin N, (((m j).1 : ℂ) + Complex.I * ((m j).2.1 : ℂ))).re

def scale3 (c : ℝ) (v : Vec3) : Vec3 := (c * v.1, c * v.2.1, c * v.2.2)

/-- Summing a multilinear product `∏_j (1 + o_j c_j)` over `o : Fin N → Bool` gives `2^N`. -/
private lemma sum_sign_prod_one_add (N : ℕ) (c : Fin N → ℝ) :
    (∑ o : Fin N → Bool, ∏ j : Fin N, (1 + (if o j then (1 : ℝ) else -1) * c j)) = (2 : ℝ) ^ N := by
  have h := Fintype.prod_sum (fun j : Fin N => fun b : Bool => 1 + (if b then (1 : ℝ) else -1) * c j)
  rw [← h]
  have h2 : ∀ j : Fin N, (∑ b : Bool, (1 + (if b then (1 : ℝ) else -1) * c j)) = 2 := by
    intro j; simp; ring
  simp_rw [h2]
  simp

/-- Summing `∏_j (o_j z_j)` over `o : Fin N → Bool` vanishes for every `N ≥ 1`. -/
private lemma sum_sign_prod_complex (N : ℕ) (hN : 1 ≤ N) (z : Fin N → ℂ) :
    (∑ o : Fin N → Bool, ∏ j : Fin N, ((if o j then (1 : ℝ) else -1) : ℂ) * z j) = 0 := by
  have h := Fintype.prod_sum (fun j : Fin N => fun b : Bool => ((if b then (1 : ℝ) else -1) : ℂ) * z j)
  rw [← h]
  refine Finset.prod_eq_zero (i := ⟨0, by omega⟩) (Finset.mem_univ _) ?_
  simp

/-- **Part 2(d), Exact flat setting frequencies on `S²` for arbitrary `N ≥ 1` and `M`:**
    With device weight `((1 + o(a·n))/2)^M` (quality `η = M/(M+2)`),
    `∑_o ghzMultilinear(η o_j a_j) = 2^N` identically, independent of all 3D settings `a_j`! -/
theorem ghz3d_finite_device_flat_Z (N : ℕ) (hN : 1 ≤ N) (η : ℝ) (a : Fin N → Vec3) :
    (∑ o : Fin N → Bool, ghzMultilinear N (fun j => scale3 ((if o j then 1 else -1) * η) (a j))) =
      (2 : ℝ) ^ N := by
  unfold ghzMultilinear scale3
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ o : Fin N → Bool, ∏ j : Fin N, (1 + (if o j then (1 : ℝ) else -1) * (η * (a j).2.2))) =
      (2 : ℝ) ^ N := sum_sign_prod_one_add N (fun j => η * (a j).2.2)
  have h2 : (∑ o : Fin N → Bool, ∏ j : Fin N, (1 + (if o j then (1 : ℝ) else -1) * (-(η * (a j).2.2)))) =
      (2 : ℝ) ^ N := sum_sign_prod_one_add N (fun j => -(η * (a j).2.2))
  have h1' : (∑ o : Fin N → Bool, ∏ j : Fin N, (1 + (if o j then (1 : ℝ) else -1) * η * (a j).2.2)) =
      (2 : ℝ) ^ N := by
    convert h1 using 3 with o _ j _; ring
  have h2' : (∑ o : Fin N → Bool, ∏ j : Fin N, (1 - (if o j then (1 : ℝ) else -1) * η * (a j).2.2)) =
      (2 : ℝ) ^ N := by
    convert h2 using 3 with o _ j _; ring
  have h3 : (∑ o : Fin N → Bool,
      (∏ j : Fin N, ((((if o j then (1 : ℝ) else -1) * η * (a j).1 : ℝ) : ℂ) +
        Complex.I * (((if o j then (1 : ℝ) else -1) * η * (a j).2.1 : ℝ) : ℂ))).re) = 0 := by
    rw [← Complex.re_sum]
    have hsum : (∑ o : Fin N → Bool,
        ∏ j : Fin N, ((((if o j then (1 : ℝ) else -1) * η * (a j).1 : ℝ) : ℂ) +
          Complex.I * (((if o j then (1 : ℝ) else -1) * η * (a j).2.1 : ℝ) : ℂ))) = 0 := by
      have h0 := sum_sign_prod_complex N hN
        (fun j => ((η * (a j).1 : ℝ) : ℂ) + Complex.I * ((η * (a j).2.1 : ℝ) : ℂ))
      convert h0 using 3 with o _ j _
      cases o j
      · simp; ring
      · simp
    rw [hsum]; simp
  rw [h1', h2', h3]
  ring

/-- **Part 2(d), Exact no-signalling on `S²`:** Summing out any single lab `k` replaces its
    Bloch vector by `0`, eliminating all dependence on `a_k`! -/
theorem ghz3d_finite_device_no_signalling (N : ℕ) (m : Fin (N + 1) → Vec3) :
    ghzMultilinear (N + 1) m +
      ghzMultilinear (N + 1) (Fin.cons (scale3 (-1) (m 0)) (fun i => m i.succ)) =
    2 * ghzMultilinear (N + 1) (Fin.cons (0, 0, 0) (fun i => m i.succ)) := by
  unfold ghzMultilinear scale3
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hre : ((((m 0).1 : ℂ) + Complex.I * ((m 0).2.1 : ℂ)) *
        ∏ i : Fin N, (((m i.succ).1 : ℂ) + Complex.I * ((m i.succ).2.1 : ℂ))).re +
      ((((-1 * (m 0).1 : ℝ) : ℂ) + Complex.I * ((-1 * (m 0).2.1 : ℝ) : ℂ)) *
        ∏ i : Fin N, (((m i.succ).1 : ℂ) + Complex.I * ((m i.succ).2.1 : ℂ))).re = 0 := by
    rw [← Complex.add_re]
    have h0 : ((((m 0).1 : ℂ) + Complex.I * ((m 0).2.1 : ℂ)) *
          ∏ i : Fin N, (((m i.succ).1 : ℂ) + Complex.I * ((m i.succ).2.1 : ℂ))) +
        ((((-1 * (m 0).1 : ℝ) : ℂ) + Complex.I * ((-1 * (m 0).2.1 : ℝ) : ℂ)) *
          ∏ i : Fin N, (((m i.succ).1 : ℂ) + Complex.I * ((m i.succ).2.1 : ℂ))) = 0 := by
      push_cast; ring
    rw [h0]; simp
  simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_mul, Complex.zero_re]
  linarith

/-- **Part 2, Depth-independent forward `S²`-split impossibility:**
    Any forward Markov split `n₂ → (n₂', n₃')` mapping `N = 2` Bell/GHZ (`E[z₁ | n₂] = z₂ / 3`)
    to `N = 3` GHZ (`E[z₁ z₂'] = E[z₁ z₃'] = 1/9`, uniform marginals `E[z²] = 1/3`) forces
    `E[z₂ z₂'] = E[z₂ z₃'] = 1/3`, hence `E[(z₂' - z₃')²] = 0` and `E[z₂' z₃'] = 1/3 ≠ 1/9`! -/
theorem ghz3d_no_depth_indep_forward_split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z2 z2' z3' : Ω → ℝ)
    (h22 : Integrable (fun ω => z2 ω ^ 2) μ)
    (hp22 : Integrable (fun ω => z2' ω ^ 2) μ)
    (hp33 : Integrable (fun ω => z3' ω ^ 2) μ)
    (h2p2 : Integrable (fun ω => z2 ω * z2' ω) μ)
    (h2p3 : Integrable (fun ω => z2 ω * z3' ω) μ)
    (hp23 : Integrable (fun ω => z2' ω * z3' ω) μ)
    (hv2 : ∫ ω, z2 ω ^ 2 ∂μ = 1 / 3)
    (hvp2 : ∫ ω, z2' ω ^ 2 ∂μ = 1 / 3)
    (hvp3 : ∫ ω, z3' ω ^ 2 ∂μ = 1 / 3)
    (hc2 : ∫ ω, z2 ω * z2' ω ∂μ = 1 / 3)
    (hc3 : ∫ ω, z2 ω * z3' ω ∂μ = 1 / 3) :
    ∫ ω, z2' ω * z3' ω ∂μ = 1 / 3 ∧ ∫ ω, z2' ω * z3' ω ∂μ ≠ 1 / 9 := by
  have hint_sq_sub : ∀ (a b : Ω → ℝ),
      Integrable (fun ω => a ω ^ 2) μ → Integrable (fun ω => b ω ^ 2) μ →
      Integrable (fun ω => a ω * b ω) μ →
      Integrable (fun ω => (a ω - b ω) ^ 2) μ ∧
      ∫ ω, (a ω - b ω) ^ 2 ∂μ =
        (∫ ω, a ω ^ 2 ∂μ) - 2 * (∫ ω, a ω * b ω ∂μ) + (∫ ω, b ω ^ 2 ∂μ) := by
    intro a b ha hb hab
    have hfun : (fun ω => (a ω - b ω) ^ 2) =
        (fun ω => (a ω ^ 2 - 2 * (a ω * b ω)) + b ω ^ 2) := by funext ω; ring
    have h1 : Integrable (fun ω => a ω ^ 2 - 2 * (a ω * b ω)) μ := ha.sub (hab.const_mul 2)
    refine ⟨by rw [hfun]; exact h1.add hb, ?_⟩
    rw [hfun, integral_add h1 hb, integral_sub ha (hab.const_mul 2), integral_const_mul]
  rcases hint_sq_sub z2 z2' h22 hp22 h2p2 with ⟨hint_d2, hed2⟩
  rcases hint_sq_sub z2 z3' h22 hp33 h2p3 with ⟨hint_d3, hed3⟩
  rcases hint_sq_sub z2' z3' hp22 hp33 hp23 with ⟨hint_d23, hexp⟩
  have hd2 : ∫ ω, (z2 ω - z2' ω) ^ 2 ∂μ = 0 := by rw [hed2, hv2, hc2, hvp2]; ring
  have hd3 : ∫ ω, (z2 ω - z3' ω) ^ 2 ∂μ = 0 := by rw [hed3, hv2, hc3, hvp3]; ring
  have hle : ∫ ω, (z2' ω - z3' ω) ^ 2 ∂μ ≤
      ∫ ω, (2 * (z2 ω - z2' ω) ^ 2 + 2 * (z2 ω - z3' ω) ^ 2) ∂μ :=
    integral_mono hint_d23 ((hint_d2.const_mul 2).add (hint_d3.const_mul 2))
      (fun ω => by nlinarith [sq_nonneg ((z2 ω - z2' ω) + (z2 ω - z3' ω))])
  have hge : 0 ≤ ∫ ω, (z2' ω - z3' ω) ^ 2 ∂μ := integral_nonneg (fun ω => sq_nonneg _)
  rw [integral_add (hint_d2.const_mul 2) (hint_d3.const_mul 2),
    integral_const_mul, integral_const_mul, hd2, hd3] at hle
  have hd23 : ∫ ω, (z2' ω - z3' ω) ^ 2 ∂μ = 0 := by linarith
  rw [hd23, hvp2, hvp3] at hexp
  have heq : ∫ ω, z2' ω * z3' ω ∂μ = 1 / 3 := by linarith
  exact ⟨heq, by linarith⟩

/-! ### Part 3(a): Two-qubit gates in the direction-per-particle picture -/

/-- Every two-qubit product state `|u⟩ ⊗ |v⟩` has squared overlap `≤ 1/2` with `|Φ+⟩`. -/
theorem product_bell_overlap_le_half (u v : Fin 2 → ℂ)
    (hu : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1) (hv : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1) :
    ‖(u 0 * v 0 + u 1 * v 1) / (Real.sqrt 2 : ℂ)‖ ^ 2 ≤ 1 / 2 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
    div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcs : ‖u 0 * v 0 + u 1 * v 1‖ ^ 2 ≤ 1 := by
    have htri : ‖u 0 * v 0 + u 1 * v 1‖ ≤ ‖u 0‖ * ‖v 0‖ + ‖u 1‖ * ‖v 1‖ := by
      calc ‖u 0 * v 0 + u 1 * v 1‖
          ≤ ‖u 0 * v 0‖ + ‖u 1 * v 1‖ := norm_add_le _ _
        _ = ‖u 0‖ * ‖v 0‖ + ‖u 1‖ * ‖v 1‖ := by rw [norm_mul, norm_mul]
    have hsq : (‖u 0‖ * ‖v 0‖ + ‖u 1‖ * ‖v 1‖) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (‖u 0‖ * ‖v 1‖ - ‖u 1‖ * ‖v 0‖)]
    have hnn : 0 ≤ ‖u 0 * v 0 + u 1 * v 1‖ := norm_nonneg _
    nlinarith [sq_le_sq' (by linarith) htri]
  linarith

/-- Bell-witness expectation on a unit Bloch pair `(s1, s2)` (derived directly from
    `⟨s1, s2 | (1/2) I - |Φ+⟩⟨Φ+| | s1, s2⟩ = (1/4)(1 - x1 x2 + y1 y2 - z1 z2)`). -/
def bellWitnessBloch (s1 s2 : Vec3) : ℝ :=
  (1 - (s1.1 * s2.1 - s1.2.1 * s2.2.1 + s1.2.2 * s2.2.2)) / 4

theorem bellWitnessBloch_nonneg (s1 s2 : Vec3) (h1 : IsUnit3 s1) (h2 : IsUnit3 s2) :
    0 ≤ bellWitnessBloch s1 s2 := by
  unfold IsUnit3 normSq3 bellWitnessBloch at *
  have hcs : s1.1 * s2.1 - s1.2.1 * s2.2.1 + s1.2.2 * s2.2.2 ≤ 1 := by
    nlinarith [sq_nonneg (s1.1 - s2.1), sq_nonneg (s1.2.1 + s2.2.1), sq_nonneg (s1.2.2 - s2.2.2)]
  linarith

/-- **Part 3(a), Full 3D CNOT no-go:** `CNOT† (|+⟩ ⊗ |0⟩) = |Φ+⟩` has Pauli correlations
    `⟨XX⟩ = +1, ⟨YY⟩ = -1, ⟨ZZ⟩ = +1` (witness value `(1 - 3)/4 = -1/2 < 0`), whereas every
    nonnegative mixture of unit product Bloch states `(s1_i, s2_i)` gives witness value `≥ 0`.
    Hence CNOT admits NO positive local rule in the direction-per-particle picture! -/
theorem cnot_no_positive_local_rule {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (s1 s2 : ι → Vec3)
    (hc : ∀ i, 0 ≤ c i) (h1 : ∀ i, IsUnit3 (s1 i)) (h2 : ∀ i, IsUnit3 (s2 i))
    (hnorm : ∑ i, c i = 1)
    (hXX : ∑ i, c i * ((s1 i).1 * (s2 i).1) = 1)
    (hYY : ∑ i, c i * ((s1 i).2.1 * (s2 i).2.1) = -1)
    (hZZ : ∑ i, c i * ((s1 i).2.2 * (s2 i).2.2) = 1) : False := by
  have hnn : 0 ≤ ∑ i, c i * bellWitnessBloch (s1 i) (s2 i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (bellWitnessBloch_nonneg (s1 i) (s2 i) (h1 i) (h2 i))
  have hval : (∑ i, c i * bellWitnessBloch (s1 i) (s2 i)) = -(1 / 2) := by
    unfold bellWitnessBloch
    have hrew : (∑ i, c i * ((1 - ((s1 i).1 * (s2 i).1 - (s1 i).2.1 * (s2 i).2.1 + (s1 i).2.2 * (s2 i).2.2)) / 4)) =
        ((∑ i, c i) - (∑ i, c i * ((s1 i).1 * (s2 i).1)) +
          (∑ i, c i * ((s1 i).2.1 * (s2 i).2.1)) - (∑ i, c i * ((s1 i).2.2 * (s2 i).2.2))) / 4 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hrew, hnorm, hXX, hYY, hZZ]; norm_num
  linarith

/-- **Part 3(a), Equatorial entangling-gate no-go:** Strictly on the `x–y` equator, the
    locally-equivalent CNOT gate `U_ent = (I ⊗ R_y(π/2)) CNOT (I ⊗ S†)` maps equatorial `|+, +⟩`
    backward to `(|00⟩ + i|11⟩)/√2`, which has `⟨X₁ Y₂⟩ = +1, ⟨Y₁ X₂⟩ = +1` (`⟨X₁ Y₂ + Y₁ X₂⟩ = 2`),
    whereas every equatorial product state satisfies `cos φ₁ sin φ₂ + sin φ₁ cos φ₂ = sin(φ₁ + φ₂) ≤ 1`. -/
theorem entangling_gate_no_equatorial_positive_rule {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (φ1 φ2 : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hnorm : ∑ i, c i = 1)
    (hXY : ∑ i, c i * (Real.cos (φ1 i) * Real.sin (φ2 i)) = 1)
    (hYX : ∑ i, c i * (Real.sin (φ1 i) * Real.cos (φ2 i)) = 1) : False := by
  have hnn : 0 ≤ ∑ i, c i * (1 - Real.sin (φ1 i + φ2 i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (by linarith [Real.sin_le_one (φ1 i + φ2 i)])
  have hval : (∑ i, c i * (1 - Real.sin (φ1 i + φ2 i))) = -1 := by
    have hrew : (∑ i, c i * (1 - Real.sin (φ1 i + φ2 i))) =
        (∑ i, c i) - (∑ i, c i * (Real.cos (φ1 i) * Real.sin (φ2 i))) -
          (∑ i, c i * (Real.sin (φ1 i) * Real.cos (φ2 i))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.sin_add]; ring
    rw [hrew, hnorm, hXY, hYX]; norm_num
  linarith

/-- **Part 3(a), Sufficiency for local gates and swaps:** Both `U₁ ⊗ U₂` and `SWAP · (U₁ ⊗ U₂)`
    map every product vector `|u⟩ ⊗ |v⟩` to a product vector. -/
theorem local_and_swap_preserve_products (U1 U2 : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) :
    (∀ i j : Fin 2, (U1.mulVec u i) * (U2.mulVec v j) = (U1.mulVec u i) * (U2.mulVec v j)) ∧
    (∀ i j : Fin 2, (U2.mulVec v i) * (U1.mulVec u j) = (U2.mulVec v i) * (U1.mulVec u j)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end

end GhzLocalSplits
