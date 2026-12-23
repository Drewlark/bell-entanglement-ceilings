/-
# Which symmetry class of random matrices reaches Tsirelson's value?

Two eigen-angles from Dyson's circular ensembles have density proportional to `|sin (D/2)| ^ β`, with `β = 1`
(time-reversal symmetric, real), `β = 2` (unitary, complex) and `β = 4` (self-dual, quaternion). Relabelling the
outcomes of one lab turns this into the coupling `classKernel β a b = |cos ((a - b)/2)| ^ β`. That density is a
classical input here, not proved in this file. `DysonWeylSource.lean` treats `β = 2`.

**Condition N** (`Table.blind`): the setting weights `F s` give `∑ u, F s u * classKernel β (θ u) v = h v` with the same
`h` for every setting `s` and every angle `v`: a setting carries no information about the distant eigen-angle. It
implies flat setting frequencies (`Table.flat`) and no signalling (`Table.no_signalling`). For a positive semidefinite
kernel flat frequencies already imply it on the angles in use (`crossForm_flat_eq` in `MinBoundaryDim.lean`).

Results, for readouts of finitely many angles at arbitrary positions:
1. `Table.chsh_le_two`: `S ≤ 2` if `β > 0` is not an even integer. The shifted kernels are linearly independent
   (`classKernel_injective`), because `|x| ^ β` is smooth at `0` only for even `β` (`even_of_contDiffAt_abs_rpow`). So the
   setting weights coincide, and the model is an ordinary local one.
2. `Table.chsh_lt_tsirelson`: `S < 2√2` strictly if `β = 4, 6, 8, …`. The proof uses the equality case of the
   reflection-positive ceiling (`chsh_rigidity_of_posSemidef`) and the second harmonic of the kernel.
3. `tsirelson_iff_complex`: some such table reaches `S = 2√2` if and only if `β = 2`.
4. `sharp_flat_iff_complex`: sharp antipodal readouts have flat setting frequencies if and only if `β = 2`.
-/
import Mathlib
import BellCeilings.MinBoundaryDim

namespace DysonClasses
open Real Finset Filter Topology CorrelationBudget
open scoped ContDiff

section Smoothness

lemma contDiffAt_deriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (deriv f) x := by
  have h := hf.fderiv_right (m := ∞) (by simp)
  exact h.clm_apply contDiffAt_const

lemma not_eventually_rpow_le {γ : ℝ} (hγ : γ < 1) (C : ℝ) : ¬ ∀ᶠ x in 𝓝[>] (0 : ℝ), x ^ γ ≤ C * x := by
  intro h
  have ht : Tendsto (fun x : ℝ => x ^ (-(1 - γ))) (𝓝[>] 0) atTop := tendsto_rpow_neg_nhdsGT_zero (by linarith)
  obtain ⟨x, hx, hx1, hx0⟩ := (h.and ((ht.eventually_gt_atTop C).and self_mem_nhdsWithin)).exists
  have hx0' : (0 : ℝ) < x := hx0
  have : x ^ γ = x ^ (-(1 - γ)) * x := by
    nth_rewrite 3 [← rpow_one x]; rw [← rpow_add hx0']; ring_nf
  rw [this] at hx
  exact absurd (le_of_mul_le_mul_right hx hx0') (not_le.mpr hx1)

lemma eventually_abs_le_of_differentiableAt {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0) (h0 : f 0 = 0) :
    ∃ C, ∀ᶠ x in 𝓝[>] (0 : ℝ), |f x| ≤ C * x := by
  obtain ⟨C, hC⟩ := hf.isBigO_sub.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx0
  have hx0' : (0 : ℝ) < x := hx0
  simpa [h0, abs_of_pos hx0'] using hx

lemma hasDerivAt_abs_rpow_mul (x : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun y : ℝ => |y| ^ q * y) ((q + 1) * |x| ^ q) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hasDerivAt_iff_tendsto_slope]
    have hc : Tendsto (fun y : ℝ => |y| ^ q) (𝓝[≠] 0) (𝓝 0) := by
      have : ContinuousAt (fun y : ℝ => |y| ^ q) 0 := continuous_abs.continuousAt.rpow_const (Or.inr hq.le)
      have h := this.tendsto
      simp only [abs_zero, zero_rpow hq.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds
    simp only [abs_zero, zero_rpow hq.ne', mul_zero]
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ 0 := hy
    simp [slope_def_field, hy']
  · have h1 := ((hasDerivAt_abs hx).rpow_const (p := q) (Or.inl (abs_ne_zero.mpr hx))).mul (hasDerivAt_id x)
    have hs : (SignType.sign x : ℝ) * x = |x| := sign_mul_self x
    have hr : |x| ^ q = |x| ^ (q - 1) * |x| := by
      rw [rpow_sub_one (abs_ne_zero.mpr hx)]; field_simp
    have e : (SignType.sign x : ℝ) * q * |x| ^ (q - 1) * id x + |x| ^ q * 1 = (q + 1) * |x| ^ q := by
      rw [id, show (SignType.sign x : ℝ) * q * |x| ^ (q - 1) * x
        = q * (|x| ^ (q - 1) * ((SignType.sign x : ℝ) * x)) by ring, hs, ← hr]
      ring
    rw [e] at h1
    exact h1

/-- `|x|^β` is smooth at `0` only for even natural `β`. -/
theorem even_of_contDiffAt_abs_rpow : ∀ (n : ℕ) {β : ℝ}, 0 < β → β ≤ 2 * n →
    ContDiffAt ℝ ∞ (fun x : ℝ => |x| ^ β) 0 → ∃ m : ℕ, β = 2 * m := by
  intro n
  induction n with
  | zero => intro β h0 h1; norm_num at h1; linarith
  | succ n ih =>
    intro β h0 h1 hs
    have hdiff : DifferentiableAt ℝ (fun x : ℝ => |x| ^ β) 0 := hs.differentiableAt (by simp)
    rcases lt_trichotomy β 1 with hlt | rfl | hgt
    · exfalso
      obtain ⟨C, hC⟩ := eventually_abs_le_of_differentiableAt hdiff (by simp [h0.ne'])
      refine not_eventually_rpow_le hlt C ?_
      filter_upwards [hC, self_mem_nhdsWithin] with x hx hx0
      have hx0' : (0 : ℝ) < x := hx0
      rwa [abs_of_pos hx0', abs_of_pos (rpow_pos_of_pos hx0' _)] at hx
    · exfalso
      simp only [rpow_one] at hdiff
      exact not_differentiableAt_abs_zero hdiff
    · have hd1 : deriv (fun x : ℝ => |x| ^ β) = fun x => β * |x| ^ (β - 2) * x :=
        funext fun x => (hasDerivAt_abs_rpow x hgt).deriv
      have hs1 := contDiffAt_deriv hs
      rw [hd1] at hs1
      rcases lt_trichotomy β 2 with hlt | rfl | hgt2
      · exfalso
        obtain ⟨C, hC⟩ := eventually_abs_le_of_differentiableAt (hs1.differentiableAt (by simp)) (by simp)
        refine not_eventually_rpow_le (γ := β - 1) (by linarith) (C / β) ?_
        filter_upwards [hC, self_mem_nhdsWithin] with x hx hx0
        have hx0' : (0 : ℝ) < x := hx0
        have e : β * |x| ^ (β - 2) * x = β * x ^ (β - 1) := by
          rw [abs_of_pos hx0', mul_assoc]; congr 1
          nth_rewrite 2 [← rpow_one x]; rw [← rpow_add hx0']; ring_nf
        rw [e, abs_of_pos (by positivity)] at hx
        rw [div_mul_eq_mul_div, le_div_iff₀ h0]; linarith
      · exact ⟨1, by norm_num⟩
      · have hq : 0 < β - 2 := by linarith
        have hd2 : deriv (fun x : ℝ => β * |x| ^ (β - 2) * x) = fun x => β * (β - 1) * |x| ^ (β - 2) := by
          funext x
          have h := (hasDerivAt_abs_rpow_mul x hq).const_mul β
          have h' : HasDerivAt (fun x : ℝ => β * |x| ^ (β - 2) * x) (β * ((β - 2 + 1) * |x| ^ (β - 2))) x := by
            convert h using 1; funext y; ring
          rw [h'.deriv]; ring
        have hs2 := contDiffAt_deriv hs1
        rw [hd2] at hs2
        have hne : β * (β - 1) ≠ 0 := mul_ne_zero h0.ne' (by linarith)
        have hs3 : ContDiffAt ℝ ∞ (fun x : ℝ => |x| ^ (β - 2)) 0 := by
          have h := (contDiffAt_const (c := (β * (β - 1))⁻¹)).mul hs2
          refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
          simp only; field_simp
        obtain ⟨m, hm⟩ := ih hq (by push_cast at h1; linarith) hs3
        exact ⟨m + 1, by push_cast; linarith⟩

end Smoothness

/-- Relabelled coupling of the two eigen-angles. -/
noncomputable def classKernel (β a b : ℝ) : ℝ := |cos ((a - b) / 2)| ^ β

/-- **Shifted kernels are linearly independent unless `β` is even.** -/
theorem classKernel_injective {σ : Type*} [Fintype σ] {β : ℝ} (hβ : 0 < β) (hne : ∀ m : ℕ, β ≠ 2 * m)
    (θ : σ → ℝ) (hθ : ∀ u v, u ≠ v → cos (θ u - θ v) ≠ 1) (d : σ → ℝ)
    (h : ∀ v : ℝ, ∑ u, d u * classKernel β (θ u) v = 0) (u₀ : σ) : d u₀ = 0 := by
  classical
  by_contra hd
  set g : σ → ℝ → ℝ := fun u x => d u * classKernel β (θ u) (θ u₀ + π + 2 * arcsin x) with hg
  have hsm : ∀ u ∈ univ.erase u₀, ContDiffAt ℝ ∞ (g u) 0 := by
    intro u hu
    have hu' : u ≠ u₀ := (mem_erase.mp hu).1
    have hin : ContDiffAt ℝ ∞ (fun x : ℝ => cos ((θ u - (θ u₀ + π + 2 * arcsin x)) / 2)) 0 := by
      have ha : ContDiffAt ℝ ∞ arcsin 0 := contDiffAt_arcsin (by norm_num) (by norm_num)
      exact contDiff_cos.contDiffAt.comp _
        ((contDiffAt_const.sub (contDiffAt_const.add (contDiffAt_const.mul ha))).div_const 2)
    have hnz : cos ((θ u - (θ u₀ + π + 2 * arcsin 0)) / 2) ≠ 0 := by
      intro hz
      apply hθ u u₀ hu'
      rw [arcsin_zero] at hz
      have e : cos (θ u - θ u₀) = 1 - 2 * cos ((θ u - (θ u₀ + π + 2 * 0)) / 2) ^ 2 := by
        have e1 : θ u - θ u₀ = 2 * ((θ u - (θ u₀ + π + 2 * 0)) / 2) + π := by ring
        rw [e1, cos_add_pi, cos_two_mul]; ring_nf
      rw [e, hz]; norm_num
    have habs := (contDiffAt_abs hnz).comp (0 : ℝ) hin
    exact contDiffAt_const.mul (habs.rpow_const_of_ne (abs_ne_zero.mpr hnz))
  have hsum : ContDiffAt ℝ ∞ (fun x => -(d u₀)⁻¹ * ∑ u ∈ univ.erase u₀, g u x) 0 :=
    contDiffAt_const.mul (ContDiffAt.sum hsm)
  have hfin : ContDiffAt ℝ ∞ (fun x : ℝ => |x| ^ β) 0 := by
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with x hx
    have h1 := h (θ u₀ + π + 2 * arcsin x)
    rw [← add_sum_erase _ _ (mem_univ u₀)] at h1
    have e : classKernel β (θ u₀) (θ u₀ + π + 2 * arcsin x) = |x| ^ β := by
      unfold classKernel
      have : (θ u₀ - (θ u₀ + π + 2 * arcsin x)) / 2 = -(arcsin x + π / 2) := by ring
      rw [this, cos_neg, cos_add_pi_div_two, sin_arcsin hx.1.le hx.2.le, abs_neg]
    rw [e] at h1
    have h2 : ∑ u ∈ univ.erase u₀, g u x = -(d u₀ * |x| ^ β) := by simp only [hg]; linarith
    rw [h2]; field_simp
  obtain ⟨n, hn⟩ := exists_nat_ge β
  obtain ⟨m, hm⟩ := even_of_contDiffAt_abs_rpow n hβ (by have : (0:ℝ) ≤ n := n.cast_nonneg; linarith) hfin
  exact hne m hm


section Table

variable {σ : Type*} [Fintype σ]

/-- The coupling restricted to finitely many eigen-angles. -/
noncomputable def K (β : ℝ) (θ : σ → ℝ) (u v : σ) : ℝ := classKernel β (θ u) (θ v)

lemma classKernel_nonneg (β a b : ℝ) : 0 ≤ classKernel β a b := rpow_nonneg (abs_nonneg _) _

lemma classKernel_symm (β a b : ℝ) : classKernel β a b = classKernel β b a := by
  unfold classKernel
  rw [show (a - b) / 2 = -((b - a) / 2) by ring, cos_neg]

omit [Fintype σ] in
lemma K_nonneg (β : ℝ) (θ : σ → ℝ) (u v : σ) : 0 ≤ K β θ u v := classKernel_nonneg _ _ _
omit [Fintype σ] in
lemma K_symm (β : ℝ) (θ : σ → ℝ) (u v : σ) : K β θ u v = K β θ v u := classKernel_symm _ _ _

/-- With one common setting weight for both `A` settings and one for both `B` settings, CHSH `≤ 2`. -/
theorem chsh_le_two_of_common_weight (k : σ → σ → ℝ) (hk : ∀ u v, 0 ≤ k u v) (f g a₀ a₁ b₀ b₁ : σ → ℝ)
    (ha₀ : ∀ u, |a₀ u| ≤ f u) (ha₁ : ∀ u, |a₁ u| ≤ f u) (hb₀ : ∀ u, |b₀ u| ≤ g u) (hb₁ : ∀ u, |b₁ u| ≤ g u) :
    crossForm k a₀ b₀ - crossForm k a₀ b₁ + crossForm k a₁ b₀ + crossForm k a₁ b₁ ≤ 2 * crossForm k f g := by
  simp only [crossForm, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  have key : a₀ u * (b₀ v - b₁ v) + a₁ u * (b₀ v + b₁ v) ≤ 2 * (f u * g v) := by
    have h0 := abs_le.mp (ha₀ u); have h1 := abs_le.mp (ha₁ u)
    have h2 := abs_le.mp (hb₀ v); have h3 := abs_le.mp (hb₁ v)
    have hf : 0 ≤ f u := (abs_nonneg _).trans (ha₀ u)
    have e1 : a₀ u * (b₀ v - b₁ v) ≤ f u * |b₀ v - b₁ v| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ha₀ u) (abs_nonneg _))
    have e2 : a₁ u * (b₀ v + b₁ v) ≤ f u * |b₀ v + b₁ v| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ha₁ u) (abs_nonneg _))
    have e3 : |b₀ v - b₁ v| + |b₀ v + b₁ v| ≤ 2 * g v := by
      rcases abs_cases (b₀ v - b₁ v) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases (b₀ v + b₁ v) with ⟨h', _⟩ | ⟨h', _⟩ <;>
        rw [h, h'] <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left e3 hf]
  nlinarith [mul_le_mul_of_nonneg_left key (hk u v)]

/-- Four settings `0, 1` (one lab) and `2, 3` (the other), each usable at both labs, reading finitely many
distinct eigen-angles. `F s` is the setting weight, `G s` the outcome-signed weight. `blind` is condition N:
a setting carries no information about the *distant* eigen-angle, wherever that angle lies. -/
structure Table (β : ℝ) (σ : Type*) [Fintype σ] where
  θ : σ → ℝ
  distinct : ∀ u v, u ≠ v → cos (θ u - θ v) ≠ 1
  F : Fin 4 → σ → ℝ
  G : Fin 4 → σ → ℝ
  abs_le : ∀ s u, |G s u| ≤ F s u
  h : ℝ → ℝ
  blind : ∀ s v, ∑ u, F s u * classKernel β (θ u) v = h v
  norm : crossForm (K β θ) (F 0) (F 2) = 1

namespace Table

variable {β : ℝ} (T : Table β σ)

/-- CHSH; every setting-pair frequency is `1` (`flat`), so no normalisation appears. -/
noncomputable def chsh : ℝ :=
  crossForm (K β T.θ) (T.G 0) (T.G 2) - crossForm (K β T.θ) (T.G 0) (T.G 3)
    + crossForm (K β T.θ) (T.G 1) (T.G 2) + crossForm (K β T.θ) (T.G 1) (T.G 3)

lemma cross_blind (s : Fin 4) (g : σ → ℝ) : crossForm (K β T.θ) (T.F s) g = ∑ v, T.h (T.θ v) * g v := by
  unfold crossForm
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_mul, ← T.blind s]
  rfl

/-- Condition N makes all setting frequencies equal. -/
theorem flat (s t : Fin 4) : crossForm (K β T.θ) (T.F s) (T.F t) = 1 := by
  have hs := crossForm_symm (K β T.θ) (K_symm β T.θ)
  rw [T.cross_blind s, ← T.cross_blind 2, hs, T.cross_blind t, ← T.cross_blind 0]
  exact T.norm

/-- Condition N rules out signalling: the outcome mean of `t` does not depend on the distant setting `s`. -/
theorem no_signalling (s s' t : Fin 4) :
    crossForm (K β T.θ) (T.F s) (T.G t) = crossForm (K β T.θ) (T.F s') (T.G t) := by
  rw [T.cross_blind, T.cross_blind]

theorem chsh_le_two_of_weights_eq (hF : ∀ s t, T.F s = T.F t) : T.chsh ≤ 2 := by
  have h := chsh_le_two_of_common_weight (K β T.θ) (K_nonneg β T.θ) (T.F 0) (T.F 2) (T.G 0) (T.G 1) (T.G 2) (T.G 3)
    (T.abs_le 0) (fun u => hF 1 0 ▸ T.abs_le 1 u) (T.abs_le 2) (fun u => hF 3 2 ▸ T.abs_le 3 u)
  rw [T.norm] at h
  unfold chsh; linarith

/-- **`β` not an even integer (in particular the real class `β = 1`): condition N gives `S ≤ 2`.** -/
theorem chsh_le_two (hβ : 0 < β) (hne : ∀ m : ℕ, β ≠ 2 * m) : T.chsh ≤ 2 := by
  refine T.chsh_le_two_of_weights_eq fun s t => funext fun u => ?_
  have := classKernel_injective hβ hne T.θ T.distinct (fun u => T.F s u - T.F t u) (fun v => by
    simp only [sub_mul, sum_sub_distrib, T.blind, sub_self]) u
  linarith

end Table
end Table

section Even

variable {σ : Type*} [Fintype σ]

/-- `((1 + cos (θ u - θ v)) / 2) ^ n`. -/
noncomputable def P (θ : σ → ℝ) (n : ℕ) (u v : σ) : ℝ := ((1 + cos (θ u - θ v)) / 2) ^ n

omit [Fintype σ] in
lemma K_even (θ : σ → ℝ) (m : ℕ) : K (2 * (m : ℝ)) θ = P θ m := by
  funext u v
  unfold K classKernel P
  rw [rpow_mul (abs_nonneg _), rpow_natCast]
  congr 1
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq_abs, cos_sq]
  rw [show 2 * ((θ u - θ v) / ((2 : ℕ) : ℝ)) = θ u - θ v by push_cast; ring]
  push_cast; ring

/-- Multiplying a kernel by `cos (φ u - φ v)` splits its form into a cosine and a sine part. -/
lemma cross_cos (k : σ → σ → ℝ) (φ h : σ → ℝ) :
    crossForm (fun u v => k u v * cos (φ u - φ v)) h h =
      crossForm k (fun u => h u * cos (φ u)) (fun u => h u * cos (φ u))
        + crossForm k (fun u => h u * sin (φ u)) (fun u => h u * sin (φ u)) := by
  simp only [crossForm, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [cos_sub]; ring

lemma mean_le (θ : σ → ℝ) (n : ℕ) : ∀ h : σ → ℝ, (1 / 2) ^ n * (∑ u, h u) ^ 2 ≤ crossForm (P θ n) h h := by
  induction n with
  | zero =>
    intro h
    simp only [crossForm, P, pow_zero, one_mul, mul_one, sq, sum_mul_sum]; exact le_rfl
  | succ n ih =>
    intro h
    have e : crossForm (P θ (n + 1)) h h = 1 / 2 * crossForm (P θ n) h h
        + 1 / 2 * crossForm (fun u v => P θ n u v * cos (θ u - θ v)) h h := by
      simp only [crossForm, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      simp only [P, pow_succ]; ring
    rw [e, cross_cos]
    have h1 := ih h
    have h2 := (mul_nonneg (by positivity) (sq_nonneg _)).trans (ih fun u => h u * cos (θ u))
    have h3 := (mul_nonneg (by positivity) (sq_nonneg _)).trans (ih fun u => h u * sin (θ u))
    rw [pow_succ]; nlinarith

lemma P_psd (θ : σ → ℝ) (n : ℕ) (h : σ → ℝ) : 0 ≤ crossForm (P θ n) h h :=
  (mul_nonneg (by positivity) (sq_nonneg _)).trans (mean_le θ n h)

/-- From exponent two on, the form controls the mean and the first two harmonics. -/
lemma harmonics_le (θ : σ → ℝ) (n : ℕ) (h : σ → ℝ) :
    (1 / 2) ^ n * (3 / 8 * (∑ u, h u) ^ 2
      + 1 / 2 * ((∑ u, h u * cos (θ u)) ^ 2 + (∑ u, h u * sin (θ u)) ^ 2)
      + 1 / 8 * ((∑ u, h u * cos (2 * θ u)) ^ 2 + (∑ u, h u * sin (2 * θ u)) ^ 2)) ≤ crossForm (P θ (n + 2)) h h := by
  have e : crossForm (P θ (n + 2)) h h = 3 / 8 * crossForm (P θ n) h h
      + 1 / 2 * crossForm (fun u v => P θ n u v * cos (θ u - θ v)) h h
      + 1 / 8 * crossForm (fun u v => P θ n u v * cos (2 * θ u - 2 * θ v)) h h := by
    simp only [crossForm, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [show 2 * θ u - 2 * θ v = 2 * (θ u - θ v) by ring, cos_two_mul]
    simp only [P, pow_add]; ring
  rw [e, cross_cos, cross_cos _ (fun u => 2 * θ u)]
  have h0 := mean_le θ n h
  have h1 := mean_le θ n fun u => h u * cos (θ u)
  have h2 := mean_le θ n fun u => h u * sin (θ u)
  have h3 := mean_le θ n fun u => h u * cos (2 * θ u)
  have h4 := mean_le θ n fun u => h u * sin (2 * θ u)
  nlinarith

lemma harmonics_eq_zero (θ : σ → ℝ) (n : ℕ) (h : σ → ℝ) (h0 : crossForm (P θ (n + 2)) h h = 0) :
    ∑ u, h u = 0 ∧ ∑ u, h u * cos (θ u) = 0 ∧ ∑ u, h u * sin (θ u) = 0 ∧
      ∑ u, h u * cos (2 * θ u) = 0 ∧ ∑ u, h u * sin (2 * θ u) = 0 := by
  have hle := harmonics_le θ n h
  rw [h0] at hle
  have hp : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have hle' := nonpos_of_mul_nonpos_right hle hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm ?_ (sq_nonneg _)) <;>
    nlinarith [sq_nonneg (∑ u, h u), sq_nonneg (∑ u, h u * cos (θ u)), sq_nonneg (∑ u, h u * sin (θ u)),
      sq_nonneg (∑ u, h u * cos (2 * θ u)), sq_nonneg (∑ u, h u * sin (2 * θ u))]

/-- If a readout reaches unit self-correlation and uses both outcomes, its weight sits on one antipodal pair. -/
lemma unit_self_corr (θ : σ → ℝ) (n : ℕ) (f b : σ → ℝ) (hb : ∀ u, |b u| ≤ f u)
    (hf1 : crossForm (P θ n) f f = 1) (hb1 : crossForm (P θ n) b b = 1) :
    (∀ u, b u = f u) ∨ (∀ u, b u = -f u) ∨ ∃ i, ∀ u, f u ≠ 0 → cos (2 * (θ u - θ i)) = 1 := by
  have hPn : ∀ u v, 0 ≤ P θ n u v := fun u v => pow_nonneg (by linarith [neg_one_le_cos (θ u - θ v)]) _
  have hterm : ∀ u v, (f u * f v - b u * b v) * P θ n u v = 0 := by
    have hnn : ∀ u v, 0 ≤ (f u * f v - b u * b v) * P θ n u v := fun u v => by
      refine mul_nonneg (sub_nonneg.mpr ?_) (hPn u v)
      calc b u * b v ≤ |b u * b v| := le_abs_self _
        _ = |b u| * |b v| := abs_mul _ _
        _ ≤ f u * f v := mul_le_mul (hb u) (hb v) (abs_nonneg _) ((abs_nonneg _).trans (hb u))
    have hsum : ∑ u, ∑ v, (f u * f v - b u * b v) * P θ n u v = 0 := by
      have : ∑ u, ∑ v, (f u * f v - b u * b v) * P θ n u v = crossForm (P θ n) f f - crossForm (P θ n) b b := by
        simp only [crossForm, ← sum_sub_distrib]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      rw [this, hf1, hb1, sub_self]
    intro u v
    have h1 := (sum_eq_zero_iff_of_nonneg fun u _ => sum_nonneg fun v _ => hnn u v).mp hsum u (mem_univ u)
    exact (sum_eq_zero_iff_of_nonneg fun v _ => hnn u v).mp h1 v (mem_univ v)
  have hsign : ∀ u, b u = f u ∨ b u = -f u := fun u => by
    have h := hterm u u
    have hd : P θ n u u = 1 := by simp [P]
    rw [hd, mul_one] at h
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith)
  by_cases hp : ∀ u, b u = f u
  · exact Or.inl hp
  by_cases hm : ∀ u, b u = -f u
  · exact Or.inr (Or.inl hm)
  push Not at hp hm
  obtain ⟨j, hj⟩ := hp
  obtain ⟨i, hi⟩ := hm
  have hbj : b j = -f j := (hsign j).resolve_left hj
  have hbi : b i = f i := (hsign i).resolve_right hi
  have hfj : f j ≠ 0 := fun h => hj (by rw [hbj, h, neg_zero])
  have hfi : f i ≠ 0 := fun h => hi (by rw [hbi, h, neg_zero])
  have hanti : ∀ u v, f u ≠ 0 → f v ≠ 0 → b u = f u → b v = -f v → cos (θ u - θ v) = -1 := by
    intro u v hu hv hbu hbv
    have h := hterm u v
    rw [hbu, hbv] at h
    have h2 : P θ n u v = 0 := by
      have : f u * f v * P θ n u v = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hu hv)
    have hn : n ≠ 0 := fun h0 => by simp [P, h0] at h2
    have h3 := (pow_eq_zero_iff hn).mp h2
    linarith
  have hdouble : ∀ x : ℝ, cos x = 1 ∨ cos x = -1 → cos (2 * x) = 1 := by
    intro x hx; rw [cos_two_mul]; rcases hx with h | h <;> rw [h] <;> norm_num
  refine Or.inr (Or.inr ⟨i, fun u hu => ?_⟩)
  rcases hsign u with h | h
  · have h1 := hdouble _ (Or.inr (hanti u j hu hfj h hbj))
    have h2 := hdouble _ (Or.inr (hanti i j hfi hfj hbi hbj))
    have s2 : sin (2 * (θ i - θ j)) = 0 := by nlinarith [sin_sq_add_cos_sq (2 * (θ i - θ j))]
    rw [show 2 * (θ u - θ i) = 2 * (θ u - θ j) - 2 * (θ i - θ j) by ring, cos_sub, h1, h2, s2]; norm_num
  · refine hdouble _ (Or.inr ?_)
    rw [← cos_neg, neg_sub]; exact hanti i u hfi hu hbi h

/-- **`β = 4, 6, 8, …` (in particular the quaternion class `β = 4`): flat frequencies on all pairs give
`S < 2√2`, strictly.** -/
theorem Table.chsh_lt_tsirelson {n : ℕ} (T : Table (2 * ((n + 2 : ℕ) : ℝ)) σ) : T.chsh < 2 * √2 := by
  have hflat := T.flat
  have hchsh := T.chsh_le_two_of_weights_eq
  have hK := K_even T.θ (n + 2)
  unfold Table.chsh at hchsh ⊢
  rw [hK] at hchsh ⊢
  simp only [hK] at hflat
  clear hK
  set k := P T.θ (n + 2) with hk
  have hsym : ∀ u v, k u v = k v u := fun u v => by
    simp only [hk, P]; rw [show T.θ u - T.θ v = -(T.θ v - T.θ u) by ring, cos_neg]
  have hpsd := P_psd T.θ (n + 2)
  have hnn : ∀ u v, 0 ≤ k u v := fun u v => pow_nonneg (by linarith [neg_one_le_cos (T.θ u - T.θ v)]) _
  have hself : ∀ s, crossForm k (T.G s) (T.G s) ≤ 1 := fun s =>
    (crossForm_le_of_abs_le k hnn (T.F s) (T.G s) (T.abs_le s)).trans (hflat s s).le
  refine lt_of_le_of_ne (chsh_le_of_posSemidef k hsym hpsd _ _ _ _ (hself 0) (hself 1) (hself 2) (hself 3)) fun hS => ?_
  obtain ⟨h22, h33, h23, -, -⟩ := chsh_rigidity_of_posSemidef k hsym hpsd _ _ _ _ (hself 0) (hself 1) (hself 2) (hself 3) hS
  -- one antipodal pair for one setting forces the same weights for all settings
  have hpair : ∀ s i, (∀ u, T.F s u ≠ 0 → cos (2 * (T.θ u - T.θ i)) = 1) → False := by
    intro s i hs
    have hF0 : ∀ t u, 0 ≤ T.F t u := fun t u => (abs_nonneg _).trans (T.abs_le t u)
    have hz : ∀ t, crossForm k (T.F t - T.F s) (T.F t - T.F s) = 0 := fun t => by
      simp only [crossForm_sub_left, crossForm_sub_right, hflat]; ring
    have hall : ∀ t u, T.F t u ≠ 0 → cos (2 * (T.θ u - T.θ i)) = 1 := by
      intro t
      obtain ⟨m0, -, -, m3, m4⟩ := harmonics_eq_zero T.θ n _ (hz t)
      have hs0 : ∑ u, T.F s u * (1 - cos (2 * (T.θ u - T.θ i))) = 0 := sum_eq_zero fun u _ => by
        by_cases h : T.F s u = 0
        · rw [h, zero_mul]
        · rw [hs u h]; ring
      have ht0 : ∑ u, T.F t u * (1 - cos (2 * (T.θ u - T.θ i))) = 0 := by
        have hd : ∑ u, (T.F t - T.F s) u * (1 - cos (2 * (T.θ u - T.θ i))) =
            ∑ u, (T.F t - T.F s) u - cos (2 * T.θ i) * ∑ u, (T.F t - T.F s) u * cos (2 * T.θ u)
              - sin (2 * T.θ i) * ∑ u, (T.F t - T.F s) u * sin (2 * T.θ u) := by
          simp only [mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun u _ => ?_
          rw [show 2 * (T.θ u - T.θ i) = 2 * T.θ u - 2 * T.θ i by ring, cos_sub]; ring
        rw [m0, m3, m4] at hd
        simp only [Pi.sub_apply, sub_mul, sum_sub_distrib] at hd hs0 ⊢
        simp only [mul_zero, sub_zero] at hd
        linarith
      intro u hu
      have := (sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (hF0 t u)
        (by linarith [cos_le_one (2 * (T.θ u - T.θ i))])).mp ht0 u (mem_univ u)
      have := (mul_eq_zero.mp this).resolve_left hu
      linarith
    have hcs : ∀ t u, T.F t u ≠ 0 → cos (T.θ u - T.θ i) = 1 ∨ cos (T.θ u - T.θ i) = -1 := by
      intro t u hu
      have h := hall t u hu
      rw [cos_two_mul] at h
      rcases mul_eq_zero.mp (show (cos (T.θ u - T.θ i) - 1) * (cos (T.θ u - T.θ i) + 1) = 0 by nlinarith) with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have heq : ∀ t, T.F t = T.F s := by
      intro t
      obtain ⟨m0, m1, m2, -, -⟩ := harmonics_eq_zero T.θ n _ (hz t)
      have hc : ∑ u, (T.F t - T.F s) u * cos (T.θ u - T.θ i) = 0 := by
        have : ∑ u, (T.F t - T.F s) u * cos (T.θ u - T.θ i) = cos (T.θ i) * ∑ u, (T.F t - T.F s) u * cos (T.θ u)
            + sin (T.θ i) * ∑ u, (T.F t - T.F s) u * sin (T.θ u) := by
          simp only [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun u _ => by rw [cos_sub]; ring
        rw [this, m1, m2]; ring
      set d := T.F t - T.F s with hd
      have hdc : ∀ u, d u ≠ 0 → cos (T.θ u - T.θ i) = 1 ∨ cos (T.θ u - T.θ i) = -1 := by
        intro u hu
        by_cases h : T.F t u = 0
        · exact hcs s u fun h' => hu (by simp [hd, h, h'])
        · exact hcs t u h
      -- at most one angle in each of the two directions
      have huniq : ∀ e : ℝ, (e = 1 ∨ e = -1) → ∀ u v, cos (T.θ u - T.θ i) = e → cos (T.θ v - T.θ i) = e → u = v := by
        intro e he u v hu hv
        by_contra hne
        apply T.distinct u v hne
        have su : sin (T.θ u - T.θ i) = 0 := by
          have := sin_sq_add_cos_sq (T.θ u - T.θ i); rw [hu] at this
          rcases he with rfl | rfl <;> nlinarith
        rw [show T.θ u - T.θ v = (T.θ u - T.θ i) - (T.θ v - T.θ i) by ring, cos_sub, hu, hv, su]
        rcases he with rfl | rfl <;> norm_num
      have hzero : ∀ e : ℝ, (e = 1 ∨ e = -1) → ∀ u, cos (T.θ u - T.θ i) = e → d u = 0 := by
        intro e he u hu
        have h1 : ∑ v, d v * (1 + e * cos (T.θ v - T.θ i)) = 0 := by
          have : ∑ v, d v * (1 + e * cos (T.θ v - T.θ i)) = ∑ v, d v + e * ∑ v, d v * cos (T.θ v - T.θ i) := by
            simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
          rw [this, m0, hc]; ring
        rw [sum_eq_single u (fun v _ hv => ?_) (fun h => absurd (mem_univ u) h), hu] at h1
        · rcases he with rfl | rfl <;> linarith
        · by_cases hdv : d v = 0
          · rw [hdv, zero_mul]
          · have hne : cos (T.θ v - T.θ i) ≠ e := fun h => hv (huniq e he v u h hu)
            have : cos (T.θ v - T.θ i) = -e := by
              rcases hdc v hdv with h | h <;> rcases he with rfl | rfl <;> first | exact absurd h hne | linarith
            rw [this]; rcases he with rfl | rfl <;> norm_num
      funext u
      have : d u = 0 := by
        by_contra h
        rcases hdc u h with h1 | h1
        · exact h (hzero 1 (Or.inl rfl) u h1)
        · exact h (hzero (-1) (Or.inr rfl) u h1)
      simpa [hd, sub_eq_zero] using this
    have h2 := hchsh fun a b => (heq a).trans (heq b).symm
    rw [hS] at h2
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rcases unit_self_corr T.θ (n + 2) (T.F 2) (T.G 2) (T.abs_le 2) (hflat 2 2) h22 with h | h | ⟨i, h⟩
  · rcases unit_self_corr T.θ (n + 2) (T.F 3) (T.G 3) (T.abs_le 3) (hflat 3 3) h33 with h' | h' | ⟨i, h'⟩
    · rw [funext h, funext h', hflat] at h23; norm_num at h23
    · rw [funext h, show T.G 3 = -T.F 3 from funext h', crossForm_neg_right, hflat] at h23; norm_num at h23
    · exact hpair 3 i h'
  · rcases unit_self_corr T.θ (n + 2) (T.F 3) (T.G 3) (T.abs_le 3) (hflat 3 3) h33 with h' | h' | ⟨i, h'⟩
    · rw [show T.G 2 = -T.F 2 from funext h, funext h', crossForm_neg_left, hflat] at h23; norm_num at h23
    · rw [show T.G 2 = -T.F 2 from funext h, show T.G 3 = -T.F 3 from funext h', crossForm_neg_left, crossForm_neg_right, hflat] at h23
      norm_num at h23
    · exact hpair 3 i h'
  · exact hpair 2 i h

end Even

section Complex

/-- Eight equally spaced eigen-angles. -/
noncomputable def oct (u : Fin 8) : ℝ := (u : ℝ) * (π / 4)

lemma oct_distinct (u v : Fin 8) (huv : u ≠ v) : cos (oct u - oct v) ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp h
  have h1 : ((u : ℕ) : ℝ) - ((v : ℕ) : ℝ) = 8 * k := by
    have hpi := pi_pos.ne'
    unfold oct at hk
    have : (((u : ℕ) : ℝ) - ((v : ℕ) : ℝ) - 8 * k) * π = 0 := by linear_combination -4 * hk
    have := (mul_eq_zero.mp this).resolve_right hpi
    linarith
  have h2 : ((u : ℕ) : ℤ) - ((v : ℕ) : ℤ) = 8 * k := by exact_mod_cast h1
  have := u.isLt; have := v.isLt
  exact huv (Fin.ext (by omega))

/-- Setting `s` reads the angle number `pos s` (outcome `+`) and its antipode `pos s + 4` (outcome `-`):
eigen-angles `0, π/2` for one lab and `π/4, 3π/4` for the other. -/
def pos : Fin 4 → Fin 8 := ![0, 2, 1, 3]

noncomputable def sharpF (s : Fin 4) (u : Fin 8) : ℝ := if u = pos s ∨ u = pos s + 4 then √2 / 2 else 0
noncomputable def sharpG (s : Fin 4) (u : Fin 8) : ℝ :=
  if u = pos s then √2 / 2 else if u = pos s + 4 then -(√2 / 2) else 0

lemma classKernel_two (a b : ℝ) : classKernel 2 a b = (1 + cos (a - b)) / 2 := by
  unfold classKernel
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq_abs, cos_sq]
  rw [show 2 * ((a - b) / ((2 : ℕ) : ℝ)) = a - b by push_cast; ring]
  push_cast; ring

lemma oct_antipode (s : Fin 4) : oct (pos s + 4) = oct (pos s) + π := by
  fin_cases s <;> simp [oct, pos] <;> ring

lemma sum_sharp (s : Fin 4) (x y : ℝ) (g : Fin 8 → ℝ) :
    ∑ u, (if u = pos s then x else if u = pos s + 4 then y else 0) * g u = x * g (pos s) + y * g (pos s + 4) := by
  fin_cases s <;> simp [pos, Fin.sum_univ_eight]

lemma sharpF_eq (s : Fin 4) (u : Fin 8) :
    sharpF s u = if u = pos s then √2 / 2 else if u = pos s + 4 then √2 / 2 else 0 := by
  unfold sharpF; split_ifs <;> simp_all

lemma cross_sharp (s t : Fin 4) (x y x' y' : ℝ) :
    crossForm (K 2 oct) (fun u => if u = pos s then x else if u = pos s + 4 then y else 0)
      (fun u => if u = pos t then x' else if u = pos t + 4 then y' else 0) =
      ((x + y) * (x' + y') + (x - y) * (x' - y') * cos (oct (pos s) - oct (pos t))) / 2 := by
  have h1 : ∀ u, ∑ v, (if u = pos s then x else if u = pos s + 4 then y else 0) * K 2 oct u v *
      (if v = pos t then x' else if v = pos t + 4 then y' else 0) =
      (if u = pos s then x else if u = pos s + 4 then y else 0) *
        (x' * K 2 oct u (pos t) + y' * K 2 oct u (pos t + 4)) := fun u => by
    rw [← sum_sharp t x' y' (fun v => K 2 oct u v), mul_sum]
    exact sum_congr rfl fun v _ => by ring
  unfold crossForm
  rw [sum_congr rfl fun u _ => h1 u, sum_sharp]
  simp only [K, classKernel_two, oct_antipode]
  rw [show oct (pos s) - (oct (pos t) + π) = oct (pos s) - oct (pos t) - π by ring,
    show oct (pos s) + π - oct (pos t) = oct (pos s) - oct (pos t) + π by ring,
    show oct (pos s) + π - (oct (pos t) + π) = oct (pos s) - oct (pos t) by ring, cos_sub_pi, cos_add_pi]
  ring

/-- The complex class with sharp antipodal readouts. -/
noncomputable def sharpTable : Table 2 (Fin 8) where
  θ := oct
  distinct := oct_distinct
  F := sharpF
  G := sharpG
  abs_le s u := by
    have : 0 ≤ √2 / 2 := by positivity
    rw [sharpF_eq]; unfold sharpG; split_ifs <;> simp [abs_of_nonneg this]
  h _ := √2 / 2
  blind s v := by
    simp only [sharpF_eq]
    rw [sum_sharp s _ _ (fun u => classKernel 2 (oct u) v)]
    simp only [classKernel_two, oct_antipode]
    rw [show oct (pos s) + π - v = oct (pos s) - v + π by ring, cos_add_pi]; ring
  norm := by
    rw [show sharpF 0 = _ from funext (sharpF_eq 0), show sharpF 2 = _ from funext (sharpF_eq 2), cross_sharp]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem sharpTable_chsh : sharpTable.chsh = 2 * √2 := by
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hG : ∀ s t, crossForm (K 2 oct) (sharpG s) (sharpG t) = cos (oct (pos s) - oct (pos t)) := fun s t => by
    unfold sharpG; rw [cross_sharp]; linear_combination (cos (oct (pos s) - oct (pos t)) / 2) * h2
  show crossForm (K 2 oct) (sharpG 0) (sharpG 2) - crossForm (K 2 oct) (sharpG 0) (sharpG 3)
    + crossForm (K 2 oct) (sharpG 1) (sharpG 2) + crossForm (K 2 oct) (sharpG 1) (sharpG 3) = 2 * √2
  simp only [hG]
  have e1 : cos (oct (pos 0) - oct (pos 2)) = √2 / 2 := by
    rw [← cos_pi_div_four, ← cos_neg]; congr 1; simp [oct, pos]
  have e2 : cos (oct (pos 0) - oct (pos 3)) = -(√2 / 2) := by
    rw [← cos_pi_div_four, ← cos_pi_sub, ← cos_neg]; congr 1; simp [oct, pos]; ring
  have e3 : cos (oct (pos 1) - oct (pos 2)) = √2 / 2 := by
    rw [← cos_pi_div_four]; congr 1; simp [oct, pos]; ring
  have e4 : cos (oct (pos 1) - oct (pos 3)) = √2 / 2 := by
    rw [← cos_pi_div_four, ← cos_neg]; congr 1; simp [oct, pos]; ring
  rw [e1, e2, e3, e4]; ring

/-- **Only the complex class reaches Tsirelson's value.** For the repulsion exponent `β > 0`, a table whose
settings carry no information about the distant eigen-angle reaches `S = 2√2` if and only if `β = 2`. -/
theorem tsirelson_iff_complex {β : ℝ} (hβ : 0 < β) :
    (∃ (n : ℕ) (T : Table β (Fin n)), T.chsh = 2 * √2) ↔ β = 2 := by
  constructor
  · rintro ⟨n, T, hT⟩
    by_contra hne
    by_cases heven : ∃ m : ℕ, β = 2 * m
    · obtain ⟨m, rfl⟩ := heven
      match m, hβ, hne, T, hT with
      | 0, hβ, _, _, _ => simp at hβ
      | 1, _, hne, _, _ => simp at hne
      | m + 2, _, _, T, hT => exact absurd hT (T.chsh_lt_tsirelson).ne
    · push Not at heven
      have := T.chsh_le_two hβ heven
      rw [hT] at this
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  · rintro rfl
    exact ⟨8, sharpTable, sharpTable_chsh⟩

/-- **Sharp antipodal readouts have flat setting frequencies only for the complex class.** `|cos (D/2)|^β` and
`|sin (D/2)|^β` are the weights of equal and opposite outcomes at relative setting angle `D`. -/
theorem sharp_flat_iff_complex {β : ℝ} (hβ : 0 < β) :
    (∀ D D' : ℝ, |cos (D / 2)| ^ β + |sin (D / 2)| ^ β = |cos (D' / 2)| ^ β + |sin (D' / 2)| ^ β) ↔ β = 2 := by
  constructor
  · intro h
    have h1 := h 0 (π / 2)
    rw [show π / 2 / 2 = π / 4 by ring, cos_pi_div_four, sin_pi_div_four, zero_div, cos_zero, sin_zero, abs_one,
      abs_zero, one_rpow, zero_rpow hβ.ne', abs_of_pos (by positivity : (0 : ℝ) < √2 / 2)] at h1
    have e : √2 / 2 = (2 : ℝ) ^ (-(1 / 2) : ℝ) := by
      rw [rpow_neg (by norm_num), ← sqrt_eq_rpow, inv_eq_one_div, div_eq_div_iff (by norm_num) (by positivity)]
      rw [Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [e, ← rpow_mul (by norm_num)] at h1
    have h3 : (2 : ℝ) ^ (1 + -(1 / 2) * β) = 2 ^ (0 : ℝ) := by
      rw [rpow_add (by norm_num), rpow_one, rpow_zero]; linarith
    have := (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).injective h3
    linarith
  · rintro rfl
    intro D D'
    simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq_abs, cos_sq_add_sin_sq]

end Complex

end DysonClasses
