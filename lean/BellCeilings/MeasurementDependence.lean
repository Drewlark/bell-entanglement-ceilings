/-
Copyright (c) 2026. Released under the MIT license.

# CHSH under measurement dependence: the distance form

`SuperdeterministicPrice` bounds how much information the hidden variable must carry about the settings. This module
bounds how far the hidden variable may shift the setting frequencies. With `P(w, (x, y))` the joint law of the hidden
value and the settings, and `chshValue` the CHSH value for uniform settings:

* **Rarest pair** (`chsh_le_min_pair`): every local deterministic strategy loses at one or more setting pairs, so
  `S ≤ 4 - 8 ∑_w min_{x,y} P(w, (x, y))`. If every pair keeps probability at least `l` given each hidden value,
  `S ≤ 4 - 8 l` (`chsh_le_mdl`). At `S = 2√2` this needs `l ≤ (2 - √2)/4 ≈ 0.146`, the threshold for the
  measurement-dependent locality model of Pütz, Rosset, Barnea, Liang and Gisin (arXiv:1407.5634).
* **One setting** (`chsh_le_one_sided`): if `y` is uniform and independent of `(w, x)`,
  `S ≤ 2 + 2 ∑_w |P(w, x = 0) - P(w, x = 1)|`, twice the total-variation distance between the hidden variable's laws
  under the two values of `x`. A CHSH value `S` needs that distance to be at least `(S - 2)/2`: `0.414` at Tsirelson.
* **Both settings, independent given `w`** (`chsh_le_product`): with setting biases `βₓ(w)`, `β_y(w)`,
  `S ≤ 2 + 2 E_w [|βₓ| + |β_y| - |βₓ||β_y|]`.

Each bound is attained by choosing, at each hidden value, the strategy that loses only at the rarest pair.
-/
import BellCeilings.SuperdeterministicPrice
import BellCeilings.ComplicatedSettings

namespace CorrelationBudget

open Real Finset

section MeasurementDependence

variable {β : Type*} [Fintype β]

/-- The weight of the rarest setting pair at hidden value `w`. -/
noncomputable def minPair (P : β × (Fin 2 × Fin 2) → ℝ) (w : β) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun z => P (w, z))

/-- **Rarest-pair bound**: `S ≤ 4 - 8 ∑_w min_z P(w, z)`. -/
theorem chsh_le_min_pair (P : β × (Fin 2 × Fin 2) → ℝ) (a b : Fin 2 → β → ℝ) (hP : IsDist P)
    (ha : IsPM a) (hb : IsPM b) : chshValue P a b ≤ 4 - 8 * ∑ w, minPair P w := by
  choose ℓ hℓ using fun w => exists_loss ha hb w
  have h := chshValue_le P a b hP ha hb ℓ hℓ
  have hmin : ∑ w, minPair P w ≤ ∑ w, P (w, ℓ w) :=
    Finset.sum_le_sum (fun w _ => Finset.inf'_le _ (Finset.mem_univ (ℓ w)))
  linarith

/-- **Measurement-dependent locality**: if every setting pair has probability at least `l` given each hidden value,
`S ≤ 4 - 8 l`. -/
theorem chsh_le_mdl (P : β × (Fin 2 × Fin 2) → ℝ) (a b : Fin 2 → β → ℝ) (hP : IsDist P)
    (ha : IsPM a) (hb : IsPM b) (l : ℝ) (hl : ∀ w z, l * ∑ z', P (w, z') ≤ P (w, z)) :
    chshValue P a b ≤ 4 - 8 * l := by
  have h := chsh_le_min_pair P a b hP ha hb
  have hmin : ∀ w, l * ∑ z', P (w, z') ≤ minPair P w := fun w =>
    Finset.le_inf' _ _ (fun z _ => hl w z)
  have hsum : l ≤ ∑ w, minPair P w := by
    calc l = ∑ w, l * ∑ z', P (w, z') := by
          rw [← Finset.mul_sum, ← Fintype.sum_prod_type (f := fun x : β × (Fin 2 × Fin 2) => P x), hP.2,
            mul_one]
      _ ≤ _ := Finset.sum_le_sum (fun w _ => hmin w)
  linarith

lemma min_eq_half (u₀ u₁ : ℝ) : min u₀ u₁ = (u₀ + u₁ - |u₀ - u₁|) / 2 := by
  rcases le_total u₀ u₁ with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

/-- **One setting shifted**: if `y` is uniform and independent of `(w, x)`,
`S ≤ 2 + 2 ∑_w |P(w, x = 0) - P(w, x = 1)|`. -/
theorem chsh_le_one_sided (P : β × (Fin 2 × Fin 2) → ℝ) (a b : Fin 2 → β → ℝ) (hP : IsDist P)
    (ha : IsPM a) (hb : IsPM b)
    (hy : ∀ w x y, P (w, (x, y)) = (P (w, (x, 0)) + P (w, (x, 1))) / 2) :
    chshValue P a b ≤ 2 + 2 * ∑ w, |(P (w, (0, 0)) + P (w, (0, 1))) - (P (w, (1, 0)) + P (w, (1, 1)))| := by
  set u : β → Fin 2 → ℝ := fun w x => P (w, (x, 0)) + P (w, (x, 1))
  have h := chsh_le_min_pair P a b hP ha hb
  have hmin : ∀ w, min (u w 0) (u w 1) / 2 ≤ minPair P w := by
    intro w
    refine Finset.le_inf' _ _ (fun z _ => ?_)
    obtain ⟨x, y⟩ := z
    rw [hy w x y]
    have : min (u w 0) (u w 1) ≤ u w x := by
      fin_cases x
      · exact min_le_left _ _
      · exact min_le_right _ _
    simp only [u] at this ⊢
    linarith
  have htot : ∑ w, (u w 0 + u w 1) = 1 := by
    rw [← hP.2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    simp [u, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hsum : ∑ w, minPair P w ≥ (1 - ∑ w, |u w 0 - u w 1|) / 4 := by
    calc (1 - ∑ w, |u w 0 - u w 1|) / 4 = ∑ w, min (u w 0) (u w 1) / 2 := by
          simp_rw [min_eq_half]
          rw [← htot, ← Finset.sum_sub_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl (fun w _ => ?_); ring
      _ ≤ _ := Finset.sum_le_sum (fun w _ => hmin w)
  have : ∑ w, |u w 0 - u w 1| =
      ∑ w, |(P (w, (0, 0)) + P (w, (0, 1))) - (P (w, (1, 0)) + P (w, (1, 1)))| := rfl
  linarith

/-- **Both settings shifted, independently given the hidden value**: with `P(w, (x, y)) = p(w) u_w(x) v_w(y)`,
`S ≤ 2 + 2 ∑_w p(w) (|βᵤ| + |βᵥ| - |βᵤ| |βᵥ|)`, where `βᵤ = u_w(0) - u_w(1)` and `βᵥ = v_w(0) - v_w(1)`. -/
theorem chsh_le_product (P : β × (Fin 2 × Fin 2) → ℝ) (a b : Fin 2 → β → ℝ) (hP : IsDist P)
    (ha : IsPM a) (hb : IsPM b) (p : β → ℝ) (u v : β → Fin 2 → ℝ) (hp : ∀ w, 0 ≤ p w)
    (hu : ∀ w x, 0 ≤ u w x) (hv : ∀ w y, 0 ≤ v w y) (hu1 : ∀ w, u w 0 + u w 1 = 1)
    (hv1 : ∀ w, v w 0 + v w 1 = 1) (hPuv : ∀ w x y, P (w, (x, y)) = p w * u w x * v w y) :
    chshValue P a b ≤ 2 + 2 * ∑ w, p w * (|u w 0 - u w 1| + |v w 0 - v w 1| -
      |u w 0 - u w 1| * |v w 0 - v w 1|) := by
  have h := chsh_le_min_pair P a b hP ha hb
  have hmin : ∀ w, p w * min (u w 0) (u w 1) * min (v w 0) (v w 1) ≤ minPair P w := by
    intro w
    refine Finset.le_inf' _ _ (fun z _ => ?_)
    obtain ⟨x, y⟩ := z
    rw [hPuv w x y]
    have hux : min (u w 0) (u w 1) ≤ u w x := by
      fin_cases x
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hvy : min (v w 0) (v w 1) ≤ v w y := by
      fin_cases y
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hu0 : 0 ≤ min (u w 0) (u w 1) := le_min (hu w 0) (hu w 1)
    have hv0 : 0 ≤ min (v w 0) (v w 1) := le_min (hv w 0) (hv w 1)
    calc p w * min (u w 0) (u w 1) * min (v w 0) (v w 1) ≤ p w * u w x * min (v w 0) (v w 1) := by
          gcongr; exact hp w
      _ ≤ p w * u w x * v w y := by
          gcongr
          exact mul_nonneg (hp w) (hu w x)
  have hpsum : ∑ w, p w = 1 := by
    rw [← hP.2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hPuv]
    have h1 := hu1 w; have h2 := hv1 w
    calc p w = p w * (u w 0 + u w 1) * (v w 0 + v w 1) := by rw [h1, h2]; ring
      _ = _ := by ring
  have hterm : ∀ w, p w * min (u w 0) (u w 1) * min (v w 0) (v w 1) =
      p w * (1 - |u w 0 - u w 1|) * (1 - |v w 0 - v w 1|) / 4 := by
    intro w
    rw [min_eq_half, min_eq_half, hu1 w, hv1 w]; ring
  have hsum : ∑ w, p w * (1 - |u w 0 - u w 1|) * (1 - |v w 0 - v w 1|) / 4 ≤ ∑ w, minPair P w := by
    simp_rw [← hterm]; exact Finset.sum_le_sum (fun w _ => hmin w)
  have hexp : ∑ w, p w * (1 - |u w 0 - u w 1|) * (1 - |v w 0 - v w 1|) / 4 =
      ((∑ w, p w) - ∑ w, p w * (|u w 0 - u w 1| + |v w 0 - v w 1| - |u w 0 - u w 1| * |v w 0 - v w 1|)) / 4 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun w _ => ?_); ring
  rw [hexp, hpsum] at hsum
  linarith

end MeasurementDependence

section AllPairs

/-! ### The normaliser over all pairs of settings

A positive all-at-once law with the same weights at both labs: latent states `s`, a weight `f x s ≥ 0` for each
setting and a signed weight `D x s` with `|D x s| ≤ f x s` (the two outcomes' weights summed and subtracted). The
normaliser is `Z(u, v) = ⟨f_u, f_v⟩` and the correlation `E(u, v) = ⟨D_u, D_v⟩ / Z(u, v)`. If `Z` lies in
`[1 - ΔZ, 1]` on every pair of settings, including equal ones and pairs from one side, the CHSH value is at most
`2 + 4 δ(ΔZ)` with `δ(ΔZ) = (√(2ΔZ) + ΔZ)/(1 - ΔZ)` (`chsh_le_all_pairs`). At `S = 2√2` this forces `ΔZ ≥ 1.73%`. -/

variable {σ X : Type*} [Fintype σ]

/-- The normaliser `Z(u, v) = ⟨f_u, f_v⟩`. -/
def gram (f : X → σ → ℝ) (u v : X) : ℝ := ∑ s, f u s * f v s

/-- The correlation `E(u, v) = ⟨D_u, D_v⟩ / Z(u, v)`. -/
noncomputable def gramCorr (f D : X → σ → ℝ) (u v : X) : ℝ := (∑ s, D u s * D v s) / gram f u v

/-- `δ(ΔZ) = (√(2ΔZ) + ΔZ)/(1 - ΔZ)`. -/
noncomputable def allPairsDelta (dz : ℝ) : ℝ := (Real.sqrt (2 * dz) + dz) / (1 - dz)

/-- Minkowski's inequality for finite sums, from Cauchy–Schwarz. -/
lemma sqrt_sum_sq_add_le (a b : σ → ℝ) :
    Real.sqrt (∑ s, (a s + b s) ^ 2) ≤ Real.sqrt (∑ s, a s ^ 2) + Real.sqrt (∑ s, b s ^ 2) := by
  set A := Real.sqrt (∑ s, a s ^ 2)
  set B := Real.sqrt (∑ s, b s ^ 2)
  have hA : A ^ 2 = ∑ s, a s ^ 2 := Real.sq_sqrt (Finset.sum_nonneg (fun s _ => sq_nonneg _))
  have hB : B ^ 2 = ∑ s, b s ^ 2 := Real.sq_sqrt (Finset.sum_nonneg (fun s _ => sq_nonneg _))
  have hcs : ∑ s, a s * b s ≤ A * B := Real.sum_mul_le_sqrt_mul_sqrt _ a b
  have hexp : ∑ s, (a s + b s) ^ 2 = ∑ s, a s ^ 2 + 2 * ∑ s, a s * b s + ∑ s, b s ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg₂ _ (congrArg₂ _ rfl (Finset.sum_congr rfl (fun s _ => by ring))) rfl
  have hle : ∑ s, (a s + b s) ^ 2 ≤ (A + B) ^ 2 := by rw [hexp]; nlinarith
  calc Real.sqrt (∑ s, (a s + b s) ^ 2) ≤ Real.sqrt ((A + B) ^ 2) := Real.sqrt_le_sqrt hle
    _ = A + B := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma sqrt_sum_sq_mul (c : ℝ) (a : σ → ℝ) :
    Real.sqrt (∑ s, (c * a s) ^ 2) = |c| * Real.sqrt (∑ s, a s ^ 2) := by
  simp_rw [mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- **Changing one setting moves the latent law by at most `δ(ΔZ)` in `ℓ₁`.** -/
lemma l1_change_le (f : X → σ → ℝ) (hf : ∀ x s, 0 ≤ f x s) (dz : ℝ) (hdz0 : 0 ≤ dz) (hdz1 : dz < 1)
    (hZ : ∀ u v, 1 - dz ≤ gram f u v ∧ gram f u v ≤ 1) (x y₁ y₂ : X) :
    ∑ s, |f x s * f y₁ s / gram f x y₁ - f x s * f y₂ s / gram f x y₂| ≤ allPairsDelta dz := by
  wlog hle : gram f x y₁ ≤ gram f x y₂ generalizing y₁ y₂
  · have := this y₂ y₁ (le_of_not_ge hle)
    simpa [abs_sub_comm] using this
  set Z₁ := gram f x y₁
  set Z₂ := gram f x y₂
  have hZ₁ : 1 - dz ≤ Z₁ := (hZ x y₁).1
  have hZ₂ : Z₂ ≤ 1 := (hZ x y₂).2
  have hZ₁pos : 0 < Z₁ := by linarith
  have hZ₂pos : 0 < Z₂ := by linarith
  set h : σ → ℝ := fun s => f y₁ s / Z₁ - f y₂ s / Z₂
  -- factor out `f x`
  have hfac : ∑ s, |f x s * f y₁ s / Z₁ - f x s * f y₂ s / Z₂| = ∑ s, f x s * |h s| := by
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [show f x s * f y₁ s / Z₁ - f x s * f y₂ s / Z₂ = f x s * h s by simp only [h]; ring, abs_mul,
      abs_of_nonneg (hf x s)]
  -- Cauchy–Schwarz
  have hcs : ∑ s, f x s * |h s| ≤ Real.sqrt (∑ s, f x s ^ 2) * Real.sqrt (∑ s, |h s| ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hfx : Real.sqrt (∑ s, f x s ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have := (hZ x x).2; unfold gram at this; simpa [sq] using this
  simp_rw [sq_abs] at hcs
  -- split h and use Minkowski
  have hsplit : ∀ s, h s = (1 / Z₁) * (f y₁ s - f y₂ s) + (1 / Z₁ - 1 / Z₂) * f y₂ s := by
    intro s; simp only [h]; field_simp; ring
  have hmink : Real.sqrt (∑ s, h s ^ 2) ≤
      (1 / Z₁) * Real.sqrt (∑ s, (f y₁ s - f y₂ s) ^ 2) + (1 / Z₁ - 1 / Z₂) * Real.sqrt (∑ s, f y₂ s ^ 2) := by
    simp_rw [hsplit]
    calc Real.sqrt (∑ s, ((1 / Z₁) * (f y₁ s - f y₂ s) + (1 / Z₁ - 1 / Z₂) * f y₂ s) ^ 2)
        ≤ Real.sqrt (∑ s, ((1 / Z₁) * (f y₁ s - f y₂ s)) ^ 2) +
          Real.sqrt (∑ s, ((1 / Z₁ - 1 / Z₂) * f y₂ s) ^ 2) := sqrt_sum_sq_add_le _ _
      _ = _ := by
          rw [sqrt_sum_sq_mul, sqrt_sum_sq_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Z₁),
            abs_of_nonneg (by rw [sub_nonneg]; exact one_div_le_one_div_of_le hZ₁pos hle)]
  -- the two pieces
  have hdiff : ∑ s, (f y₁ s - f y₂ s) ^ 2 ≤ 2 * dz := by
    have e : ∑ s, (f y₁ s - f y₂ s) ^ 2 = gram f y₁ y₁ + gram f y₂ y₂ - 2 * gram f y₁ y₂ := by
      unfold gram; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun s _ => by ring)
    rw [e]; linarith [(hZ y₁ y₁).2, (hZ y₂ y₂).2, (hZ y₁ y₂).1]
  have hdsq : Real.sqrt (∑ s, (f y₁ s - f y₂ s) ^ 2) ≤ Real.sqrt (2 * dz) := Real.sqrt_le_sqrt hdiff
  have hfy2 : Real.sqrt (∑ s, f y₂ s ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have := (hZ y₂ y₂).2; unfold gram at this; simpa [sq] using this
  have hinv : 1 / Z₁ - 1 / Z₂ ≤ dz / Z₁ := by
    rw [div_sub_div _ _ hZ₁pos.ne' hZ₂pos.ne', div_le_div_iff₀ (by positivity) hZ₁pos]
    have key : Z₂ - Z₁ ≤ dz * Z₂ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left key hZ₁pos.le]
  have hinv0 : 0 ≤ 1 / Z₁ - 1 / Z₂ := by rw [sub_nonneg]; exact one_div_le_one_div_of_le hZ₁pos hle
  have hh : Real.sqrt (∑ s, h s ^ 2) ≤ (Real.sqrt (2 * dz) + dz) / Z₁ := by
    calc Real.sqrt (∑ s, h s ^ 2) ≤ _ := hmink
      _ ≤ (1 / Z₁) * Real.sqrt (2 * dz) + dz / Z₁ * 1 := by
          gcongr
      _ = (Real.sqrt (2 * dz) + dz) / Z₁ := by ring
  have hfinal : (Real.sqrt (2 * dz) + dz) / Z₁ ≤ allPairsDelta dz := by
    unfold allPairsDelta
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) hZ₁
  rw [hfac]
  calc ∑ s, f x s * |h s| ≤ Real.sqrt (∑ s, f x s ^ 2) * Real.sqrt (∑ s, h s ^ 2) := hcs
    _ ≤ 1 * ((Real.sqrt (2 * dz) + dz) / Z₁) := by
        gcongr
    _ ≤ allPairsDelta dz := by rw [one_mul]; exact hfinal

/-- **The all-pairs normaliser bound for CHSH.** For a positive law with the same weights at both labs, if the
normaliser lies in `[1 - ΔZ, 1]` on every pair of settings, then `S ≤ 2 + 4 δ(ΔZ)` for any four settings. -/
theorem chsh_le_all_pairs (f D : X → σ → ℝ) (hf : ∀ x s, 0 ≤ f x s) (hD : ∀ x s, |D x s| ≤ f x s)
    (dz : ℝ) (hdz0 : 0 ≤ dz) (hdz1 : dz < 1) (hZ : ∀ u v, 1 - dz ≤ gram f u v ∧ gram f u v ≤ 1)
    (x₀ x₁ y₀ y₁ : X) :
    gramCorr f D x₀ y₀ + gramCorr f D x₀ y₁ + gramCorr f D x₁ y₀ - gramCorr f D x₁ y₁ ≤
      2 + 4 * allPairsDelta dz := by
  -- the outcome mean given the latent state
  let e : X → σ → ℝ := fun x s => if f x s = 0 then 0 else D x s / f x s
  have he1 : ∀ x s, |e x s| ≤ 1 := by
    intro x s
    by_cases h0 : f x s = 0
    · simp [e, h0]
    · simp only [e, h0, ite_false, abs_div, abs_of_nonneg (hf x s)]
      rw [div_le_one (lt_of_le_of_ne (hf x s) (Ne.symm h0))]; exact hD x s
  have hDe : ∀ x s, D x s = f x s * e x s := by
    intro x s
    by_cases h0 : f x s = 0
    · have := hD x s; rw [h0] at this; simp [e, h0, abs_nonpos_iff.mp this]
    · simp only [e, h0, ite_false]; field_simp
  let P : X → X → σ → ℝ := fun x y s => f x s * f y s / gram f x y
  have hZpos : ∀ u v, 0 < gram f u v := fun u v => by linarith [(hZ u v).1]
  have hcorr : ∀ x y, gramCorr f D x y = ∑ s, P x y s * (e x s * e y s) := by
    intro x y
    unfold gramCorr
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [P, hDe]; ring
  have hP1 : ∀ x y, ∑ s, P x y s = 1 := by
    intro x y
    simp only [P]
    rw [← Finset.sum_div]
    exact div_self (hZpos x y).ne'
  have hPsymm : ∀ x y s, P x y s = P y x s := by
    intro x y s; simp only [P, gram]; rw [mul_comm (f x s)]
    congr 1; exact Finset.sum_congr rfl (fun t _ => mul_comm _ _)
  -- local CHSH value of each latent state is at most 2
  have hloc : ∀ s, e x₀ s * e y₀ s + e x₀ s * e y₁ s + e x₁ s * e y₀ s - e x₁ s * e y₁ s ≤ 2 := by
    intro s
    have h2 := abs_add_abs_sub_le_two (he1 y₀ s) (he1 y₁ s)
    have ha := he1 x₀ s; have hb := he1 x₁ s
    have t1 : e x₀ s * (e y₀ s + e y₁ s) ≤ |e y₀ s + e y₁ s| := by
      calc e x₀ s * (e y₀ s + e y₁ s) ≤ |e x₀ s * (e y₀ s + e y₁ s)| := le_abs_self _
        _ = |e x₀ s| * |e y₀ s + e y₁ s| := abs_mul _ _
        _ ≤ 1 * |e y₀ s + e y₁ s| := by gcongr
        _ = _ := one_mul _
    have t2 : e x₁ s * (e y₀ s - e y₁ s) ≤ |e y₀ s - e y₁ s| := by
      calc e x₁ s * (e y₀ s - e y₁ s) ≤ |e x₁ s * (e y₀ s - e y₁ s)| := le_abs_self _
        _ = |e x₁ s| * |e y₀ s - e y₁ s| := abs_mul _ _
        _ ≤ 1 * |e y₀ s - e y₁ s| := by gcongr
        _ = _ := one_mul _
    nlinarith
  -- each correction is at most an ℓ₁ distance
  have hcorrection : ∀ x y (g : σ → ℝ), (∀ s, |g s| ≤ 1) →
      ∑ s, (P x y s - P x₀ y₀ s) * g s ≤ ∑ s, |P x y s - P x₀ y₀ s| := by
    intro x y g hg
    refine Finset.sum_le_sum (fun s _ => ?_)
    calc (P x y s - P x₀ y₀ s) * g s ≤ |(P x y s - P x₀ y₀ s) * g s| := le_abs_self _
      _ = |P x y s - P x₀ y₀ s| * |g s| := abs_mul _ _
      _ ≤ |P x y s - P x₀ y₀ s| * 1 := by gcongr; exact hg s
      _ = _ := mul_one _
  have hg : ∀ u v s, |e u s * e v s| ≤ 1 := fun u v s => by
    rw [abs_mul]; nlinarith [he1 u s, he1 v s, abs_nonneg (e u s), abs_nonneg (e v s)]
  have hgn : ∀ u v s, |-(e u s * e v s)| ≤ 1 := fun u v s => by rw [abs_neg]; exact hg u v s
  -- the four one-setting distances
  have d01 := l1_change_le f hf dz hdz0 hdz1 hZ x₀ y₁ y₀
  have d10 : ∑ s, |P x₁ y₀ s - P x₀ y₀ s| ≤ allPairsDelta dz := by
    have := l1_change_le f hf dz hdz0 hdz1 hZ y₀ x₁ x₀
    simp_rw [hPsymm x₁ y₀, hPsymm x₀ y₀]; simpa [P] using this
  have d11a : ∑ s, |P x₁ y₁ s - P x₀ y₁ s| ≤ allPairsDelta dz := by
    have := l1_change_le f hf dz hdz0 hdz1 hZ y₁ x₁ x₀
    simp_rw [hPsymm x₁ y₁, hPsymm x₀ y₁]; simpa [P] using this
  have d11 : ∑ s, |P x₁ y₁ s - P x₀ y₀ s| ≤ 2 * allPairsDelta dz := by
    have htri : ∑ s, |P x₁ y₁ s - P x₀ y₀ s| ≤ ∑ s, |P x₁ y₁ s - P x₀ y₁ s| + ∑ s, |P x₀ y₁ s - P x₀ y₀ s| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun s _ => abs_sub_le _ _ _)
    have : ∑ s, |P x₀ y₁ s - P x₀ y₀ s| ≤ allPairsDelta dz := by simpa [P] using d01
    linarith
  -- assemble
  have hS : gramCorr f D x₀ y₀ + gramCorr f D x₀ y₁ + gramCorr f D x₁ y₀ - gramCorr f D x₁ y₁ =
      ∑ s, P x₀ y₀ s * (e x₀ s * e y₀ s + e x₀ s * e y₁ s + e x₁ s * e y₀ s - e x₁ s * e y₁ s) +
      ∑ s, (P x₀ y₁ s - P x₀ y₀ s) * (e x₀ s * e y₁ s) + ∑ s, (P x₁ y₀ s - P x₀ y₀ s) * (e x₁ s * e y₀ s) +
      ∑ s, (P x₁ y₁ s - P x₀ y₀ s) * (-(e x₁ s * e y₁ s)) := by
    rw [hcorr, hcorr, hcorr, hcorr]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  have hmain : ∑ s, P x₀ y₀ s * (e x₀ s * e y₀ s + e x₀ s * e y₁ s + e x₁ s * e y₀ s - e x₁ s * e y₁ s) ≤ 2 := by
    calc _ ≤ ∑ s, P x₀ y₀ s * 2 := Finset.sum_le_sum (fun s _ =>
          mul_le_mul_of_nonneg_left (hloc s) (div_nonneg (mul_nonneg (hf _ _) (hf _ _)) (hZpos _ _).le))
      _ = 2 := by rw [← Finset.sum_mul, hP1, one_mul]
  rw [hS]
  have c1 := hcorrection x₀ y₁ _ (hg x₀ y₁)
  have c2 := hcorrection x₁ y₀ _ (hg x₁ y₀)
  have c3 := hcorrection x₁ y₁ _ (hgn x₁ y₁)
  have d01' : ∑ s, |P x₀ y₁ s - P x₀ y₀ s| ≤ allPairsDelta dz := by simpa [P] using d01
  linarith

end AllPairs

end CorrelationBudget
