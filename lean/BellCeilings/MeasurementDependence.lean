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

end CorrelationBudget
