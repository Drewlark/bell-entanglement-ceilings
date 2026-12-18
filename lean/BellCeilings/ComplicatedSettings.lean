/-
Copyright (c) 2026. Released under the MIT license.

# Settings computed by a function: the circuit-evaluation reduction

Theorem F2.2(1) of `notes/PROOF_feasibility.md` (Neon). The far wing's setting is a balanced Boolean function
`Y = h(ȳ)` of an input `ȳ` that is uniform and independent of the hidden value `l` (law `w`); the far outcome
`B_Y(l) = ±1` depends on `ȳ` only through `Y`, while the near outcome `A_x(ȳ, l) ∈ [-1, 1]` may read `ȳ` in any way.
With `E(x, b)` the correlation given near setting `x` and far setting `b` (`fibreCorr`) and
`S = E(0,0) + E(0,1) + E(1,0) - E(1,1)` (`fibreChsh`), there are a hidden value `l`, a near setting `x` and a sign `σ`
such that

  `(S - 2) / 2 ≤ avg_ȳ σ A_x(ȳ, l) (-1)^{h(ȳ)}`                              (`circuit_reduction`).

For `±1` outcomes, `ȳ ↦ σ A_x(ȳ, l)` agrees with `(-1)^{h(ȳ)}` on a fraction at least `1/2 + (S - 2)/4` of the
inputs (`circuit_agreement`): 70.7% at `S = 2√2`, 75% at `S = 3`, all of them at `S = 4`. So whatever computes the near
outcome, with `l` and `x` hard-wired, computes `h` with that accuracy, and any limit on what the near outcome can
compute limits `S`. The proof works at a fixed hidden value: there `S_l ≤ 2 + 2 max_x |avg_ȳ A_x (-1)^h|`, because one
of `B₀ ± B₁` is `±2` and the other `0` (`chshAt_excess`).
-/
import BellCeilings.CorrelationBudget

namespace CorrelationBudget

open Real Finset

section CircuitReduction

variable {Λ Yin : Type*} [Fintype Λ] [Fintype Yin]

/-- The `±1` sign of a bit: `false ↦ 1`, `true ↦ -1`. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

/-- A balanced Boolean function: as many inputs give `true` as `false`. -/
def Balanced (h : Yin → Bool) : Prop :=
  (univ.filter (fun y => h y = true)).card = (univ.filter (fun y => h y = false)).card

/-- The correlation `E(x, b)` when the near setting is `x` and the far setting `h(ȳ)` is `b`: the hidden value `l` has
law `w`, and `ȳ` is uniform on the fibre `h⁻¹(b)`, independently of `l`. -/
noncomputable def fibreCorr (w : Λ → ℝ) (h : Yin → Bool) (A : Bool → Yin → Λ → ℝ) (B : Bool → Λ → ℝ)
    (x b : Bool) : ℝ :=
  ∑ l, w l * ((∑ y ∈ univ.filter (fun y => h y = b), A x y l * B b l) /
    (univ.filter (fun y => h y = b)).card)

/-- The CHSH value `E(0,0) + E(0,1) + E(1,0) - E(1,1)`. -/
noncomputable def fibreChsh (w : Λ → ℝ) (h : Yin → Bool) (A : Bool → Yin → Λ → ℝ) (B : Bool → Λ → ℝ) : ℝ :=
  fibreCorr w h A B false false + fibreCorr w h A B false true + fibreCorr w h A B true false -
    fibreCorr w h A B true true

/-- The CHSH value at a fixed hidden value `l`, for balanced `h`. -/
noncomputable def chshAt (h : Yin → Bool) (A : Bool → Yin → Λ → ℝ) (B : Bool → Λ → ℝ) (l : Λ) : ℝ :=
  (2 / Fintype.card Yin) * ∑ y, (if h y = false then B false l * (A false y l + A true y l)
    else B true l * (A false y l - A true y l))

omit [Fintype Λ] in
lemma balanced_card (h : Yin → Bool) (hb : Balanced h) (b : Bool) :
    ((univ.filter (fun y => h y = b)).card : ℝ) = Fintype.card Yin / 2 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset Yin)) (fun y => h y = true)
  simp only [Bool.not_eq_true, Finset.card_univ] at hsplit
  unfold Balanced at hb
  have h1 : ((univ.filter (fun y => h y = true)).card : ℝ) = Fintype.card Yin / 2 := by
    have : ((univ.filter (fun y => h y = true)).card : ℝ) + (univ.filter (fun y => h y = false)).card =
        Fintype.card Yin := by exact_mod_cast hsplit
    rw [← hb] at this; linarith
  cases b
  · rw [← hb]; exact h1
  · exact h1

/-- For balanced `h`, the CHSH value is the `w`-average of the values at fixed hidden values. -/
theorem fibreChsh_eq (w : Λ → ℝ) (h : Yin → Bool) (hb : Balanced h) (A : Bool → Yin → Λ → ℝ)
    (B : Bool → Λ → ℝ) : fibreChsh w h A B = ∑ l, w l * chshAt h A B l := by
  unfold fibreChsh fibreCorr
  simp only [balanced_card h hb, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  unfold chshAt
  have hy : ∀ y, (if h y = false then B false l * (A false y l + A true y l)
      else B true l * (A false y l - A true y l)) =
      (if h y = false then A false y l * B false l else 0) + (if h y = true then A false y l * B true l else 0) +
      (if h y = false then A true y l * B false l else 0) - (if h y = true then A true y l * B true l else 0) := by
    intro y; cases h y <;> simp <;> ring
  have hsum : (∑ y, if h y = false then B false l * (A false y l + A true y l)
      else B true l * (A false y l - A true y l)) =
      (∑ y, if h y = false then A false y l * B false l else 0) + (∑ y, if h y = true then A false y l * B true l else 0) +
      (∑ y, if h y = false then A true y l * B false l else 0) - (∑ y, if h y = true then A true y l * B true l else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun y _ => hy y)
  rw [hsum]
  ring

omit [Fintype Λ] in
lemma sum_abs_le_card (f : Yin → ℝ) (hf : ∀ y, |f y| ≤ 1) : |∑ y, f y| ≤ Fintype.card Yin := by
  calc |∑ y, f y| ≤ ∑ y, |f y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : Yin, (1 : ℝ) := Finset.sum_le_sum (fun y _ => hf y)
    _ = Fintype.card Yin := by simp

lemma half_excess_le {N T U β c : ℝ} (hN : 0 ≤ N) (hT : |T| ≤ N) (hβ : β = 1 ∨ β = -1)
    (hc : c = 2 / N * (β * T + β * U)) : (c - 2) / 2 ≤ β * U / N := by
  rcases hN.lt_or_eq with hN | hN
  · have hβT : β * T ≤ N := by
      rcases hβ with rfl | rfl
      · linarith [le_abs_self T]
      · linarith [neg_abs_le T]
    have h1 : 2 * (β * T) / N ≤ 2 := by rw [div_le_iff₀ hN]; linarith
    have h2 : c = 2 * (β * T) / N + 2 * (β * U / N) := by rw [hc]; ring
    linarith
  · subst hN; simp at hc; subst hc; simp

omit [Fintype Λ] in
/-- **At a fixed hidden value**, the CHSH excess is carried by one near setting's correlation with `(-1)^{h}`:
`(S_l - 2)/2 ≤ avg_ȳ σ A_x(ȳ, l) (-1)^{h(ȳ)}` for some `x` and `σ = ±1`. -/
theorem chshAt_excess (h : Yin → Bool) (A : Bool → Yin → Λ → ℝ) (B : Bool → Λ → ℝ) (l : Λ)
    (hA : ∀ x y, |A x y l| ≤ 1) (hB0 : B false l = 1 ∨ B false l = -1) (hB1 : B true l = 1 ∨ B true l = -1) :
    ∃ x : Bool, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (chshAt h A B l - 2) / 2 ≤ (∑ y, σ * A x y l * bitSign (h y)) / Fintype.card Yin := by
  set T : Bool → ℝ := fun x => ∑ y, A x y l
  set U : Bool → ℝ := fun x => ∑ y, A x y l * bitSign (h y)
  have hT : ∀ x, |T x| ≤ Fintype.card Yin := fun x => sum_abs_le_card _ (fun y => hA x y)
  have hsU : ∀ x σ, ∑ y, σ * A x y l * bitSign (h y) = σ * U x := by
    intro x σ; simp only [U, Finset.mul_sum]; exact Finset.sum_congr rfl (fun y _ => by ring)
  have hsum : ∑ y, (if h y = false then B false l * (A false y l + A true y l)
      else B true l * (A false y l - A true y l)) =
      (B false l + B true l) / 2 * T false + (B false l - B true l) / 2 * T true +
      (B false l - B true l) / 2 * U false + (B false l + B true l) / 2 * U true := by
    simp only [T, U, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    cases h y <;> simp [bitSign] <;> ring
  have hN : (0 : ℝ) ≤ Fintype.card Yin := Nat.cast_nonneg _
  rcases hB0 with h0 | h0 <;> rcases hB1 with h1 | h1
  · refine ⟨true, 1, Or.inl rfl, ?_⟩
    rw [hsU]
    exact half_excess_le hN (hT false) (Or.inl rfl) (by unfold chshAt; rw [hsum, h0, h1]; ring)
  · refine ⟨false, 1, Or.inl rfl, ?_⟩
    rw [hsU]
    exact half_excess_le hN (hT true) (Or.inl rfl) (by unfold chshAt; rw [hsum, h0, h1]; ring)
  · refine ⟨false, -1, Or.inr rfl, ?_⟩
    rw [hsU]
    exact half_excess_le hN (hT true) (Or.inr rfl) (by unfold chshAt; rw [hsum, h0, h1]; ring)
  · refine ⟨true, -1, Or.inr rfl, ?_⟩
    rw [hsU]
    exact half_excess_le hN (hT false) (Or.inr rfl) (by unfold chshAt; rw [hsum, h0, h1]; ring)

/-- **The circuit-evaluation reduction** (Theorem F2.2(1)): some hidden value `l`, near setting `x` and sign `σ`
satisfy `(S - 2)/2 ≤ avg_ȳ σ A_x(ȳ, l) (-1)^{h(ȳ)}`. -/
theorem circuit_reduction (w : Λ → ℝ) (hw : IsDist w) (h : Yin → Bool) (hb : Balanced h)
    (A : Bool → Yin → Λ → ℝ) (B : Bool → Λ → ℝ) (hA : ∀ x y l, |A x y l| ≤ 1)
    (hB : ∀ b l, B b l = 1 ∨ B b l = -1) :
    ∃ l : Λ, ∃ x : Bool, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (fibreChsh w h A B - 2) / 2 ≤ (∑ y, σ * A x y l * bitSign (h y)) / Fintype.card Yin := by
  have hne : (univ : Finset Λ).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    have := hw.2; rw [hc, Finset.sum_empty] at this; exact zero_ne_one this
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image univ (chshAt h A B) hne
  have hS : fibreChsh w h A B ≤ chshAt h A B l := by
    rw [fibreChsh_eq w h hb]
    calc ∑ l', w l' * chshAt h A B l' ≤ ∑ l', w l' * chshAt h A B l :=
          Finset.sum_le_sum (fun l' hl' => mul_le_mul_of_nonneg_left (hl l' hl') (hw.1 l'))
      _ = chshAt h A B l := by rw [← Finset.sum_mul, hw.2, one_mul]
  obtain ⟨x, σ, hσ, hx⟩ := chshAt_excess h A B l (fun x y => hA x y l) (hB false l) (hB true l)
  exact ⟨l, x, σ, hσ, by linarith⟩

/-- **Agreement form.** With `±1` near outcomes, `ȳ ↦ σ A_x(ȳ, l)` equals `(-1)^{h(ȳ)}` on a fraction at least
`1/2 + (S - 2)/4` of the inputs. -/
theorem circuit_agreement [Nonempty Yin] (w : Λ → ℝ) (hw : IsDist w) (h : Yin → Bool) (hb : Balanced h)
    (A : Bool → Yin → Λ → ℝ) (B : Bool → Λ → ℝ) (hA : ∀ x y l, A x y l = 1 ∨ A x y l = -1)
    (hB : ∀ b l, B b l = 1 ∨ B b l = -1) :
    ∃ l : Λ, ∃ x : Bool, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      1 / 2 + (fibreChsh w h A B - 2) / 4 ≤
        ((univ.filter (fun y => σ * A x y l = bitSign (h y))).card : ℝ) / Fintype.card Yin := by
  have hA1 : ∀ x y l, |A x y l| ≤ 1 := fun x y l => by rcases hA x y l with h | h <;> simp [h]
  obtain ⟨l, x, σ, hσ, hred⟩ := circuit_reduction w hw h hb A B hA1 hB
  refine ⟨l, x, σ, hσ, ?_⟩
  have hN : (0 : ℝ) < Fintype.card Yin := by exact_mod_cast Fintype.card_pos
  have hind : ∀ y, (if σ * A x y l = bitSign (h y) then (1 : ℝ) else 0) =
      (1 + σ * A x y l * bitSign (h y)) / 2 := by
    intro y
    rcases hσ with rfl | rfl <;> rcases hA x y l with ha | ha <;> cases h y <;> simp [ha, bitSign] <;> norm_num
  have hcount : ((univ.filter (fun y => σ * A x y l = bitSign (h y))).card : ℝ) =
      Fintype.card Yin / 2 + (∑ y, σ * A x y l * bitSign (h y)) / 2 := by
    rw [Finset.natCast_card_filter]
    simp_rw [hind]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    simp [add_div]
  rw [hcount, le_div_iff₀ hN]
  rw [le_div_iff₀ hN] at hred
  nlinarith

end CircuitReduction

end CorrelationBudget
