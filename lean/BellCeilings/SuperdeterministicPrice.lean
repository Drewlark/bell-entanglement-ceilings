/-
Copyright (c) 2026. Released under the MIT license.

# The superdeterministic price of a CHSH trial, and the trial count it implies

A CHSH trial in a local deterministic world: uniform settings `z = (x, y)` and a hidden variable `w` (everything
else the outcomes read). Outcomes are `a x w, b y w ∈ {±1}`. If the CHSH value is at least `S ≥ 2`, then the
measurement dependence is at least

  `I(Z ; W) ≥ log 4 - h(D₀) - (1 - D₀) log 3`,   `D₀ = (4 - S)/8`   (nats),

which is Hall and Branciard's `I_R(S)` (arXiv:2007.11903, Eq. 29), 0.0463 bits ≈ 0.0321 nats at `2√2`.

Proof (a Fano-type argument):
- every deterministic strategy loses one or more of the four setting pairs (`exists_loss`), so with `D` the
  probability that the drawn pair is a losing one, `S ≤ 4 (1 - 2D)`;
- Fano's inequality, via Gibbs, gives `H(Z | W) ≤ h(D) + (1 - D) log 3`;
- the `4`-ary entropy is monotone, so the bound at `D ≤ D₀ ≤ 1/4` is at most its value at `D₀`.

Combined with `CorrelationBudget.bell_trials_le_deficit`: a world whose `M` trials each reach CHSH value `S`
satisfies `M · I_R(S) ≤ log |Ω| - H(p)` (`chsh_trials_le_deficit`).
-/
import BellCeilings.CorrelationBudget

namespace CorrelationBudget

open Real Finset

section CHSH

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The CHSH sign of the setting pair `(x, y)`: `-1` for `(1, 1)`, `+1` otherwise. -/
def chshSign (x y : Fin 2) : ℝ := if x = 1 ∧ y = 1 then -1 else 1

/-- `±1`-valued local outcome functions. -/
def IsPM (f : Fin 2 → β → ℝ) : Prop := ∀ x w, f x w = 1 ∨ f x w = -1

/-- `+1` if the local deterministic strategy at hidden value `w` wins the CHSH game at `z`, `-1` if it loses. -/
def win (a b : Fin 2 → β → ℝ) (w : β) (z : Fin 2 × Fin 2) : ℝ := chshSign z.1 z.2 * a z.1 w * b z.2 w

/-- CHSH value of a trial with joint distribution `P(w, (x, y))` and uniform settings:
`S = ∑_{xy} sign · E_xy` with `E_xy = 4 ∑_w P(w, xy) a b`. -/
noncomputable def chshValue (P : β × (Fin 2 × Fin 2) → ℝ) (a b : Fin 2 → β → ℝ) : ℝ :=
  4 * ∑ x : β × (Fin 2 × Fin 2), P x * win a b x.1 x.2

/-- Marginal of the hidden variable. -/
noncomputable def wmarg (P : β × (Fin 2 × Fin 2) → ℝ) (w : β) : ℝ := ∑ z, P (w, z)

omit [Fintype β] [DecidableEq β] in
lemma win_le_one {a b : Fin 2 → β → ℝ} (ha : IsPM a) (hb : IsPM b) (w : β) (z : Fin 2 × Fin 2) :
    win a b w z ≤ 1 := by
  unfold win chshSign
  rcases ha z.1 w with h1 | h1 <;> rcases hb z.2 w with h2 | h2 <;> split_ifs <;> simp [h1, h2]

set_option linter.unusedTactic false in
omit [Fintype β] [DecidableEq β] in
/-- Every local deterministic strategy loses at one setting pair or more. -/
lemma exists_loss {a b : Fin 2 → β → ℝ} (ha : IsPM a) (hb : IsPM b) (w : β) :
    ∃ z : Fin 2 × Fin 2, win a b w z = -1 := by
  unfold win chshSign
  rcases ha 0 w with h0 | h0 <;> rcases ha 1 w with h1 | h1 <;> rcases hb 0 w with g0 | g0 <;>
    rcases hb 1 w with g1 | g1 <;>
    first
    | (refine ⟨(0, 0), ?_⟩; norm_num [h0, h1, g0, g1]; done)
    | (refine ⟨(0, 1), ?_⟩; norm_num [h0, h1, g0, g1]; done)
    | (refine ⟨(1, 0), ?_⟩; norm_num [h0, h1, g0, g1]; done)
    | (refine ⟨(1, 1), ?_⟩; norm_num [h0, h1, g0, g1]; done)

variable (P : β × (Fin 2 × Fin 2) → ℝ) (a b : Fin 2 → β → ℝ)

omit [DecidableEq β] in
lemma wmarg_isDist (hP : IsDist P) : IsDist (wmarg P) :=
  ⟨fun w => Finset.sum_nonneg (fun z _ => hP.1 _), by unfold wmarg; rw [← hP.2, Fintype.sum_prod_type]⟩

omit [DecidableEq β] in
/-- The CHSH value is at most `4 (1 - 2D)`, with `D` the weight of the losing pairs `ℓ`. -/
lemma chshValue_le (hP : IsDist P) (ha : IsPM a) (hb : IsPM b) (ℓ : β → Fin 2 × Fin 2)
    (hℓ : ∀ w, win a b w (ℓ w) = -1) :
    chshValue P a b ≤ 4 * (1 - 2 * ∑ w, P (w, ℓ w)) := by
  unfold chshValue
  have hw : ∀ w, 2 * P (w, ℓ w) ≤ ∑ z, P (w, z) * (1 - win a b w z) := by
    intro w
    have h := Finset.single_le_sum (f := fun z => P (w, z) * (1 - win a b w z))
      (fun z _ => mul_nonneg (hP.1 _) (by linarith [win_le_one ha hb w z])) (Finset.mem_univ (ℓ w))
    simp only [hℓ w] at h; linarith
  have hsum := Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset β)) => hw w)
  rw [← Finset.mul_sum] at hsum
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib] at hsum
  rw [← Fintype.sum_prod_type (f := fun x : β × (Fin 2 × Fin 2) => P x),
    ← Fintype.sum_prod_type (f := fun x : β × (Fin 2 × Fin 2) => P x * win a b x.1 x.2), hP.2] at hsum
  linarith

omit [DecidableEq β] in
/-- The weight `D` lies in `[0, 1]`, and `1 - D` dominates every non-losing cell. -/
lemma loss_weight_facts (hP : IsDist P) (ℓ : β → Fin 2 × Fin 2) :
    0 ≤ ∑ w, P (w, ℓ w) ∧ ∀ w z, z ≠ ℓ w → P (w, z) ≤ 1 - ∑ w, P (w, ℓ w) := by
  refine ⟨Finset.sum_nonneg (fun w _ => hP.1 _), fun w z hz => ?_⟩
  have hterm : ∀ w', 0 ≤ wmarg P w' - P (w', ℓ w') := fun w' => by
    have := Finset.single_le_sum (f := fun z => P (w', z)) (fun z _ => hP.1 _) (Finset.mem_univ (ℓ w'))
    unfold wmarg; linarith
  have hone : ∑ w', (wmarg P w' - P (w', ℓ w')) = 1 - ∑ w', P (w', ℓ w') := by
    rw [Finset.sum_sub_distrib, (wmarg_isDist P hP).2]
  have hw : wmarg P w - P (w, ℓ w) ≤ ∑ w', (wmarg P w' - P (w', ℓ w')) :=
    Finset.single_le_sum (f := fun w' => wmarg P w' - P (w', ℓ w')) (fun w' _ => hterm w') (Finset.mem_univ w)
  have hpair : P (w, z) + P (w, ℓ w) ≤ wmarg P w := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({z, ℓ w} : Finset (Fin 2 × Fin 2)))
      (f := fun z => P (w, z)) (fun j _ _ => hP.1 _)
    rw [Finset.sum_pair hz] at h; exact h
  linarith

/-- **Fano's inequality** for the losing pair: `H(Z, W) - H(W) ≤ h(D) + (1 - D) log 3`. -/
theorem fano_loss (hP : IsDist P) (ℓ : β → Fin 2 × Fin 2) :
    entropy P - entropy (wmarg P) ≤
      binEntropy (∑ w, P (w, ℓ w)) + (1 - ∑ w, P (w, ℓ w)) * log 3 := by
  classical
  set D := ∑ w, P (w, ℓ w) with hD
  obtain ⟨hD0, hrest⟩ := loss_weight_facts P hP ℓ
  have hD1 : D ≤ 1 := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
      ((Finset.univ : Finset β).image (fun w => (w, ℓ w)))) (f := P) (fun j _ _ => hP.1 _)
    rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).1), hP.2] at h; exact h
  let Q : β → Fin 2 × Fin 2 → ℝ := fun w z => if z = ℓ w then D else (1 - D) / 3
  let q : β × (Fin 2 × Fin 2) → ℝ := fun x => wmarg P x.1 * Q x.1 x.2
  have hQ0 : ∀ w z, 0 ≤ Q w z := fun w z => by
    simp only [Q]; split_ifs <;> [exact hD0; exact div_nonneg (by linarith) (by norm_num)]
  have hQsum : ∀ w, ∑ z, Q w z = 1 := by
    intro w
    have : ∀ z, Q w z = (1 - D) / 3 + (if z = ℓ w then D - (1 - D) / 3 else 0) := fun z => by
      simp only [Q]; split_ifs <;> ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul]
    norm_num; ring
  have hq0 : ∀ x, 0 ≤ q x := fun x => mul_nonneg ((wmarg_isDist P hP).1 _) (hQ0 _ _)
  have hq1 : ∑ x, q x ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [q, ← Finset.mul_sum, hQsum, mul_one]
    exact (wmarg_isDist P hP).2.le
  have hsupp : ∀ x, 0 < P x → 0 < q x := by
    rintro ⟨w, z⟩ hx
    have hW : 0 < wmarg P w := lt_of_lt_of_le hx
      (Finset.single_le_sum (f := fun z => P (w, z)) (fun z _ => hP.1 _) (Finset.mem_univ z))
    refine mul_pos hW ?_
    simp only [Q]
    split_ifs with hz
    · subst hz
      exact lt_of_lt_of_le hx (Finset.single_le_sum (f := fun w => P (w, ℓ w)) (fun w _ => hP.1 _)
        (Finset.mem_univ w))
    · exact div_pos (lt_of_lt_of_le hx (hrest w z hz)) (by norm_num)
  have g := gibbs P q hP hq0 hq1 hsupp
  -- ∑ P log q = -H(W) + D log D + (1 - D) log ((1 - D)/3)
  have hlogQ : ∀ x : β × (Fin 2 × Fin 2), P x * log (q x) =
      P x * log (wmarg P x.1) + P x * (if x.2 = ℓ x.1 then log D else log ((1 - D) / 3)) := by
    rintro ⟨w, z⟩
    rcases (hP.1 (w, z)).lt_or_eq with hx | hx
    · have hpos := hsupp (w, z) hx
      have hW : 0 < wmarg P w := lt_of_lt_of_le hx
        (Finset.single_le_sum (f := fun z => P (w, z)) (fun z _ => hP.1 _) (Finset.mem_univ z))
      have hQpos : 0 < Q w z := by
        have : q (w, z) = wmarg P w * Q w z := rfl
        rw [this] at hpos; exact pos_of_mul_pos_right hpos hW.le
      rw [show q (w, z) = wmarg P w * Q w z from rfl, Real.log_mul hW.ne' hQpos.ne', mul_add]
      congr 1
      simp only [Q]; split_ifs <;> rfl
    · rw [← hx]; simp
  have hsplit : ∑ x : β × (Fin 2 × Fin 2), P x * (if x.2 = ℓ x.1 then log D else log ((1 - D) / 3))
      = D * log D + (1 - D) * log ((1 - D) / 3) := by
    rw [Fintype.sum_prod_type]
    have hw : ∀ w, ∑ z, P (w, z) * (if z = ℓ w then log D else log ((1 - D) / 3))
        = P (w, ℓ w) * log D + (wmarg P w - P (w, ℓ w)) * log ((1 - D) / 3) := by
      intro w
      have : ∀ z, P (w, z) * (if z = ℓ w then log D else log ((1 - D) / 3)) =
          P (w, z) * log ((1 - D) / 3) + (if z = ℓ w then P (w, z) * (log D - log ((1 - D) / 3)) else 0) :=
        fun z => by split_ifs <;> ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul]
      unfold wmarg; ring
    simp_rw [hw, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, (wmarg_isDist P hP).2]
    rw [← hD]
  have hW : ∑ x : β × (Fin 2 × Fin 2), P x * log (wmarg P x.1) = -entropy (wmarg P) := by
    rw [entropy_eq_neg_sum, neg_neg, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    show ∑ z, P (w, z) * log (wmarg P w) = _
    rw [← Finset.sum_mul]; rfl
  rw [Finset.sum_congr rfl (fun x _ => hlogQ x), Finset.sum_add_distrib, hW, hsplit] at g
  -- rewrite the right side through negMulLog
  have hlog3 : (1 - D) * log ((1 - D) / 3) = (1 - D) * log (1 - D) - (1 - D) * log 3 := by
    rcases (sub_nonneg.mpr hD1).lt_or_eq with h | h
    · rw [Real.log_div h.ne' (by norm_num)]; ring
    · rw [← h]; simp
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  nlinarith [hlog3]

/-- `h(D) + (1 - D) log 3` is nondecreasing on `[0, 1/4]`. -/
lemma fano_bound_mono {D D₀ : ℝ} (hD : 0 ≤ D) (hDD : D ≤ D₀) (hD₀ : D₀ ≤ 1 / 4) :
    binEntropy D + (1 - D) * log 3 ≤ binEntropy D₀ + (1 - D₀) * log 3 := by
  have hq : ∀ t, qaryEntropy 4 (1 - t) = binEntropy t + (1 - t) * log 3 := by
    intro t
    rw [qaryEntropy, Real.binEntropy_one_sub]
    have : (((4 : ℕ) : ℤ) - 1 : ℤ) = 3 := by norm_num
    rw [this]; push_cast; ring
  rw [← hq, ← hq]
  exact (Real.qaryEntropy_strictAntiOn (q := 4) (by norm_num)).antitoneOn
    ⟨by norm_num; linarith, by linarith⟩ ⟨by norm_num; linarith, by linarith⟩ (by linarith)

/-- **The superdeterministic price of a CHSH trial** (Hall and Branciard's `I_R`). With uniform settings and CHSH
value at least `S ≥ 2`, the measurement dependence `I(Z ; W) = log 4 + H(W) - H(Z, W)` is at least
`log 4 - h((4 - S)/8) - (1 - (4 - S)/8) log 3` nats. -/
theorem trial_price (hP : IsDist P) (_hunif : ∀ z, ∑ w, P (w, z) = 1 / 4) (ha : IsPM a) (hb : IsPM b)
    (S : ℝ) (hS2 : 2 ≤ S) (hS : S ≤ chshValue P a b) :
    log 4 - binEntropy ((4 - S) / 8) - (1 - (4 - S) / 8) * log 3 ≤
      log 4 + entropy (wmarg P) - entropy P := by
  have hloss := fun w => exists_loss ha hb w
  choose ℓ hℓ using hloss
  have hval := chshValue_le P a b hP ha hb ℓ hℓ
  have hD0 := (loss_weight_facts P hP ℓ).1
  have hDle : ∑ w, P (w, ℓ w) ≤ (4 - S) / 8 := by linarith
  have hfano := fano_loss P hP ℓ
  have hmono := fano_bound_mono hD0 hDle (by linarith)
  linarith

end CHSH

/-! ## Trials in a world: the unconditional count -/

section World

variable {β : Type*} [Fintype β] [DecidableEq β] {M : ℕ}

/-- The entropy of the uniform distribution on the four setting pairs is `log 4`. -/
lemma entropy_uniform_four (f : Fin 2 × Fin 2 → ℝ) (hf : ∀ z, f z = 1 / 4) : entropy f = log 4 := by
  unfold entropy
  simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    negMulLog]
  rw [one_div, Real.log_inv]; push_cast; ring

/-- **Bell trials are paid from the entropy deficit, unconditionally.** In a world split into the setting pairs of
`M` CHSH trials and the rest `W`, where trial `m`'s settings are uniform, its outcomes `a m x w`, `b m y w` read only
its own settings and `W`, and its CHSH value is at least `S ≥ 2`:

  `M · (log 4 - h((4 - S)/8) - (1 - (4 - S)/8) log 3) ≤ log |Ω| - H(p)`.

At `S = 2√2` the bracket is Hall and Branciard's 0.0463 bits, so at most `21.6` such trials per bit of deficit. -/
theorem chsh_trials_le_deficit (p : β × (Fin M → Fin 2 × Fin 2) → ℝ) (hp : IsDist p)
    (hunif : ∀ m z, margZ p m z = 1 / 4)
    (a b : Fin M → Fin 2 → β → ℝ) (ha : ∀ m, IsPM (a m)) (hb : ∀ m, IsPM (b m))
    (S : ℝ) (hS2 : 2 ≤ S) (hS : ∀ m, S ≤ chshValue (margZW p m) (a m) (b m)) :
    M * (log 4 - binEntropy ((4 - S) / 8) - (1 - (4 - S) / 8) * log 3) ≤ deficit p := by
  refine bell_trials_le_deficit p hp _ (fun m => ?_)
  have hW : wmarg (margZW p m) = margW p := funext (fun w => sum_margZW_snd p m w)
  have hZ : entropy (margZ p m) = log 4 := entropy_uniform_four _ (hunif m)
  have h := trial_price (margZW p m) (a m) (b m) (margZW_isDist p hp m) (fun z => hunif m z) (ha m) (hb m)
    S hS2 (hS m)
  rw [hW] at h
  unfold mutualInfo; rw [hZ]; exact h

end World

end CorrelationBudget

namespace CorrelationBudget

open Real Finset

section Macrostate

variable {β : Type*} [Fintype β] [DecidableEq β] {M : ℕ}

/-- **A uniform start on a macrostate.** If the start is uniform on a nonempty macrostate `Γ ⊆ Ω` (the Boltzmann form
of a low-entropy start), the CHSH trial count reads `M · I_R(S) ≤ log |Ω| - log |Γ|`: the macrostate must be at least
`e^{M · I_R(S)}` times smaller than the whole configuration space. -/
theorem chsh_trials_le_macrostate (Γ : Finset (β × (Fin M → Fin 2 × Fin 2))) (hΓ : Γ.Nonempty)
    (hunif : ∀ m z, margZ (uniformOn Γ) m z = 1 / 4)
    (a b : Fin M → Fin 2 → β → ℝ) (ha : ∀ m, IsPM (a m)) (hb : ∀ m, IsPM (b m))
    (S : ℝ) (hS2 : 2 ≤ S) (hS : ∀ m, S ≤ chshValue (margZW (uniformOn Γ) m) (a m) (b m)) :
    M * (log 4 - binEntropy ((4 - S) / 8) - (1 - (4 - S) / 8) * log 3) ≤
      log (Fintype.card (β × (Fin M → Fin 2 × Fin 2))) - log Γ.card := by
  have h := chsh_trials_le_deficit (uniformOn Γ) (uniformOn_isDist Γ hΓ) hunif a b ha hb S hS2 hS
  rwa [deficit_uniformOn Γ hΓ] at h

end Macrostate

end CorrelationBudget
