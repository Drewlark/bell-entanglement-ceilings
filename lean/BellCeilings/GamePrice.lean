/-
Copyright (c) 2026. Released under the MIT license.

# The superdeterministic price of any Bell game

A Bell game with settings `x ∈ α`, drawn uniformly, and a hidden variable `w ∈ β`. Each hidden value fixes a local
deterministic strategy, and `f w x ∈ {0, 1}` records whether it wins at `x`. Suppose no strategy wins on more than a
fraction `p_loc` of the settings, and the game is won with probability `p_win`. Then the measurement dependence
`I(X ; W) = log |α| + H(W) - H(X, W)` satisfies, for every `t ≥ 0`,

  `I(X ; W) ≥ t · p_win - log (p_loc · e^t + 1 - p_loc)`                           (`game_price_chernoff`),

and choosing `t` optimally gives the binary Kullback–Leibler divergence

  `I(X ; W) ≥ D(p_win ‖ p_loc)`,   and `I ≥ log (1 / p_loc)` when `p_win = 1`      (`game_price_kl`,
                                                                                   `game_price_perfect`).

This is the lower bound of `notes/NOTE_mixed_quantum_price.md`, Theorem 4.1 (Neon). For CHSH (`p_loc = 3/4`) it is
Hall and Branciard's `I_R(S)`. Combined with `CorrelationBudget`, a world whose `M` trials each reach `p_win` has
entropy deficit at least `M · D(p_win ‖ p_loc)` (`game_trials_le_deficit`). As a concrete case, the three-party GHZ
game has `p_loc = 3/4` (`ghz_loses_one`), so `M` perfect GHZ trials need a deficit of at least `M · log (4/3)`
(`ghz_trials_le_deficit`), which is 0.415 bits per trial. Entropies are in nats.
-/
import BellCeilings.SuperdeterministicPrice

namespace CorrelationBudget

open Real Finset

/-- Binary Kullback–Leibler divergence `D(p ‖ q)` in nats. -/
noncomputable def binKL (p q : ℝ) : ℝ := p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))

section Game

variable {β α : Type*} [Fintype β] [Fintype α] [DecidableEq β] [DecidableEq α]

/-- A `{0, 1}`-valued win indicator. -/
def IsBit (f : β → α → ℝ) : Prop := ∀ w x, f w x = 0 ∨ f w x = 1

/-- Marginal of the hidden variable. -/
noncomputable def hmarg (P : β × α → ℝ) (w : β) : ℝ := ∑ x, P (w, x)

/-- Probability of winning. -/
noncomputable def winProb (P : β × α → ℝ) (f : β → α → ℝ) : ℝ := ∑ x : β × α, P x * f x.1 x.2

variable (P : β × α → ℝ) (f : β → α → ℝ)

omit [DecidableEq β] [DecidableEq α] in
lemma hmarg_isDist (hP : IsDist P) : IsDist (hmarg P) :=
  ⟨fun w => Finset.sum_nonneg (fun x _ => hP.1 _), by unfold hmarg; rw [← hP.2, Fintype.sum_prod_type]⟩

omit [DecidableEq β] [DecidableEq α] in
lemma le_hmarg (hP : IsDist P) (w : β) (x : α) : P (w, x) ≤ hmarg P w :=
  Finset.single_le_sum (f := fun x => P (w, x)) (fun _ _ => hP.1 _) (Finset.mem_univ x)

omit [DecidableEq β] [DecidableEq α] in
lemma sum_mul_log_hmarg : ∑ x : β × α, P x * log (hmarg P x.1) = -entropy (hmarg P) := by
  rw [entropy_eq_neg_sum, neg_neg, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  show ∑ x, P (w, x) * log (hmarg P w) = _
  rw [← Finset.sum_mul]; rfl

omit [DecidableEq β] [DecidableEq α] in
/-- **Chernoff form of the game price.** For every `t ≥ 0`,
`t · p_win - log (p_loc e^t + 1 - p_loc) ≤ log |α| + H(W) - H(X, W)`. -/
theorem game_price_chernoff (hP : IsDist P) (hf : IsBit f) (ploc : ℝ) (hploc : 0 ≤ ploc)
    (hfrac : ∀ w, ∑ x, f w x ≤ ploc * Fintype.card α) (t : ℝ) (ht : 0 ≤ t) :
    t * winProb P f - log (ploc * exp t + 1 - ploc) ≤
      log (Fintype.card α) + entropy (hmarg P) - entropy P := by
  have hne : Nonempty (β × α) := by
    by_contra h; rw [not_nonempty_iff] at h; have := hP.2; simp at this
  have hα : (0 : ℝ) < Fintype.card α := by
    obtain ⟨⟨_, x⟩⟩ := hne; exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  have het : 1 ≤ exp t := Real.one_le_exp ht
  set Z := ploc * exp t + 1 - ploc with hZ
  have hZpos : 0 < Z := by nlinarith
  have hexpf : ∀ w x, exp (t * f w x) = 1 + (exp t - 1) * f w x := by
    intro w x; rcases hf w x with h | h <;> simp [h]
  let q : β × α → ℝ := fun y => hmarg P y.1 * (1 / Fintype.card α) * (exp (t * f y.1 y.2) / Z)
  have hq0 : ∀ y, 0 ≤ q y := fun y =>
    mul_nonneg (mul_nonneg ((hmarg_isDist P hP).1 _) (by positivity)) (by positivity)
  have hq1 : ∑ y, q y ≤ 1 := by
    rw [Fintype.sum_prod_type]
    have hw : ∀ w, ∑ x, q (w, x) ≤ hmarg P w := by
      intro w
      have hsum : ∑ x, exp (t * f w x) ≤ Fintype.card α * Z := by
        simp_rw [hexpf, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left (hfrac w) (by linarith : (0 : ℝ) ≤ exp t - 1)
        rw [hZ]; nlinarith
      have : ∑ x, q (w, x) = hmarg P w * ((∑ x, exp (t * f w x)) / (Fintype.card α * Z)) := by
        simp only [q, ← Finset.mul_sum, ← Finset.sum_div]; field_simp
      rw [this]
      have hfr : (∑ x, exp (t * f w x)) / (Fintype.card α * Z) ≤ 1 :=
        (div_le_one (by positivity)).mpr hsum
      nlinarith [(hmarg_isDist P hP).1 w]
    calc ∑ w, ∑ x, q (w, x) ≤ ∑ w, hmarg P w := Finset.sum_le_sum (fun w _ => hw w)
      _ = 1 := (hmarg_isDist P hP).2
  have hsupp : ∀ y, 0 < P y → 0 < q y := by
    rintro ⟨w, x⟩ hy
    have hW := lt_of_lt_of_le hy (le_hmarg P hP w x)
    exact mul_pos (mul_pos hW (by positivity)) (by positivity)
  have g := gibbs P q hP hq0 hq1 hsupp
  have hlog : ∀ y : β × α, P y * log (q y) =
      P y * log (hmarg P y.1) + P y * (-log (Fintype.card α)) + t * (P y * f y.1 y.2) - P y * log Z := by
    rintro ⟨w, x⟩
    rcases (hP.1 (w, x)).lt_or_eq with hy | hy
    · have hW := lt_of_lt_of_le hy (le_hmarg P hP w x)
      simp only [q]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) hZpos.ne', Real.log_exp, one_div, Real.log_inv]
      ring
    · rw [← hy]; simp
  rw [Finset.sum_congr rfl (fun y _ => hlog y)] at g
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at g
  rw [sum_mul_log_hmarg, hP.2] at g
  unfold winProb
  linarith

/-- The optimal `t` turns the Chernoff form into the binary divergence: for `0 < p_loc ≤ p < 1`, with
`e^t = p (1 - p_loc) / ((1 - p) p_loc)`, `t p - log (p_loc e^t + 1 - p_loc) = D(p ‖ p_loc)`. -/
lemma chernoff_opt {ploc p : ℝ} (h0 : 0 < ploc) (hle : ploc ≤ p) (h1 : p < 1) :
    let t := log (p * (1 - ploc) / ((1 - p) * ploc))
    0 ≤ t ∧ t * p - log (ploc * exp t + 1 - ploc) = binKL p ploc := by
  intro t
  have hp : 0 < p := lt_of_lt_of_le h0 hle
  have hploc1 : ploc < 1 := lt_of_le_of_lt hle h1
  have harg : 0 < p * (1 - ploc) / ((1 - p) * ploc) := by
    apply div_pos <;> nlinarith
  refine ⟨Real.log_nonneg ?_, ?_⟩
  · rw [le_div_iff₀ (by nlinarith)]; nlinarith
  · have het : exp t = p * (1 - ploc) / ((1 - p) * ploc) := Real.exp_log harg
    have hZ : ploc * exp t + 1 - ploc = (1 - ploc) / (1 - p) := by
      rw [het]; field_simp; ring
    rw [hZ]
    simp only [t, binKL]
    rw [Real.log_div (by nlinarith) (by nlinarith), Real.log_mul (by linarith) (by linarith),
      Real.log_mul (by linarith) h0.ne', Real.log_div hp.ne' h0.ne',
      Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
    ring

omit [DecidableEq β] [DecidableEq α] in
/-- **The game price as a divergence**: `I(X ; W) ≥ D(p_win ‖ p_loc)` for `0 < p_loc ≤ p ≤ p_win`, `p < 1`. -/
theorem game_price_kl (hP : IsDist P) (hf : IsBit f) (ploc : ℝ) (h0 : 0 < ploc)
    (hfrac : ∀ w, ∑ x, f w x ≤ ploc * Fintype.card α) (p : ℝ) (hle : ploc ≤ p) (h1 : p < 1)
    (hwin : p ≤ winProb P f) :
    binKL p ploc ≤ log (Fintype.card α) + entropy (hmarg P) - entropy P := by
  obtain ⟨ht, heq⟩ := chernoff_opt h0 hle h1
  have := game_price_chernoff P f hP hf ploc h0.le hfrac _ ht
  have hmono := mul_le_mul_of_nonneg_left hwin ht
  linarith

omit [DecidableEq β] [DecidableEq α] in
/-- **Perfect play**: if the game is always won, `I(X ; W) ≥ log (1 / p_loc)`. -/
theorem game_price_perfect (hP : IsDist P) (hf : IsBit f) (ploc : ℝ) (h0 : 0 < ploc)
    (hfrac : ∀ w, ∑ x, f w x ≤ ploc * Fintype.card α) (hwin : 1 ≤ winProb P f) :
    -log ploc ≤ log (Fintype.card α) + entropy (hmarg P) - entropy P := by
  have hne : Nonempty (β × α) := by
    by_contra h; rw [not_nonempty_iff] at h; have := hP.2; simp at this
  have hα : (0 : ℝ) < Fintype.card α := by
    obtain ⟨⟨_, x⟩⟩ := hne; exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  have hf1 : ∀ w x, f w x ≤ 1 := fun w x => by rcases hf w x with h | h <;> simp [h]
  -- all the mass sits on winning cells
  have hzero : ∀ y : β × α, P y * (1 - f y.1 y.2) = 0 := by
    have hnn : ∀ y ∈ (Finset.univ : Finset (β × α)), 0 ≤ P y * (1 - f y.1 y.2) :=
      fun y _ => mul_nonneg (hP.1 y) (by linarith [hf1 y.1 y.2])
    have hs : ∑ y, P y * (1 - f y.1 y.2) = 0 := by
      have : ∑ y, P y * (1 - f y.1 y.2) = 1 - winProb P f := by
        unfold winProb; simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hP.2]
      have hle : ∑ y, P y * (1 - f y.1 y.2) ≥ 0 := Finset.sum_nonneg hnn
      linarith
    intro y; exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs y (Finset.mem_univ y)
  let q : β × α → ℝ := fun y => hmarg P y.1 * (f y.1 y.2 / (ploc * Fintype.card α))
  have hq0 : ∀ y, 0 ≤ q y := fun y =>
    mul_nonneg ((hmarg_isDist P hP).1 _) (div_nonneg (by rcases hf y.1 y.2 with h | h <;> simp [h])
      (by positivity))
  have hq1 : ∑ y, q y ≤ 1 := by
    rw [Fintype.sum_prod_type]
    have hw : ∀ w, ∑ x, q (w, x) ≤ hmarg P w := by
      intro w
      have : ∑ x, q (w, x) = hmarg P w * ((∑ x, f w x) / (ploc * Fintype.card α)) := by
        simp only [q, ← Finset.mul_sum, ← Finset.sum_div]
      rw [this]
      nlinarith [(hmarg_isDist P hP).1 w, (div_le_one (by positivity)).mpr (hfrac w)]
    calc ∑ w, ∑ x, q (w, x) ≤ ∑ w, hmarg P w := Finset.sum_le_sum (fun w _ => hw w)
      _ = 1 := (hmarg_isDist P hP).2
  have hsupp : ∀ y, 0 < P y → 0 < q y := by
    rintro ⟨w, x⟩ hy
    have hfx : f w x = 1 := by
      have := hzero (w, x); rcases hf w x with h | h
      · simp [h] at this; linarith
      · exact h
    have hW := lt_of_lt_of_le hy (le_hmarg P hP w x)
    simp only [q, hfx]; positivity
  have g := gibbs P q hP hq0 hq1 hsupp
  have hlog : ∀ y : β × α, P y * log (q y) =
      P y * log (hmarg P y.1) - P y * log ploc - P y * log (Fintype.card α) := by
    rintro ⟨w, x⟩
    rcases (hP.1 (w, x)).lt_or_eq with hy | hy
    · have hfx : f w x = 1 := by
        have := hzero (w, x); rcases hf w x with h | h
        · simp [h] at this; linarith
        · exact h
      have hW := lt_of_lt_of_le hy (le_hmarg P hP w x)
      simp only [q, hfx]
      rw [Real.log_mul hW.ne' (by positivity), one_div, Real.log_inv, Real.log_mul h0.ne' hα.ne']
      ring
    · rw [← hy]; simp
  rw [Finset.sum_congr rfl (fun y _ => hlog y)] at g
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at g
  rw [sum_mul_log_hmarg, hP.2] at g
  linarith

end Game

/-! ## Trials in a world -/

section World

variable {β α : Type*} [Fintype β] [Fintype α] [DecidableEq β] [DecidableEq α] {M : ℕ}

omit [DecidableEq β] [DecidableEq α] in
/-- The entropy of the uniform distribution on a finite type is `log` of its size. -/
lemma entropy_uniform (u : α → ℝ) (hu : ∀ x, u x = 1 / Fintype.card α) (hα : 0 < Fintype.card α) :
    entropy u = log (Fintype.card α) := by
  unfold entropy
  simp only [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, negMulLog]
  rw [one_div, Real.log_inv]
  field_simp

omit [DecidableEq β] in
/-- **Game trials are paid from the entropy deficit.** In a world split into the setting blocks of `M` trials of a
game (settings uniform on `α`, outcomes reading only the trial's own settings and the rest `W`, so that the win
indicator of trial `m` is a function `f m w x`), if no strategy wins more than a fraction `p_loc` of the settings and
every trial is won with probability at least `p` (`p_loc ≤ p < 1`), then `M · D(p ‖ p_loc) ≤ log |Ω| - H(p)`. -/
theorem game_trials_le_deficit (pr : β × (Fin M → α) → ℝ) (hpr : IsDist pr)
    (hunif : ∀ m x, margZ pr m x = 1 / Fintype.card α)
    (f : Fin M → β → α → ℝ) (hf : ∀ m, IsBit (f m)) (ploc : ℝ) (h0 : 0 < ploc)
    (hfrac : ∀ m w, ∑ x, f m w x ≤ ploc * Fintype.card α) (p : ℝ) (hle : ploc ≤ p) (h1 : p < 1)
    (hwin : ∀ m, p ≤ winProb (margZW pr m) (f m)) :
    M * binKL p ploc ≤ deficit pr := by
  refine bell_trials_le_deficit pr hpr _ (fun m => ?_)
  have hW : hmarg (margZW pr m) = margW pr := funext (fun w => sum_margZW_snd pr m w)
  have hα : 0 < Fintype.card α := by
    have hne : Nonempty (β × (Fin M → α)) := by
      by_contra h; rw [not_nonempty_iff] at h; have := hpr.2; simp at this
    obtain ⟨⟨_, z⟩⟩ := hne; exact Fintype.card_pos_iff.mpr ⟨z m⟩
  have hZ : entropy (margZ pr m) = log (Fintype.card α) := entropy_uniform _ (hunif m) hα
  have h := game_price_kl (margZW pr m) (f m) (margZW_isDist pr hpr m) (hf m) ploc h0 (hfrac m) p hle h1
    (hwin m)
  rw [hW] at h
  unfold mutualInfo; rw [hZ]; exact h

omit [DecidableEq β] in
/-- **Perfect trials.** If every trial is always won, `M · log (1 / p_loc) ≤ log |Ω| - H(p)`. -/
theorem game_trials_perfect_le_deficit (pr : β × (Fin M → α) → ℝ) (hpr : IsDist pr)
    (hunif : ∀ m x, margZ pr m x = 1 / Fintype.card α)
    (f : Fin M → β → α → ℝ) (hf : ∀ m, IsBit (f m)) (ploc : ℝ) (h0 : 0 < ploc)
    (hfrac : ∀ m w, ∑ x, f m w x ≤ ploc * Fintype.card α)
    (hwin : ∀ m, 1 ≤ winProb (margZW pr m) (f m)) :
    M * (-log ploc) ≤ deficit pr := by
  refine bell_trials_le_deficit pr hpr _ (fun m => ?_)
  have hW : hmarg (margZW pr m) = margW pr := funext (fun w => sum_margZW_snd pr m w)
  have hα : 0 < Fintype.card α := by
    have hne : Nonempty (β × (Fin M → α)) := by
      by_contra h; rw [not_nonempty_iff] at h; have := hpr.2; simp at this
    obtain ⟨⟨_, z⟩⟩ := hne; exact Fintype.card_pos_iff.mpr ⟨z m⟩
  have hZ : entropy (margZ pr m) = log (Fintype.card α) := entropy_uniform _ (hunif m) hα
  have h := game_price_perfect (margZW pr m) (f m) (margZW_isDist pr hpr m) (hf m) ploc h0 (hfrac m) (hwin m)
  rw [hW] at h
  unfold mutualInfo; rw [hZ]; exact h

end World

/-! ## The three-party GHZ game -/

section GHZ

variable {β : Type*} [Fintype β] [DecidableEq β] {M : ℕ}

/-- The four GHZ setting triples `(0,0,1), (0,1,0), (1,0,0), (1,1,1)`, indexed by `Fin 4`, with the Mermin sign
`+, +, +, -`. -/
def ghzSetting : Fin 4 → Fin 2 × Fin 2 × Fin 2 := ![(0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 1)]
def ghzSign : Fin 4 → ℝ := ![1, 1, 1, -1]

/-- Win indicator of the local deterministic strategy `(a, b, c)` at hidden value `w` and GHZ input `k`:
`1` if `sign · a b c = 1`. -/
noncomputable def ghzWin (a b c : Fin 2 → β → ℝ) (w : β) (k : Fin 4) : ℝ :=
  (1 + ghzSign k * a (ghzSetting k).1 w * b (ghzSetting k).2.1 w * c (ghzSetting k).2.2 w) / 2

omit [Fintype β] [DecidableEq β] in
lemma ghzWin_isBit {a b c : Fin 2 → β → ℝ} (ha : IsPM a) (hb : IsPM b) (hc : IsPM c) : IsBit (ghzWin a b c) := by
  intro w k
  have hs : ghzSign k = 1 ∨ ghzSign k = -1 := by fin_cases k <;> simp [ghzSign]
  unfold ghzWin
  rcases hs with hs | hs <;> rcases ha ((ghzSetting k).1) w with h1 | h1 <;>
    rcases hb ((ghzSetting k).2.1) w with h2 | h2 <;> rcases hc ((ghzSetting k).2.2) w with h3 | h3 <;>
    simp [hs, h1, h2, h3]

omit [Fintype β] [DecidableEq β] in
set_option linter.unusedTactic false in
/-- **The GHZ paradox, deterministic form**: every local deterministic strategy loses at one or more of the four
GHZ inputs, so it wins at most three of them. -/
lemma ghz_loses_one {a b c : Fin 2 → β → ℝ} (ha : IsPM a) (hb : IsPM b) (hc : IsPM c) (w : β) :
    ∑ k, ghzWin a b c w k ≤ 3 := by
  simp only [Fin.sum_univ_four, ghzWin, ghzSign, ghzSetting]
  rcases ha 0 w with a0 | a0 <;> rcases ha 1 w with a1 | a1 <;> rcases hb 0 w with b0 | b0 <;>
    rcases hb 1 w with b1 | b1 <;> rcases hc 0 w with c0 | c0 <;> rcases hc 1 w with c1 | c1 <;>
    simp [a0, a1, b0, b1, c0, c1] <;> norm_num

omit [DecidableEq β] in
/-- **The measurement-dependence cost of perfect GHZ trials.** In a world whose `M` three-party GHZ trials have
uniform settings over the four GHZ inputs, local deterministic outcomes reading only the trial's own settings and the
rest, and are always won: `M · log (4/3) ≤ log |Ω| - H(p)` (0.415 bits per trial). -/
theorem ghz_trials_le_deficit (pr : β × (Fin M → Fin 4) → ℝ) (hpr : IsDist pr)
    (hunif : ∀ m k, margZ pr m k = 1 / 4)
    (a b c : Fin M → Fin 2 → β → ℝ) (ha : ∀ m, IsPM (a m)) (hb : ∀ m, IsPM (b m)) (hc : ∀ m, IsPM (c m))
    (hwin : ∀ m, 1 ≤ winProb (margZW pr m) (ghzWin (a m) (b m) (c m))) :
    M * log (4 / 3) ≤ deficit pr := by
  have h := game_trials_perfect_le_deficit pr hpr (by simpa using hunif) (fun m => ghzWin (a m) (b m) (c m))
    (fun m => ghzWin_isBit (ha m) (hb m) (hc m)) (3 / 4) (by norm_num)
    (fun m w => by simpa using (show ∑ k, ghzWin (a m) (b m) (c m) w k ≤ 3 / 4 * 4 by
      linarith [ghz_loses_one (ha m) (hb m) (hc m) w])) hwin
  have : -log (3 / 4 : ℝ) = log (4 / 3) := by
    rw [← Real.log_inv]; norm_num
  rwa [this] at h

end GHZ

end CorrelationBudget

namespace CorrelationBudget

open Real Finset

section GHZMacrostate

variable {β : Type*} [Fintype β] [DecidableEq β] {M : ℕ}

/-- **Perfect GHZ trials from a uniform start on a macrostate**: `M · log (4/3) ≤ log |Ω| - log |Γ|`. -/
theorem ghz_trials_le_macrostate (Γ : Finset (β × (Fin M → Fin 4))) (hΓ : Γ.Nonempty)
    (hunif : ∀ m k, margZ (uniformOn Γ) m k = 1 / 4)
    (a b c : Fin M → Fin 2 → β → ℝ) (ha : ∀ m, IsPM (a m)) (hb : ∀ m, IsPM (b m)) (hc : ∀ m, IsPM (c m))
    (hwin : ∀ m, 1 ≤ winProb (margZW (uniformOn Γ) m) (ghzWin (a m) (b m) (c m))) :
    M * log (4 / 3) ≤ log (Fintype.card (β × (Fin M → Fin 4))) - log Γ.card := by
  have h := ghz_trials_le_deficit (uniformOn Γ) (uniformOn_isDist Γ hΓ) hunif a b c ha hb hc hwin
  rwa [deficit_uniformOn Γ hΓ] at h

end GHZMacrostate

end CorrelationBudget
