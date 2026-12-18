/-
Copyright (c) 2026. Released under the MIT license.

# Counting the configurations of one world that win `M` adaptive trials

The deficit bounds of `CorrelationBudget` and `GamePrice` are statements about a probability distribution over
initial configurations. This module counts configurations instead. A world's configuration space is
`Ω = W × X^M`: a register `w ∈ W` and the settings `x₁, …, x_M` of `M` trials. Trial `m` wins or loses according to
`f m w x ∈ {0, 1}`, which may read the register and the settings of trials `1, …, m` (so a strategy may depend on all
earlier settings: the memory loophole). Suppose that, given the register and the earlier settings, trial `m` wins on
at most a fraction `p_loc` of its own setting values. Then the configurations on which the trials win at a rate of
at least `p_win ≥ p_loc` number at most

  `|E| ≤ |Ω| · exp (-M · D(p_win ‖ p_loc))`                                           (`world_count_le`),

so `M · D(p_win ‖ p_loc) ≤ log |Ω| - log |E|` (`world_count_log`), and a macrostate all of whose configurations reach
that rate has deficit at least `M · D(p_win ‖ p_loc)` (`world_macrostate_le`). This is Theorem 5.1(1) of
`notes/NOTE_mixed_quantum_price.md` (Neon). The proof is the exponential-moment bound of Bell-test statistics with
memory: `∑ₓ ∏ₘ (lo + (hi - lo) fₘ) ≤ (|X| (lo + (hi - lo) p_loc))^M` by induction over trials
(`sum_prod_adaptive_le`), then Markov's inequality with the optimal Chernoff parameter. For CHSH (`p_loc = 3/4`) and
the three-party GHZ game (`p_loc = 3/4`) with strategies that read earlier settings, see `chsh_memory_count_le` and
`ghz_memory_count_le`. Entropies are in nats.
-/
import BellCeilings.GamePrice

namespace CorrelationBudget

open Real Finset

section Adaptive

variable {X : Type*} [Fintype X]

/-- Trial `m`'s indicator reads only the settings of trials `0, …, m`. -/
def Causal {M : ℕ} (f : Fin M → (Fin M → X) → ℝ) : Prop :=
  ∀ m x y, (∀ j, j ≤ m → x j = y j) → f m x = f m y

/-- Whatever the other settings, trial `m` wins for at most a fraction `p` of its own setting values. -/
def LocalFrac {M : ℕ} (f : Fin M → (Fin M → X) → ℝ) (p : ℝ) : Prop :=
  ∀ m x, ∑ a, f m (Function.update x m a) ≤ p * Fintype.card X

/-- **Exponential moment of adaptive trials.** For weights `0 ≤ lo ≤ hi`,
`∑ₓ ∏ₘ (lo + (hi - lo) fₘ(x)) ≤ (|X| (lo + (hi - lo) p))^M`. -/
theorem sum_prod_adaptive_le {lo hi p : ℝ} (hlo : 0 ≤ lo) (hhi : lo ≤ hi) (hp : 0 ≤ p) :
    ∀ (M : ℕ) (f : Fin M → (Fin M → X) → ℝ), (∀ m x, 0 ≤ f m x) → Causal f → LocalFrac f p →
      ∑ x : Fin M → X, ∏ m, (lo + (hi - lo) * f m x) ≤ (Fintype.card X * (lo + (hi - lo) * p)) ^ M := by
  intro M
  induction M with
  | zero => intro f _ _ _; simp
  | succ M ih =>
    intro f hf0 hc hl
    have hd : 0 ≤ hi - lo := sub_nonneg.mpr hhi
    have hB0 : 0 ≤ (Fintype.card X : ℝ) * (lo + (hi - lo) * p) := by positivity
    have hw0 : ∀ m x, 0 ≤ lo + (hi - lo) * f m x := fun m x => by
      have := mul_nonneg hd (hf0 m x); linarith
    -- the first trial's indicator depends only on the first setting
    let φ : X → ℝ := fun a => f 0 (Fin.cons a (fun _ => a))
    have hφ : ∀ (y : Fin (M + 1) → X), f 0 y = φ (y 0) := by
      intro y
      apply hc
      intro j hj
      have : j = 0 := Fin.le_zero_iff.mp hj
      subst this; simp
    -- the remaining trials, for each first setting
    let g : X → Fin M → (Fin M → X) → ℝ := fun a m x' => f m.succ (Fin.cons a x')
    have hgc : ∀ a, Causal (g a) := by
      intro a m x' y' hxy
      apply hc
      intro i hi
      induction i using Fin.cases with
      | zero => simp
      | succ j => simp [hxy j (Fin.succ_le_succ_iff.mp hi)]
    have hgl : ∀ a, LocalFrac (g a) p := by
      intro a m x'
      simp only [g]
      simp_rw [Fin.cons_update]
      exact hl m.succ (Fin.cons a x')
    have hsplit : ∑ x : Fin (M + 1) → X, ∏ m, (lo + (hi - lo) * f m x) =
        ∑ a, (lo + (hi - lo) * φ a) * ∑ x' : Fin M → X, ∏ m, (lo + (hi - lo) * g a m x') := by
      rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (M + 1) => X)
        (fun q => ∏ m, (lo + (hi - lo) * f m (Fin.cons q.1 q.2))) _ (fun q => rfl)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x' _ => ?_)
      rw [Fin.prod_univ_succ, hφ]
      simp [g]
    have hfirst : ∑ a, (lo + (hi - lo) * φ a) ≤ Fintype.card X * (lo + (hi - lo) * p) := by
      rcases isEmpty_or_nonempty X with hX | ⟨⟨a0⟩⟩
      · simp
      · have h := hl 0 (fun _ => a0)
        simp_rw [hφ, Function.update_self] at h
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        nlinarith [mul_le_mul_of_nonneg_left h hd]
    rw [hsplit]
    calc ∑ a, (lo + (hi - lo) * φ a) * ∑ x' : Fin M → X, ∏ m, (lo + (hi - lo) * g a m x')
        ≤ ∑ a, (lo + (hi - lo) * φ a) * (Fintype.card X * (lo + (hi - lo) * p)) ^ M :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
            (ih (g a) (fun m x' => hf0 _ _) (hgc a) (hgl a)) (hw0 0 _))
      _ = (∑ a, (lo + (hi - lo) * φ a)) * (Fintype.card X * (lo + (hi - lo) * p)) ^ M := by
          rw [Finset.sum_mul]
      _ ≤ (Fintype.card X * (lo + (hi - lo) * p)) * (Fintype.card X * (lo + (hi - lo) * p)) ^ M :=
          mul_le_mul_of_nonneg_right hfirst (pow_nonneg hB0 _)
      _ = (Fintype.card X * (lo + (hi - lo) * p)) ^ (M + 1) := by ring

/-- **Adaptive counting bound.** The setting sequences on which `M` adaptive trials win at least `M q` times number
at most `|X|^M · exp (-M · D(q ‖ p))`, for `0 < p ≤ q ≤ 1`. -/
theorem adaptive_count_le (M : ℕ) (f : Fin M → (Fin M → X) → ℝ) (hf : ∀ m x, f m x = 0 ∨ f m x = 1)
    (hc : Causal f) (p : ℝ) (h0 : 0 < p) (hl : LocalFrac f p) (q : ℝ) (hle : p ≤ q) (h1 : q ≤ 1) :
    ((Finset.univ.filter (fun x : Fin M → X => M * q ≤ ∑ m, f m x)).card : ℝ) ≤
      (Fintype.card X : ℝ) ^ M * exp (-(M * binKL q p)) := by
  have hf0 : ∀ m x, 0 ≤ f m x := fun m x => by rcases hf m x with h | h <;> simp [h]
  set E := Finset.univ.filter (fun x : Fin M → X => M * q ≤ ∑ m, f m x) with hE
  rcases h1.lt_or_eq with h1 | h1
  · -- Chernoff with the optimal parameter
    obtain ⟨ht, heq⟩ := chernoff_opt h0 hle h1
    set t := log (q * (1 - p) / ((1 - q) * p))
    have het : 1 ≤ exp t := Real.one_le_exp ht
    set Z := 1 + (exp t - 1) * p with hZ
    have hZpos : 0 < Z := by nlinarith
    have hmom := sum_prod_adaptive_le (X := X) zero_le_one het h0.le M f hf0 hc hl
    have hprod : ∀ x : Fin M → X, ∏ m, (1 + (exp t - 1) * f m x) = exp (t * ∑ m, f m x) := by
      intro x
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl (fun m _ => ?_)
      rcases hf m x with h | h <;> simp [h]
    simp_rw [hprod] at hmom
    have hmarkov : (E.card : ℝ) * exp (t * (M * q)) ≤ ∑ x : Fin M → X, exp (t * ∑ m, f m x) := by
      calc (E.card : ℝ) * exp (t * (M * q)) = ∑ x ∈ E, exp (t * (M * q)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ E, exp (t * ∑ m, f m x) := by
            refine Finset.sum_le_sum (fun x hx => Real.exp_le_exp.mpr ?_)
            rw [hE, Finset.mem_filter] at hx
            exact mul_le_mul_of_nonneg_left hx.2 ht
        _ ≤ ∑ x : Fin M → X, exp (t * ∑ m, f m x) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (exp_pos _).le)
    have hZ' : p * exp t + 1 - p = Z := by rw [hZ]; ring
    rw [hZ'] at heq
    have hrhs : (Fintype.card X : ℝ) ^ M * exp (-(M * binKL q p)) =
        (Fintype.card X * Z) ^ M / exp (t * (M * q)) := by
      rw [← heq, show -(↑M * (t * q - log Z)) = M * log Z - t * (M * q) by ring, Real.exp_sub,
        Real.exp_natCast_mul, Real.exp_log hZpos, mul_pow, mul_div_assoc]
    rw [hrhs, le_div_iff₀ (exp_pos _)]
    linarith
  · -- perfect play: every trial is won
    subst h1
    have hmom := sum_prod_adaptive_le (X := X) (lo := 0) (hi := 1) le_rfl zero_le_one h0.le M f hf0 hc hl
    simp only [zero_add, sub_zero, one_mul] at hmom
    have hall : ∀ x ∈ E, ∏ m, f m x = 1 := by
      intro x hx
      rw [hE, Finset.mem_filter] at hx
      have hnn : ∀ m ∈ (Finset.univ : Finset (Fin M)), 0 ≤ 1 - f m x := fun m _ => by
        rcases hf m x with h | h <;> simp [h]
      have hs : ∑ m, (1 - f m x) = 0 := by
        have : ∑ m, (1 - f m x) = M - ∑ m, f m x := by
          simp [Finset.sum_sub_distrib]
        have hle0 : ∑ m, (1 - f m x) ≤ 0 := by rw [this]; linarith [hx.2]
        exact le_antisymm hle0 (Finset.sum_nonneg hnn)
      rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hs
      exact Finset.prod_eq_one (fun m hm => by linarith [hs m hm])
    have hcount : (E.card : ℝ) ≤ ∑ x : Fin M → X, ∏ m, f m x := by
      calc (E.card : ℝ) = ∑ x ∈ E, ∏ m, f m x := by
            rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun x _ _ => Finset.prod_nonneg (fun m _ => hf0 m x))
    have hkl : binKL 1 p = -log p := by simp [binKL, Real.log_inv]
    rw [hkl, show -(↑M * -log p) = M * log p by ring, Real.exp_natCast_mul, Real.exp_log h0, ← mul_pow]
    calc (E.card : ℝ) ≤ _ := hcount
      _ ≤ _ := hmom
      _ = _ := by ring

end Adaptive

section World

variable {W X : Type*} [Fintype W] [Fintype X] {M : ℕ}

/-- The configurations of `Ω = W × X^M` on which the trials win at least `M q` times. -/
noncomputable def winSet (f : Fin M → W → (Fin M → X) → ℝ) (q : ℝ) : Finset (W × (Fin M → X)) :=
  Finset.univ.filter (fun ω => M * q ≤ ∑ m, f m ω.1 ω.2)

/-- **Finite counting bound for one world** (Theorem 5.1(1) of `NOTE_mixed_quantum_price.md`). If, for every
register value, the trials are causal and each wins for at most a fraction `p` of its own setting values, then the
configurations on which the trials win at a rate of at least `q` satisfy `|E| ≤ |Ω| · exp (-M · D(q ‖ p))`. -/
theorem world_count_le (f : Fin M → W → (Fin M → X) → ℝ) (hf : ∀ m w x, f m w x = 0 ∨ f m w x = 1)
    (hc : ∀ w, Causal (fun m => f m w)) (p : ℝ) (h0 : 0 < p) (hl : ∀ w, LocalFrac (fun m => f m w) p)
    (q : ℝ) (hle : p ≤ q) (h1 : q ≤ 1) :
    ((winSet f q).card : ℝ) ≤ Fintype.card (W × (Fin M → X)) * exp (-(M * binKL q p)) := by
  have hsplit : ((winSet f q).card : ℝ) =
      ∑ w, ((Finset.univ.filter (fun x : Fin M → X => M * q ≤ ∑ m, f m w x)).card : ℝ) := by
    simp only [winSet, Finset.natCast_card_filter, Fintype.sum_prod_type]
  rw [hsplit, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  calc ∑ w, ((Finset.univ.filter (fun x : Fin M → X => M * q ≤ ∑ m, f m w x)).card : ℝ)
      ≤ ∑ _w : W, (Fintype.card X : ℝ) ^ M * exp (-(M * binKL q p)) :=
        Finset.sum_le_sum (fun w _ =>
          adaptive_count_le M (fun m => f m w) (fun m x => hf m w x) (hc w) p h0 (hl w) q hle h1)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring

/-- **The counting bound in logarithms**: `M · D(q ‖ p) ≤ log |Ω| - log |E|` whenever some configuration wins at
rate `q`. -/
theorem world_count_log (f : Fin M → W → (Fin M → X) → ℝ) (hf : ∀ m w x, f m w x = 0 ∨ f m w x = 1)
    (hc : ∀ w, Causal (fun m => f m w)) (p : ℝ) (h0 : 0 < p) (hl : ∀ w, LocalFrac (fun m => f m w) p)
    (q : ℝ) (hle : p ≤ q) (h1 : q ≤ 1) (hE : (winSet f q).Nonempty) :
    M * binKL q p ≤ log (Fintype.card (W × (Fin M → X))) - log (winSet f q).card := by
  have h := world_count_le f hf hc p h0 hl q hle h1
  have hEpos : (0 : ℝ) < (winSet f q).card := by exact_mod_cast hE.card_pos
  have hΩ : (0 : ℝ) < Fintype.card (W × (Fin M → X)) := by
    obtain ⟨ω, _⟩ := hE; exact_mod_cast Fintype.card_pos_iff.mpr ⟨ω⟩
  have := Real.log_le_log hEpos h
  rw [Real.log_mul hΩ.ne' (exp_pos _).ne', Real.log_exp] at this
  linarith

/-- **Macrostate form.** If every configuration of a macrostate `Γ` wins at rate at least `q`, a uniform start on
`Γ` has deficit at least `M · D(q ‖ p)`. -/
theorem world_macrostate_le [DecidableEq W] [DecidableEq X] (f : Fin M → W → (Fin M → X) → ℝ) (hf : ∀ m w x, f m w x = 0 ∨ f m w x = 1)
    (hc : ∀ w, Causal (fun m => f m w)) (p : ℝ) (h0 : 0 < p) (hl : ∀ w, LocalFrac (fun m => f m w) p)
    (q : ℝ) (hle : p ≤ q) (h1 : q ≤ 1) (Γ : Finset (W × (Fin M → X))) (hΓ : Γ.Nonempty)
    (hwin : ∀ ω ∈ Γ, M * q ≤ ∑ m, f m ω.1 ω.2) :
    M * binKL q p ≤ deficit (uniformOn Γ) := by
  have hsub : Γ ⊆ winSet f q := fun ω hω => by
    simp only [winSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hwin ω hω
  have hE : (winSet f q).Nonempty := hΓ.mono hsub
  have h := world_count_log f hf hc p h0 hl q hle h1 hE
  have hΓpos : (0 : ℝ) < Γ.card := by exact_mod_cast hΓ.card_pos
  have hmono : log Γ.card ≤ log (winSet f q).card :=
    Real.log_le_log hΓpos (by exact_mod_cast Finset.card_le_card hsub)
  rw [deficit_uniformOn Γ hΓ]
  linarith

end World

section Memory

variable {W X : Type*} [Fintype W] {M : ℕ}

/-- A per-trial strategy family that reads the register and only the settings of strictly earlier trials. -/
def ReadsPast {γ : Type*} (a : Fin M → γ → W × (Fin M → X) → ℝ) : Prop :=
  ∀ m s w x y, (∀ j, j < m → x j = y j) → a m s (w, x) = a m s (w, y)

omit [Fintype W] in
lemma readsPast_update {γ : Type*} {a : Fin M → γ → W × (Fin M → X) → ℝ} (ha : ReadsPast a) (m : Fin M) (s : γ)
    (w : W) (x : Fin M → X) (z : X) : a m s (w, Function.update x m z) = a m s (w, x) :=
  ha m s w _ _ (fun _j hj => Function.update_of_ne (ne_of_lt hj) _ _)

omit [Fintype W] in
lemma readsPast_causal {γ : Type*} {a : Fin M → γ → W × (Fin M → X) → ℝ} (ha : ReadsPast a) (m : Fin M) (s : γ)
    (w : W) (x y : Fin M → X) (h : ∀ j, j ≤ m → x j = y j) : a m s (w, x) = a m s (w, y) :=
  ha m s w x y (fun j hj => h j hj.le)

/-- The CHSH win bit of trial `m`, whose outcomes `a m`, `b m` read the register and earlier settings. -/
noncomputable def chshBit (a b : Fin M → Fin 2 → W × (Fin M → Fin 2 × Fin 2) → ℝ) (m : Fin M) (w : W)
    (x : Fin M → Fin 2 × Fin 2) : ℝ :=
  (1 + win (a m) (b m) (w, x) (x m)) / 2

omit [Fintype W] in
lemma chsh_bit_cases {a b : Fin 2 → W × (Fin M → Fin 2 × Fin 2) → ℝ} (ha : IsPM a) (hb : IsPM b)
    (v : W × (Fin M → Fin 2 × Fin 2)) (z : Fin 2 × Fin 2) :
    (1 + win a b v z) / 2 = 0 ∨ (1 + win a b v z) / 2 = 1 := by
  unfold win chshSign
  rcases ha z.1 v with h | h <;> rcases hb z.2 v with g | g <;> split_ifs <;> simp [h, g]

omit [Fintype W] in
set_option linter.unusedTactic false in
lemma chsh_wins_le_three {a b : Fin 2 → W × (Fin M → Fin 2 × Fin 2) → ℝ} (ha : IsPM a) (hb : IsPM b)
    (v : W × (Fin M → Fin 2 × Fin 2)) : ∑ z, (1 + win a b v z) / 2 ≤ 3 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, win, chshSign]
  rcases ha 0 v with a0 | a0 <;> rcases ha 1 v with a1 | a1 <;> rcases hb 0 v with b0 | b0 <;>
    rcases hb 1 v with b1 | b1 <;> simp [a0, a1, b0, b1] <;> norm_num

/-- **CHSH with memory.** If each trial's outcomes are `±1`-valued and read only the register and earlier settings,
the configurations of `Ω = W × ({0,1}²)^M` on which the CHSH game is won at a rate of at least `q ≥ 3/4` number at
most `|Ω| · exp (-M · D(q ‖ 3/4))`. -/
theorem chsh_memory_count_le (a b : Fin M → Fin 2 → W × (Fin M → Fin 2 × Fin 2) → ℝ)
    (ha : ∀ m, IsPM (a m)) (hb : ∀ m, IsPM (b m)) (hap : ReadsPast a) (hbp : ReadsPast b)
    (q : ℝ) (hle : 3 / 4 ≤ q) (h1 : q ≤ 1) :
    ((winSet (chshBit a b) q).card : ℝ) ≤
      Fintype.card (W × (Fin M → Fin 2 × Fin 2)) * exp (-(M * binKL q (3 / 4))) := by
  refine world_count_le (chshBit a b) (fun m w x => chsh_bit_cases (ha m) (hb m) _ _) ?_ (3 / 4) (by norm_num)
    ?_ q hle h1
  · intro w m x y h
    have hm : x m = y m := h m le_rfl
    simp only [chshBit, win, hm, readsPast_causal hap m _ w x y h, readsPast_causal hbp m _ w x y h]
  · intro w m x
    have : ∀ z, chshBit a b m w (Function.update x m z) = (1 + win (a m) (b m) (w, x) z) / 2 := by
      intro z
      simp only [chshBit, win, Function.update_self, readsPast_update hap, readsPast_update hbp]
    simp_rw [this]
    have h3 := chsh_wins_le_three (ha m) (hb m) (w, x)
    simp only [Fintype.card_prod, Fintype.card_fin]
    norm_num
    linarith

/-- The GHZ win bit of trial `m`, whose outcomes read the register and earlier settings. -/
noncomputable def ghzBit (a b c : Fin M → Fin 2 → W × (Fin M → Fin 4) → ℝ) (m : Fin M) (w : W)
    (x : Fin M → Fin 4) : ℝ :=
  ghzWin (a m) (b m) (c m) (w, x) (x m)

/-- **GHZ with memory.** The configurations on which the three-party GHZ game is won at a rate of at least
`q ≥ 3/4` number at most `|Ω| · exp (-M · D(q ‖ 3/4))`; always winning leaves at most `|Ω| · (3/4)^M`. -/
theorem ghz_memory_count_le (a b c : Fin M → Fin 2 → W × (Fin M → Fin 4) → ℝ)
    (ha : ∀ m, IsPM (a m)) (hb : ∀ m, IsPM (b m)) (hc : ∀ m, IsPM (c m))
    (hap : ReadsPast a) (hbp : ReadsPast b) (hcp : ReadsPast c) (q : ℝ) (hle : 3 / 4 ≤ q) (h1 : q ≤ 1) :
    ((winSet (ghzBit a b c) q).card : ℝ) ≤
      Fintype.card (W × (Fin M → Fin 4)) * exp (-(M * binKL q (3 / 4))) := by
  refine world_count_le (ghzBit a b c) (fun m w x => ghzWin_isBit (ha m) (hb m) (hc m) _ _) ?_ (3 / 4)
    (by norm_num) ?_ q hle h1
  · intro w m x y h
    have hm : x m = y m := h m le_rfl
    simp only [ghzBit, ghzWin, hm, readsPast_causal hap m _ w x y h, readsPast_causal hbp m _ w x y h,
      readsPast_causal hcp m _ w x y h]
  · intro w m x
    have : ∀ k, ghzBit a b c m w (Function.update x m k) = ghzWin (a m) (b m) (c m) (w, x) k := by
      intro k
      simp only [ghzBit, ghzWin, Function.update_self, readsPast_update hap, readsPast_update hbp,
        readsPast_update hcp]
    simp_rw [this]
    have h3 := ghz_loses_one (ha m) (hb m) (hc m) (w, x)
    simp only [Fintype.card_fin]
    norm_num
    linarith

end Memory

end CorrelationBudget
