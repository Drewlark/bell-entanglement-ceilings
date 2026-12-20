/-
Copyright (c) 2026. Released under the MIT license.

# The correlation budget of a world is bounded by its entropy deficit

A deterministic world with finitely many configurations `Ω` and a distribution `p` on its states has entropy
deficit `log |Ω| - H(p)` (in nats). A reversible rule (a bijection of `Ω`) leaves the deficit unchanged, and noise
(any doubly stochastic map) can only lower it.

Split the configuration into the setting blocks `Z₀, …, Z_{M-1}` of `M` Bell trials and the rest `W`, so that
`Ω = β × (Fin M → α)`. If every outcome of trial `m` depends only on that trial's own settings and on `W`, then `W` is
a hidden variable for every trial, and the measurement dependence the trials use is the mutual information
`I(Z_m ; W)`. The main theorem bounds the total:

  `∑ m, I(Z_m ; W) ≤ log |Ω| - H(p)`.

No independence between trials is needed. What is needed is that no outcome reads another trial's settings:
otherwise two independent settings and `W = X₁ ⊕ X₂` make each trial look fully measurement-dependent on one bit of
correlation.

With `I_min(S)` the least mutual information a trial at CHSH value `S` needs (`notes/PROOF_feasibility.md`, F1.4;
0.0463 bits ≈ 0.0321 nats at `2√2`), a reversible world can run at most `deficit / I_min(S)` such trials:
`bell_trials_le_deficit`. The value of `I_min` is a hypothesis here; for CHSH it is proved in `SuperdeterministicPrice.lean`, which gives the
unconditional count `chsh_trials_le_deficit`.

All entropies are Shannon entropies in nats of finitely supported weight functions.
-/
import Mathlib

open Real Finset

namespace CorrelationBudget

/-! ## Entropy of a finite distribution -/

/-- Shannon entropy (nats) of a weight function on a finite type. -/
noncomputable def entropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ := ∑ i, negMulLog (p i)

/-- A probability distribution on a finite type. -/
def IsDist {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

lemma entropy_eq_neg_sum {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    entropy p = -∑ i, p i * log (p i) := by
  simp [entropy, negMulLog, Finset.sum_neg_distrib, neg_mul]

/-- **Gibbs' inequality.** For a distribution `p` and a sub-distribution `q` that is positive wherever `p` is,
`∑ p log q ≤ ∑ p log p`. -/
theorem gibbs {ι : Type*} [Fintype ι] (p q : ι → ℝ) (hp : IsDist p) (hq : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i, q i ≤ 1) (hsupp : ∀ i, 0 < p i → 0 < q i) :
    ∑ i, p i * log (q i) ≤ -entropy p := by
  rw [entropy_eq_neg_sum, neg_neg]
  have key : ∀ i, p i * log (q i) - p i * log (p i) ≤ q i - p i := by
    intro i
    rcases (hp.1 i).lt_or_eq with hpi | hpi
    · have hqi := hsupp i hpi
      have h := Real.log_le_sub_one_of_pos (div_pos hqi hpi)
      rw [Real.log_div hqi.ne' hpi.ne'] at h
      have h2 := mul_le_mul_of_nonneg_left h hpi.le
      have h3 : p i * (q i / p i - 1) = q i - p i := by field_simp
      nlinarith [h2, h3]
    · rw [← hpi]; simp [hq i]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => key i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp.2] at hsum
  linarith

/-- The entropy of a distribution is at most the log of the number of states. -/
theorem entropy_le_log_card {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : IsDist p) :
    entropy p ≤ log (Fintype.card ι) := by
  have hcard : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := hp.2
      simp at this
    exact_mod_cast Fintype.card_pos
  have g := gibbs p (fun _ => 1 / (Fintype.card ι : ℝ)) hp (fun _ => by positivity)
    (by simp [Finset.card_univ, hcard.ne']) (fun _ _ => by positivity)
  rw [← Finset.sum_mul, hp.2, one_mul, one_div, Real.log_inv] at g
  linarith

/-- A reversible rule (a bijection of the states) does not change the entropy. -/
theorem entropy_comp_equiv {ι : Type*} [Fintype ι] (p : ι → ℝ) (e : ι ≃ ι) :
    entropy (p ∘ e) = entropy p := by
  unfold entropy
  exact Equiv.sum_comp e (fun i => negMulLog (p i))

/-- Noise that is doubly stochastic (`T j i ≥ 0`, rows and columns summing to one) never lowers the entropy. -/
theorem entropy_le_bistochastic {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (T : ι → ι → ℝ) (hT : ∀ j i, 0 ≤ T j i) (hrow : ∀ j, ∑ i, T j i = 1) (hcol : ∀ i, ∑ j, T j i = 1) :
    entropy p ≤ entropy (fun j => ∑ i, T j i * p i) := by
  unfold entropy
  have hj : ∀ j, ∑ i, T j i * negMulLog (p i) ≤ negMulLog (∑ i, T j i * p i) := by
    intro j
    have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := T j) (p := p)
      (fun i _ => hT j i) (hrow j) (fun i _ => Set.mem_Ici.mpr (hp i))
    simpa [smul_eq_mul] using this
  calc ∑ i, negMulLog (p i) = ∑ i, (∑ j, T j i) * negMulLog (p i) := by simp [hcol]
    _ = ∑ j, ∑ i, T j i * negMulLog (p i) := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ ≤ ∑ j, negMulLog (∑ i, T j i * p i) := Finset.sum_le_sum (fun j _ => hj j)

/-! ## The entropy deficit -/

/-- Entropy deficit `log |Ω| - H(p)` in nats: how far the state is from heat death. -/
noncomputable def deficit {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ := log (Fintype.card ι) - entropy p

theorem deficit_nonneg {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : IsDist p) : 0 ≤ deficit p := by
  unfold deficit; linarith [entropy_le_log_card p hp]

/-- The deficit is conserved by a reversible rule. -/
theorem deficit_comp_equiv {ι : Type*} [Fintype ι] (p : ι → ℝ) (e : ι ≃ ι) :
    deficit (p ∘ e) = deficit p := by
  unfold deficit; rw [entropy_comp_equiv]

/-- **An injective map into a larger space raises the deficit for free.** Pushing `p` forward along an injective
`f : ι → κ` keeps its entropy, so the deficit grows by `log |κ| - log |ι|`. A reversible rule on a fixed state space
conserves the deficit (`deficit_comp_equiv`); an expanding space of states does not (Layzer; Frautschi). -/
theorem deficit_embed {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (p : ι → ℝ) (f : ι → κ)
    (hf : Function.Injective f) :
    deficit (fun k => ∑ i, if f i = k then p i else 0) =
      deficit p + (log (Fintype.card κ) - log (Fintype.card ι)) := by
  have hent : entropy (fun k => ∑ i, if f i = k then p i else 0) = entropy p := by
    unfold entropy
    have hk : ∀ k, negMulLog (∑ i, if f i = k then p i else 0) = ∑ i, if f i = k then negMulLog (p i) else 0 := by
      intro k
      by_cases h : ∃ i, f i = k
      · obtain ⟨i₀, hi₀⟩ := h
        have hsum : ∀ g : ι → ℝ, (∑ i, if f i = k then g i else 0) = g i₀ := by
          intro g
          rw [Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro i _ hne
            have : f i ≠ k := fun h' => hne (hf (h'.trans hi₀.symm))
            simp [this]
          · simp
        rw [hsum p, hsum (fun i => negMulLog (p i))]
      · push Not at h
        simp [h]
    simp_rw [hk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  unfold deficit
  rw [hent]
  ring

/-- Doubly stochastic noise can only spend the deficit. -/
theorem deficit_bistochastic_le {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (T : ι → ι → ℝ) (hT : ∀ j i, 0 ≤ T j i) (hrow : ∀ j, ∑ i, T j i = 1) (hcol : ∀ i, ∑ j, T j i = 1) :
    deficit (fun j => ∑ i, T j i * p i) ≤ deficit p := by
  unfold deficit; linarith [entropy_le_bistochastic p hp T hT hrow hcol]

/-! ## A uniform start on a macrostate

The Boltzmann form of a low-entropy start: the initial distribution is uniform on a macrostate `Γ ⊆ Ω`. Its deficit
is `log (|Ω| / |Γ|)`, the entropy gap between the macrostate and equilibrium (`Γ = Ω` gives zero). -/

/-- The uniform distribution on a finite set `Γ` of configurations. -/
noncomputable def uniformOn {ι : Type*} [DecidableEq ι] (Γ : Finset ι) : ι → ℝ :=
  fun i => if i ∈ Γ then 1 / (Γ.card : ℝ) else 0

lemma uniformOn_isDist {ι : Type*} [Fintype ι] [DecidableEq ι] (Γ : Finset ι) (hΓ : Γ.Nonempty) : IsDist (uniformOn Γ) := by
  classical
  have hc : (0 : ℝ) < Γ.card := by exact_mod_cast hΓ.card_pos
  refine ⟨fun i => by unfold uniformOn; split_ifs <;> positivity, ?_⟩
  unfold uniformOn
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

lemma entropy_uniformOn {ι : Type*} [Fintype ι] [DecidableEq ι] (Γ : Finset ι) (hΓ : Γ.Nonempty) :
    entropy (uniformOn Γ) = log Γ.card := by
  have hc : (0 : ℝ) < Γ.card := by exact_mod_cast hΓ.card_pos
  unfold entropy uniformOn
  have : ∀ i, negMulLog (if i ∈ Γ then 1 / (Γ.card : ℝ) else 0) =
      if i ∈ Γ then negMulLog (1 / (Γ.card : ℝ)) else 0 := fun i => by split_ifs <;> simp
  simp_rw [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, negMulLog, one_div, Real.log_inv]
  field_simp

/-- **The deficit of a uniform start on a macrostate** is `log |Ω| - log |Γ|`. -/
theorem deficit_uniformOn {ι : Type*} [Fintype ι] [DecidableEq ι] (Γ : Finset ι) (hΓ : Γ.Nonempty) :
    deficit (uniformOn Γ) = log (Fintype.card ι) - log Γ.card := by
  unfold deficit; rw [entropy_uniformOn Γ hΓ]

/-! ## Marginals of a world split into `M` setting blocks and the rest -/

section Blocks

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] {M : ℕ}

/-- Marginal of the rest `W`. -/
noncomputable def margW (p : β × (Fin M → α) → ℝ) (w : β) : ℝ := ∑ z, p (w, z)

/-- Joint marginal of trial `m`'s setting block and the rest. -/
noncomputable def margZW (p : β × (Fin M → α) → ℝ) (m : Fin M) (x : β × α) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : Fin M → α => z m = x.2), p (x.1, z)

/-- Marginal of trial `m`'s setting block. -/
noncomputable def margZ (p : β × (Fin M → α) → ℝ) (m : Fin M) (a : α) : ℝ := ∑ w, margZW p m (w, a)

/-- Mutual information `I(Z_m ; W)` in nats. -/
noncomputable def mutualInfo (p : β × (Fin M → α) → ℝ) (m : Fin M) : ℝ :=
  entropy (margZ p m) + entropy (margW p) - entropy (margZW p m)

variable (p : β × (Fin M → α) → ℝ)

omit [Fintype β] in
lemma sum_margZW_snd (m : Fin M) (w : β) : ∑ a, margZW p m (w, a) = margW p w := by
  unfold margZW margW
  exact Finset.sum_fiberwise Finset.univ (fun z : Fin M → α => z m) (fun z => p (w, z))

omit [DecidableEq α] in
lemma margW_isDist (hp : IsDist p) : IsDist (margW p) := by
  refine ⟨fun w => Finset.sum_nonneg (fun z _ => hp.1 _), ?_⟩
  unfold margW
  rw [← hp.2, Fintype.sum_prod_type]

lemma margZW_nonneg (hp : IsDist p) (m : Fin M) (x : β × α) : 0 ≤ margZW p m x :=
  Finset.sum_nonneg (fun _ _ => hp.1 _)

lemma margZW_isDist (hp : IsDist p) (m : Fin M) : IsDist (margZW p m) := by
  refine ⟨margZW_nonneg p hp m, ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [sum_margZW_snd p m]
  exact (margW_isDist p hp).2

lemma margZ_isDist (hp : IsDist p) (m : Fin M) : IsDist (margZ p m) := by
  refine ⟨fun a => Finset.sum_nonneg (fun w _ => margZW_nonneg p hp m _), ?_⟩
  unfold margZ
  rw [Finset.sum_comm]
  simp_rw [sum_margZW_snd p m]
  exact (margW_isDist p hp).2

omit [DecidableEq α] in
lemma le_margW (hp : IsDist p) (w : β) (z : Fin M → α) : p (w, z) ≤ margW p w :=
  Finset.single_le_sum (f := fun z => p (w, z)) (fun _ _ => hp.1 _) (Finset.mem_univ z)

lemma le_margZW (hp : IsDist p) (m : Fin M) (w : β) (z : Fin M → α) : p (w, z) ≤ margZW p m (w, z m) :=
  Finset.single_le_sum (f := fun z => p (w, z)) (fun z _ => hp.1 _) (by simp)

omit [DecidableEq α] in
/-- `∑ p · log g(W) = -H(W)`. -/
lemma sum_mul_log_margW :
    ∑ x : β × (Fin M → α), p x * log (margW p x.1) = -entropy (margW p) := by
  rw [entropy_eq_neg_sum, neg_neg, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  show ∑ z, p (w, z) * log (margW p w) = _
  rw [← Finset.sum_mul]; rfl

/-- `∑ p · log g(W, Z_m) = -H(W, Z_m)`. -/
lemma sum_mul_log_margZW (m : Fin M) :
    ∑ x : β × (Fin M → α), p x * log (margZW p m (x.1, x.2 m)) = -entropy (margZW p m) := by
  rw [entropy_eq_neg_sum, neg_neg, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [← Finset.sum_fiberwise Finset.univ (fun z : Fin M → α => z m)
    (fun z => p (w, z) * log (margZW p m (w, z m)))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_congr rfl (g := fun z => p (w, z) * log (margZW p m (w, a))) (fun z hz => by
    rw [(Finset.mem_filter.mp hz).2]), ← Finset.sum_mul]
  rfl

/-- **Conditional subadditivity**, `H(W, Z) ≤ H(W) + ∑ₘ H(Z_m | W)`, written without subtraction. -/
theorem entropy_add_le (hp : IsDist p) :
    entropy p + M * entropy (margW p) ≤ ∑ m, entropy (margZW p m) + entropy (margW p) := by
  classical
  -- the comparison distribution q(w, z) = g(w) ∏ₘ g(w, z_m) / g(w)
  let q : β × (Fin M → α) → ℝ := fun x =>
    if margW p x.1 = 0 then 0 else margW p x.1 * ∏ m, (margZW p m (x.1, x.2 m) / margW p x.1)
  have hq0 : ∀ x, 0 ≤ q x := by
    intro x; simp only [q]
    split_ifs
    · exact le_refl _
    · exact mul_nonneg (Finset.sum_nonneg (fun z _ => hp.1 _))
        (Finset.prod_nonneg (fun m _ => div_nonneg (margZW_nonneg p hp m _)
          (Finset.sum_nonneg (fun z _ => hp.1 _))))
  have hq1 : ∑ x, q x ≤ 1 := by
    rw [Fintype.sum_prod_type]
    have hw : ∀ w, ∑ z, q (w, z) = margW p w := by
      intro w; simp only [q]
      by_cases h0 : margW p w = 0
      · simp [h0]
      · simp only [h0, ite_false]
        rw [← Finset.mul_sum, ← Fintype.prod_sum (fun m a => margZW p m (w, a) / margW p w)]
        have : ∀ m : Fin M, ∑ a, margZW p m (w, a) / margW p w = 1 := by
          intro m; rw [← Finset.sum_div, sum_margZW_snd, div_self h0]
        simp [this]
    simp_rw [hw]; exact (margW_isDist p hp).2.le
  have hsupp : ∀ x, 0 < p x → 0 < q x := by
    intro x hx
    have hW : 0 < margW p x.1 := lt_of_lt_of_le hx (le_margW p hp x.1 x.2)
    simp only [q, hW.ne', ite_false]
    exact mul_pos hW (Finset.prod_pos (fun m _ => div_pos
      (lt_of_lt_of_le hx (le_margZW p hp m x.1 x.2)) hW))
  have g := gibbs p q hp hq0 hq1 hsupp
  -- expand ∑ p log q
  have hexp : ∑ x, p x * log (q x) = ∑ x, (p x * log (margW p x.1)
      + ∑ m : Fin M, (p x * log (margZW p m (x.1, x.2 m)) - p x * log (margW p x.1))) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rcases (hp.1 x).lt_or_eq with hx | hx
    · have hW : 0 < margW p x.1 := lt_of_lt_of_le hx (le_margW p hp x.1 x.2)
      have hZ : ∀ m, 0 < margZW p m (x.1, x.2 m) := fun m => lt_of_lt_of_le hx (le_margZW p hp m x.1 x.2)
      simp only [q, hW.ne', ite_false]
      rw [Real.log_mul hW.ne' (Finset.prod_ne_zero_iff.mpr (fun m _ => (div_pos (hZ m) hW).ne')),
        Real.log_prod (fun m _ => (div_pos (hZ m) hW).ne'), mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Real.log_div (hZ m).ne' hW.ne', mul_sub]
    · rw [← hx]; simp
  rw [hexp, Finset.sum_add_distrib, Finset.sum_comm, sum_mul_log_margW] at g
  simp_rw [Finset.sum_sub_distrib] at g
  rw [sum_mul_log_margW] at g
  simp_rw [sum_mul_log_margZW] at g
  simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at g
  linarith

/-- **The correlation budget is bounded by the entropy deficit.** The total mutual information between the
setting blocks of `M` trials and the rest of the world is at most `log |Ω| - H(p)`. -/
theorem sum_mutualInfo_le_deficit (hp : IsDist p) :
    ∑ m, mutualInfo p m ≤ deficit p := by
  have hsub := entropy_add_le p hp
  have hZ : ∀ m, entropy (margZ p m) ≤ log (Fintype.card α) :=
    fun m => entropy_le_log_card _ (margZ_isDist p hp m)
  have hW : entropy (margW p) ≤ log (Fintype.card β) := entropy_le_log_card _ (margW_isDist p hp)
  have hne : Nonempty (β × (Fin M → α)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hp.2
    simp at this
  have hcard : 0 < Fintype.card (β × (Fin M → α)) := Fintype.card_pos
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
  have hb : 0 < Fintype.card β := Nat.pos_of_ne_zero (fun h => by simp [h] at hcard)
  have ha : 0 < Fintype.card α ^ M := Nat.pos_of_ne_zero (fun h => by simp [h] at hcard)
  unfold deficit
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul (by exact_mod_cast hb.ne') (by exact_mod_cast ha.ne'), Real.log_pow]
  unfold mutualInfo
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hZs : ∑ m : Fin M, entropy (margZ p m) ≤ ∑ _m : Fin M, log (Fintype.card α) :=
    Finset.sum_le_sum (fun m _ => hZ m)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hZs
  linarith

/-- **Bell trials are paid from the entropy deficit.** If each of `M` trials needs at least `c` nats of
measurement dependence (for CHSH value `S`, `c = I_min(S)`), then `M · c ≤ deficit`. For a reversible rule the
deficit is the same at every time (`deficit_comp_equiv`), and noise only lowers it (`deficit_bistochastic_le`). -/
theorem bell_trials_le_deficit (hp : IsDist p) (c : ℝ) (hc : ∀ m, c ≤ mutualInfo p m) :
    M * c ≤ deficit p := by
  have h := Finset.sum_le_sum (fun m (_ : m ∈ (Finset.univ : Finset (Fin M))) => hc m)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith [sum_mutualInfo_le_deficit p hp]

end Blocks

end CorrelationBudget
