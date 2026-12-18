/-
Copyright (c) 2026. Released under the MIT license.

# The local price on the lab cut

A local model of a Bell experiment gives each lab a setting and a local variable, `(X, W_A)` and `(Y, W_B)`, and
reads each outcome from its own side: `a = f_A(X, W_A)`, `b = f_B(Y, W_B)`. The mutual information across the cut
between the labs, `I(X W_A : Y W_B)`, is what the model must carry between them.

* **Data processing** (`cutInfo_pushCut_le`): local maps on each side of a cut cannot raise the mutual information
  across it. So `I(X W_A : Y W_B) ≥ I(X a : Y b)`.
* **The observed side** (`cutInfo_labJoint`): with independent settings and a no-signalling table,
  `I(X a : Y b) = ∑_{x,y} π(x) π(y) I(a : b | x, y)`, the outcome correlation the data show.
* **The price** (`same_cut_price`): every local model reproducing the table carries at least that much across the cut.
  Taking `W_A = a`, `W_B = b` attains it. It is at most `log |A|` (`condInfo_le_log_card`): one bit for binary outcomes.
* **The isotropic table at CHSH value `S`** (`isotropic_same_cut_price`): the price is `log 2 - h(1/2 + S/8)`, which is
  0.399 bits at `S = 2√2` (`tsirelson_same_cut_price`), against 2 bits for a pure quantum pair at the same `S`.

Entropies are in nats.
-/
import BellCeilings.SuperdeterministicPrice

namespace CorrelationBudget

open Real Finset

section Cut

variable {α γ : Type*} [Fintype α] [Fintype γ]

/-- Left marginal of a law on `α × γ`. -/
noncomputable def margL (p : α × γ → ℝ) (a : α) : ℝ := ∑ c, p (a, c)

/-- Right marginal of a law on `α × γ`. -/
noncomputable def margR (p : α × γ → ℝ) (c : γ) : ℝ := ∑ a, p (a, c)

/-- Mutual information across the cut `α | γ`. -/
noncomputable def cutInfo (p : α × γ → ℝ) : ℝ := entropy (margL p) + entropy (margR p) - entropy p

omit [Fintype α] in
lemma le_margL (p : α × γ → ℝ) (hp : ∀ x, 0 ≤ p x) (a : α) (c : γ) : p (a, c) ≤ margL p a :=
  Finset.single_le_sum (f := fun c => p (a, c)) (fun _ _ => hp _) (mem_univ c)

omit [Fintype γ] in
lemma le_margR (p : α × γ → ℝ) (hp : ∀ x, 0 ≤ p x) (a : α) (c : γ) : p (a, c) ≤ margR p c :=
  Finset.single_le_sum (f := fun a => p (a, c)) (fun _ _ => hp _) (mem_univ a)

lemma sum_mul_log_margL (p : α × γ → ℝ) : ∑ x : α × γ, p x * log (margL p x.1) = -entropy (margL p) := by
  rw [entropy_eq_neg_sum, neg_neg, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  show ∑ c, p (a, c) * log (margL p a) = _
  rw [← Finset.sum_mul]; rfl

lemma sum_mul_log_margR (p : α × γ → ℝ) : ∑ x : α × γ, p x * log (margR p x.2) = -entropy (margR p) := by
  rw [entropy_eq_neg_sum, neg_neg, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  show ∑ a, p (a, c) * log (margR p c) = _
  rw [← Finset.sum_mul]; rfl

lemma sum_margL (p : α × γ → ℝ) : ∑ a, margL p a = ∑ x, p x := by
  rw [Fintype.sum_prod_type]; rfl

/-- A marginal has no more entropy than the joint law. -/
lemma entropy_margR_le (p : α × γ → ℝ) (hp : ∀ x, 0 ≤ p x) : entropy (margR p) ≤ entropy p := by
  have hterm : ∀ c, negMulLog (margR p c) ≤ ∑ a, negMulLog (p (a, c)) := by
    intro c
    have h1 : negMulLog (margR p c) = ∑ a, -(p (a, c) * log (margR p c)) := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; simp only [negMulLog, margR]; ring
    rw [h1]
    refine Finset.sum_le_sum (fun a _ => ?_)
    rcases (hp (a, c)).lt_or_eq with hpos | hzero
    · have := Real.log_le_log hpos (le_margR p hp a c)
      unfold negMulLog; nlinarith
    · rw [← hzero]; simp
  calc entropy (margR p) ≤ ∑ c, ∑ a, negMulLog (p (a, c)) := Finset.sum_le_sum (fun c _ => hterm c)
    _ = entropy p := by unfold entropy; rw [Finset.sum_comm, Fintype.sum_prod_type]

/-- Mutual information across a cut is at most the entropy of the left marginal. -/
lemma cutInfo_le_entropy_margL (p : α × γ → ℝ) (hp : ∀ x, 0 ≤ p x) : cutInfo p ≤ entropy (margL p) := by
  unfold cutInfo; linarith [entropy_margR_le p hp]

section Push

variable {α' γ' : Type*} [Fintype α'] [Fintype γ'] [DecidableEq α'] [DecidableEq γ']

/-- The law of `(F(u), G(v))` when `(u, v)` has law `p`. -/
noncomputable def pushCut (p : α × γ → ℝ) (F : α → α') (G : γ → γ') (y : α' × γ') : ℝ :=
  ∑ x : α × γ, if (F x.1, G x.2) = y then p x else 0

lemma sum_pushCut_mul (p : α × γ → ℝ) (F : α → α') (G : γ → γ') (φ : α' × γ' → ℝ) :
    ∑ y, pushCut p F G y * φ y = ∑ x, p x * φ (F x.1, G x.2) := by
  unfold pushCut
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp [ite_mul]

omit [Fintype α'] [Fintype γ'] in
lemma pushCut_nonneg (p : α × γ → ℝ) (hp : ∀ x, 0 ≤ p x) (F : α → α') (G : γ → γ') (y : α' × γ') :
    0 ≤ pushCut p F G y :=
  Finset.sum_nonneg (fun x _ => by split_ifs <;> simp [hp x])

omit [Fintype α'] [Fintype γ'] in
lemma le_pushCut (p : α × γ → ℝ) (hp : ∀ x, 0 ≤ p x) (F : α → α') (G : γ → γ') (x : α × γ) :
    p x ≤ pushCut p F G (F x.1, G x.2) := by
  unfold pushCut
  calc p x = if (F x.1, G x.2) = (F x.1, G x.2) then p x else 0 := by simp
    _ ≤ _ := Finset.single_le_sum
        (f := fun x' : α × γ => if (F x'.1, G x'.2) = (F x.1, G x.2) then p x' else 0)
        (fun x' _ => by split_ifs <;> simp [hp x']) (mem_univ x)

/-- The left marginal of the push-forward collects the left marginal of `p` over each fibre of `F`. -/
lemma margL_pushCut (p : α × γ → ℝ) (F : α → α') (G : γ → γ') (a' : α') :
    margL (pushCut p F G) a' = ∑ a, if F a = a' then margL p a else 0 := by
  have h := sum_pushCut_mul p F G (fun y => if y.1 = a' then 1 else 0)
  have hl : ∑ y, pushCut p F G y * (if y.1 = a' then 1 else 0) = margL (pushCut p F G) a' := by
    rw [Fintype.sum_prod_type]; simp [margL]
  have hr : ∑ x : α × γ, p x * (if F x.1 = a' then 1 else 0) = ∑ a, if F a = a' then margL p a else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs <;> simp [margL]
  rw [← hl, h]; exact hr

lemma margR_pushCut (p : α × γ → ℝ) (F : α → α') (G : γ → γ') (c' : γ') :
    margR (pushCut p F G) c' = ∑ c, if G c = c' then margR p c else 0 := by
  have h := sum_pushCut_mul p F G (fun y => if y.2 = c' then 1 else 0)
  have hl : ∑ y, pushCut p F G y * (if y.2 = c' then 1 else 0) = margR (pushCut p F G) c' := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; simp [margR]
  have hr : ∑ x : α × γ, p x * (if G x.2 = c' then 1 else 0) = ∑ c, if G c = c' then margR p c else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    split_ifs <;> simp [margR]
  rw [← hl, h]; exact hr

/-- Grouping a sum by the fibres of a map. -/
lemma sum_mul_comp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (g : ι → ℝ) (F : ι → κ)
    (f : κ → ℝ) : ∑ i, g i * f (F i) = ∑ k, (∑ i, if F i = k then g i else 0) * f k := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [ite_mul]

/-- **Data processing across a cut**: local maps `F`, `G` on the two sides cannot raise the mutual information
across the cut. -/
theorem cutInfo_pushCut_le (p : α × γ → ℝ) (hp : IsDist p) (F : α → α') (G : γ → γ') :
    cutInfo (pushCut p F G) ≤ cutInfo p := by
  set q := pushCut p F G with hq
  have hq0 : ∀ y, 0 ≤ q y := pushCut_nonneg p hp.1 F G
  have hqsum : ∑ y, q y = 1 := by
    have := sum_pushCut_mul p F G (fun _ => 1); simp only [mul_one] at this; rw [this, hp.2]
  set mL := margL p; set mR := margR p; set qL := margL q; set qR := margR q
  have hmL0 : ∀ a, 0 ≤ mL a := fun a => Finset.sum_nonneg (fun c _ => hp.1 _)
  have hmR0 : ∀ c, 0 ≤ mR c := fun c => Finset.sum_nonneg (fun a _ => hp.1 _)
  let r : α × γ → ℝ := fun x => mL x.1 * mR x.2 * (q (F x.1, G x.2) / (qL (F x.1) * qR (G x.2)))
  have hr0 : ∀ x, 0 ≤ r x := fun x => by
    have : 0 ≤ qL (F x.1) * qR (G x.2) :=
      mul_nonneg (Finset.sum_nonneg (fun c _ => hq0 _)) (Finset.sum_nonneg (fun a _ => hq0 _))
    exact mul_nonneg (mul_nonneg (hmL0 _) (hmR0 _)) (div_nonneg (hq0 _) this)
  have hr1 : ∑ x, r x ≤ 1 := by
    have hfibR : ∀ c', (∑ c, if G c = c' then mR c else 0) = qR c' := fun c' => (margR_pushCut p F G c').symm
    have hfibL : ∀ a', (∑ a, if F a = a' then mL a else 0) = qL a' := fun a' => (margL_pushCut p F G a').symm
    have hstep : ∑ x, r x = ∑ a', ∑ c', qL a' * qR c' * (q (a', c') / (qL a' * qR c')) := by
      rw [Fintype.sum_prod_type]
      have hin : ∀ a, ∑ c, r (a, c) = mL a * ∑ c', qR c' * (q (F a, c') / (qL (F a) * qR c')) := by
        intro a
        calc ∑ c, r (a, c) = mL a * ∑ c, mR c * (q (F a, G c) / (qL (F a) * qR (G c))) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun c _ => by simp only [r]; ring)
          _ = mL a * ∑ c', (∑ c, if G c = c' then mR c else 0) * (q (F a, c') / (qL (F a) * qR c')) := by
              rw [sum_mul_comp mR G (fun c' => q (F a, c') / (qL (F a) * qR c'))]
          _ = _ := by simp_rw [hfibR]
      simp_rw [hin]
      rw [sum_mul_comp mL F (fun a' => ∑ c', qR c' * (q (a', c') / (qL a' * qR c')))]
      simp_rw [hfibL]
      refine Finset.sum_congr rfl (fun a' _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun c' _ => by ring)
    rw [hstep, ← hqsum, Fintype.sum_prod_type]
    refine Finset.sum_le_sum (fun a' _ => Finset.sum_le_sum (fun c' _ => ?_))
    rcases (mul_nonneg (Finset.sum_nonneg (fun c _ => hq0 _)) (Finset.sum_nonneg (fun a _ => hq0 _)) :
        0 ≤ qL a' * qR c').lt_or_eq with hpos | hzero
    · rw [mul_div_cancel₀ _ hpos.ne']
    · rw [← hzero]; simp [hq0]
  have hsupp : ∀ x, 0 < p x → 0 < r x := by
    intro x hx
    have h1 : 0 < mL x.1 := lt_of_lt_of_le hx (le_margL p hp.1 x.1 x.2)
    have h2 : 0 < mR x.2 := lt_of_lt_of_le hx (le_margR p hp.1 x.1 x.2)
    have h3 : 0 < q (F x.1, G x.2) := lt_of_lt_of_le hx (le_pushCut p hp.1 F G x)
    have h4 : 0 < qL (F x.1) := lt_of_lt_of_le h3 (le_margL q hq0 _ _)
    have h5 : 0 < qR (G x.2) := lt_of_lt_of_le h3 (le_margR q hq0 _ _)
    positivity
  have g := gibbs p r hp hr0 hr1 hsupp
  have hlog : ∀ x, p x * log (r x) = p x * log (mL x.1) + p x * log (mR x.2) + p x * log (q (F x.1, G x.2)) -
      p x * log (qL (F x.1)) - p x * log (qR (G x.2)) := by
    intro x
    rcases (hp.1 x).lt_or_eq with hx | hx
    · have h1 : 0 < mL x.1 := lt_of_lt_of_le hx (le_margL p hp.1 x.1 x.2)
      have h2 : 0 < mR x.2 := lt_of_lt_of_le hx (le_margR p hp.1 x.1 x.2)
      have h3 : 0 < q (F x.1, G x.2) := lt_of_lt_of_le hx (le_pushCut p hp.1 F G x)
      have h4 : 0 < qL (F x.1) := lt_of_lt_of_le h3 (le_margL q hq0 _ _)
      have h5 : 0 < qR (G x.2) := lt_of_lt_of_le h3 (le_margR q hq0 _ _)
      simp only [r]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul h1.ne' h2.ne',
        Real.log_div h3.ne' (by positivity), Real.log_mul h4.ne' h5.ne']
      ring
    · rw [← hx]; simp
  rw [Finset.sum_congr rfl (fun x _ => hlog x)] at g
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at g
  rw [sum_mul_log_margL, sum_mul_log_margR] at g
  have hq1 : ∑ x, p x * log (q (F x.1, G x.2)) = -entropy q := by
    rw [← sum_pushCut_mul p F G (fun y => log (q y)), entropy_eq_neg_sum, neg_neg]
  have hq2 : ∑ x, p x * log (qL (F x.1)) = -entropy qL := by
    rw [← sum_pushCut_mul p F G (fun y => log (qL y.1)), sum_mul_log_margL]
  have hq3 : ∑ x, p x * log (qR (G x.2)) = -entropy qR := by
    rw [← sum_pushCut_mul p F G (fun y => log (qR y.2)), sum_mul_log_margR]
  rw [hq1, hq2, hq3] at g
  unfold cutInfo
  linarith

end Push

end Cut

section LabCut

variable {X Y A Bo : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype Bo]

/-- The observed law on the lab cut: `((x, a), (y, b))` with independent settings `πA`, `πB` and table `T`. -/
noncomputable def labJoint (πA : X → ℝ) (πB : Y → ℝ) (T : X → Y → A × Bo → ℝ) : (X × A) × (Y × Bo) → ℝ :=
  fun z => πA z.1.1 * πB z.2.1 * T z.1.1 z.2.1 (z.1.2, z.2.2)

/-- The outcome correlation the data show, `∑_{x,y} π(x) π(y) I(a : b | x, y)`. -/
noncomputable def condInfo (πA : X → ℝ) (πB : Y → ℝ) (T : X → Y → A × Bo → ℝ) : ℝ :=
  ∑ x, ∑ y, πA x * πB y * cutInfo (T x y)

/-- Chain rule: `H(π(u) Q(v | u)) = H(π) + ∑_u π(u) H(Q(· | u))`. -/
lemma chain_entropy {U V : Type*} [Fintype U] [Fintype V] (μ : U → ℝ) (Q : U → V → ℝ)
    (hQ : ∀ u, ∑ v, Q u v = 1) :
    ∑ u, ∑ v, negMulLog (μ u * Q u v) = entropy μ + ∑ u, μ u * entropy (Q u) := by
  simp_rw [negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hQ, one_mul]
  rfl

/-- **The observed side of the price**: with independent settings and a no-signalling table (Alice's marginal
`mA x` independent of `y`, Bob's `mB y` independent of `x`), `I(X a : Y b) = ∑_{x,y} π(x) π(y) I(a : b | x, y)`. -/
theorem cutInfo_labJoint (πA : X → ℝ) (πB : Y → ℝ) (T : X → Y → A × Bo → ℝ) (hA1 : ∑ x, πA x = 1)
    (hB1 : ∑ y, πB y = 1) (hT : ∀ x y, ∑ v, T x y v = 1) (mA : X → A → ℝ) (mB : Y → Bo → ℝ)
    (hmA : ∀ x y, margL (T x y) = mA x) (hmB : ∀ x y, margR (T x y) = mB y) :
    cutInfo (labJoint πA πB T) = condInfo πA πB T := by
  have hXne : Nonempty X := by
    by_contra h; rw [not_nonempty_iff] at h; simp at hA1
  have hYne : Nonempty Y := by
    by_contra h; rw [not_nonempty_iff] at h; simp at hB1
  obtain ⟨x0⟩ := hXne
  obtain ⟨y0⟩ := hYne
  have hmA1 : ∀ x, ∑ a, mA x a = 1 := fun x => by rw [← hmA x y0, sum_margL, hT]
  have hmB1 : ∀ y, ∑ b, mB y b = 1 := fun y => by
    rw [← hmB x0 y, ← hT x0 y]; unfold margR; rw [Fintype.sum_prod_type, Finset.sum_comm]
  -- the marginals of the observed law
  have hL : margL (labJoint πA πB T) = fun z => πA z.1 * mA z.1 z.2 := by
    funext z
    unfold margL labJoint
    rw [Fintype.sum_prod_type]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    calc ∑ y, πB y * ∑ b, T z.1 y (z.2, b) = ∑ y, πB y * mA z.1 z.2 := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [← hmA z.1 y]; rfl
      _ = mA z.1 z.2 := by rw [← Finset.sum_mul, hB1, one_mul]
  have hR : margR (labJoint πA πB T) = fun z => πB z.1 * mB z.1 z.2 := by
    funext z
    unfold margR labJoint
    rw [Fintype.sum_prod_type]
    calc ∑ x, ∑ a, πA x * πB z.1 * T x z.1 (a, z.2) = ∑ x, πA x * (πB z.1 * mB z.1 z.2) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← hmB x z.1]
          simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
      _ = πB z.1 * mB z.1 z.2 := by rw [← Finset.sum_mul, hA1, one_mul]
  have hHL : entropy (margL (labJoint πA πB T)) = entropy πA + ∑ x, πA x * entropy (mA x) := by
    rw [hL, ← chain_entropy πA mA hmA1]; unfold entropy; rw [Fintype.sum_prod_type]
  have hHR : entropy (margR (labJoint πA πB T)) = entropy πB + ∑ y, πB y * entropy (mB y) := by
    rw [hR, ← chain_entropy πB mB hmB1]; unfold entropy; rw [Fintype.sum_prod_type]
  have hH : entropy (labJoint πA πB T) =
      entropy πA + entropy πB + ∑ x, ∑ y, πA x * πB y * entropy (T x y) := by
    have h1 : entropy (labJoint πA πB T) =
        ∑ u : X × Y, ∑ v : A × Bo, negMulLog ((πA u.1 * πB u.2) * T u.1 u.2 v) := by
      unfold entropy labJoint
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_comm]
    have h2 := chain_entropy (fun u : X × Y => πA u.1 * πB u.2) (fun u => T u.1 u.2) (fun u => hT u.1 u.2)
    have h3 : entropy (fun u : X × Y => πA u.1 * πB u.2) = entropy πA + entropy πB := by
      have := chain_entropy πA (fun _ => πB) (fun _ => hB1)
      unfold entropy at this ⊢
      rw [Fintype.sum_prod_type, this, ← Finset.sum_mul, hA1, one_mul]
    rw [h1, h2, h3, Fintype.sum_prod_type]
  unfold cutInfo condInfo
  rw [hHL, hHR, hH]
  have hsplit : ∀ x y, πA x * πB y * cutInfo (T x y) =
      πA x * πB y * entropy (mA x) + πA x * πB y * entropy (mB y) - πA x * πB y * entropy (T x y) := by
    intro x y; unfold cutInfo; rw [hmA x y, hmB x y]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e1 : ∑ x, ∑ y, πA x * πB y * entropy (mA x) = ∑ x, πA x * entropy (mA x) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    calc ∑ y, πA x * πB y * entropy (mA x) = (∑ y, πB y) * (πA x * entropy (mA x)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun y _ => by ring)
      _ = _ := by rw [hB1, one_mul]
  have e2 : ∑ x, ∑ y, πA x * πB y * entropy (mB y) = ∑ y, πB y * entropy (mB y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    calc ∑ x, πA x * πB y * entropy (mB y) = (∑ x, πA x) * (πB y * entropy (mB y)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun x _ => by ring)
      _ = _ := by rw [hA1, one_mul]
  rw [e1, e2]
  ring

/-- **The same-cut price of a local model.** A local model gives each lab a setting and a local variable and reads
each outcome from its own side. If it reproduces a no-signalling table with independent settings, it carries at least
`∑_{x,y} π(x) π(y) I(a : b | x, y)` across the cut between the labs. (`W_A = a`, `W_B = b` attains this.) -/
theorem same_cut_price [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq Bo] {WA WB : Type*}
    [Fintype WA] [Fintype WB] (p : (X × WA) × (Y × WB) → ℝ) (hp : IsDist p) (fA : X × WA → A) (fB : Y × WB → Bo)
    (πA : X → ℝ) (πB : Y → ℝ) (T : X → Y → A × Bo → ℝ) (hA1 : ∑ x, πA x = 1) (hB1 : ∑ y, πB y = 1)
    (hT : ∀ x y, ∑ v, T x y v = 1) (mA : X → A → ℝ) (mB : Y → Bo → ℝ) (hmA : ∀ x y, margL (T x y) = mA x)
    (hmB : ∀ x y, margR (T x y) = mB y)
    (hrep : pushCut p (fun u => (u.1, fA u)) (fun v => (v.1, fB v)) = labJoint πA πB T) :
    condInfo πA πB T ≤ cutInfo p := by
  rw [← cutInfo_labJoint πA πB T hA1 hB1 hT mA mB hmA hmB, ← hrep]
  exact cutInfo_pushCut_le p hp _ _

/-- **One bit at most**: the observed outcome correlation is at most `log |A|`. -/
theorem condInfo_le_log_card (πA : X → ℝ) (πB : Y → ℝ) (T : X → Y → A × Bo → ℝ) (hA : ∀ x, 0 ≤ πA x)
    (hB : ∀ y, 0 ≤ πB y) (hA1 : ∑ x, πA x = 1) (hB1 : ∑ y, πB y = 1) (hT : ∀ x y, IsDist (T x y)) :
    condInfo πA πB T ≤ log (Fintype.card A) := by
  have hc : ∀ x y, cutInfo (T x y) ≤ log (Fintype.card A) := by
    intro x y
    have hm : IsDist (margL (T x y)) :=
      ⟨fun a => Finset.sum_nonneg (fun c _ => (hT x y).1 _), by rw [sum_margL, (hT x y).2]⟩
    exact (cutInfo_le_entropy_margL _ (hT x y).1).trans (entropy_le_log_card _ hm)
  unfold condInfo
  calc ∑ x, ∑ y, πA x * πB y * cutInfo (T x y) ≤ ∑ x, ∑ y, πA x * πB y * log (Fintype.card A) :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ =>
          mul_le_mul_of_nonneg_left (hc x y) (mul_nonneg (hA x) (hB y))))
    _ = log (Fintype.card A) := by
        have h : ∀ x, ∑ y, πA x * πB y * log (Fintype.card A) = πA x * log (Fintype.card A) := fun x => by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hB1, mul_one]
        rw [Finset.sum_congr rfl (fun x _ => h x), ← Finset.sum_mul, hA1, one_mul]

end LabCut

section Isotropic

/-- A binary table with uniform marginals and agreement probability `q`. -/
noncomputable def agreeTable (q : ℝ) : Bool × Bool → ℝ := fun v => if v.1 = v.2 then q / 2 else (1 - q) / 2

lemma cutInfo_agreeTable (q : ℝ) : cutInfo (agreeTable q) = log 2 - binEntropy q := by
  have hm : ∀ b : Bool, (q / 2 + (1 - q) / 2 : ℝ) = 1 / 2 := fun _ => by ring
  have hL : margL (agreeTable q) = fun _ => 1 / 2 := by
    funext a; cases a <;> simp [margL, agreeTable] <;> ring
  have hR : margR (agreeTable q) = fun _ => 1 / 2 := by
    funext c; cases c <;> simp [margR, agreeTable] <;> ring
  have hhalf : entropy (fun _ : Bool => (1 / 2 : ℝ)) = log 2 := by
    simp [entropy, negMulLog, Real.log_inv]
  have hJ : entropy (agreeTable q) = log 2 + binEntropy q := by
    have e1 : agreeTable q (true, true) = q / 2 := by simp [agreeTable]
    have e2 : agreeTable q (true, false) = (1 - q) / 2 := by simp [agreeTable]
    have e3 : agreeTable q (false, true) = (1 - q) / 2 := by simp [agreeTable]
    have e4 : agreeTable q (false, false) = q / 2 := by simp [agreeTable]
    unfold entropy
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, e1, e2, e3, e4]
    have h1 : negMulLog (q / 2) = negMulLog q / 2 + q / 2 * log 2 := by
      rw [show q / 2 = q * (1 / 2) by ring, negMulLog_mul]
      simp [negMulLog, Real.log_inv]; ring
    have h2 : negMulLog ((1 - q) / 2) = negMulLog (1 - q) / 2 + (1 - q) / 2 * log 2 := by
      rw [show (1 - q) / 2 = (1 - q) * (1 / 2) by ring, negMulLog_mul]
      simp [negMulLog, Real.log_inv]; ring
    rw [h1, h2, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring
  unfold cutInfo
  rw [hL, hR, hhalf, hJ]
  ring

/-- The isotropic table at correlation `c`: outcomes agree with probability `(1 + c)/2`, except at the CHSH pair
`(1, 1)`, where they disagree with that probability. Its CHSH value is `4c` (`isoTable_chsh`). -/
noncomputable def isoTable (c : ℝ) (x y : Fin 2) : Bool × Bool → ℝ := agreeTable ((1 + chshSign x y * c) / 2)

lemma isoTable_chsh (c : ℝ) :
    ∑ x : Fin 2, ∑ y : Fin 2, chshSign x y *
      (∑ v : Bool × Bool, (if v.1 = v.2 then (1 : ℝ) else -1) * isoTable c x y v) = 4 * c := by
  simp [isoTable, agreeTable, chshSign, Fin.sum_univ_two, Fintype.sum_prod_type]
  ring

/-- **The same-cut price of the isotropic table** with uniform settings, at CHSH value `S = 4c`:
`log 2 - h((1 + c)/2) = log 2 - h(1/2 + S/8)`. -/
theorem isotropic_same_cut_price (c : ℝ) :
    condInfo (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ)) (isoTable c) =
      log 2 - binEntropy ((1 + c) / 2) := by
  have hx : ∀ x y : Fin 2, cutInfo (isoTable c x y) = log 2 - binEntropy ((1 + c) / 2) := by
    intro x y
    unfold isoTable
    rw [cutInfo_agreeTable]
    have hs : chshSign x y = 1 ∨ chshSign x y = -1 := by unfold chshSign; split_ifs <;> simp
    rcases hs with hs | hs
    · rw [hs, one_mul]
    · rw [hs, show (1 + -1 * c) / 2 = 1 - (1 + c) / 2 by ring, Real.binEntropy_one_sub]
  unfold condInfo
  simp only [hx, Fin.sum_univ_two]
  ring

/-- **At Tsirelson's bound** (`c = 1/√2`, `S = 2√2`), the local model must carry `log 2 - h((2 + √2)/4)` across the
lab cut: 0.399 bits. -/
theorem tsirelson_same_cut_price :
    condInfo (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ)) (isoTable (1 / Real.sqrt 2)) =
      log 2 - binEntropy ((2 + Real.sqrt 2) / 4) := by
  rw [isotropic_same_cut_price]
  congr 2
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (-2 : ℝ) * hs

end Isotropic

end CorrelationBudget
