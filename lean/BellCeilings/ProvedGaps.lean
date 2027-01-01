import Mathlib

/-!
# A floor under the second energy level from block charges

A complex Hilbert space `V` is built from finitely many blocks.  Block `b` has a reference projection `P b`, a projection
`S b` onto the states with the right conserved quantities, and conserved quantities `K b x` (a charge, the three spin
components, ...), which need not commute with each other.  The sector consists of the states on which every total
`∑ b, K b x` has the value `∑ b, k b x`.

Results:
1. `Blocks.half_weight`: on the sector `∑ b, (1/2 + 1/2 S b - P b) ≥ 1 - ∏ b, P b`.  A block that has the right conserved
   quantities but is not in its reference state counts 1, a block with a wrong conserved quantity only 1/2, because the
   totals force a second block to be wrong as well.
2. `Blocks.second_level`: if the product of the reference states is a single state and `f` is a floor of `H - D ∑ Y` on the
   sector, then of two orthogonal eigenvectors of `H` the larger eigenvalue is at least `D + f`.
3. `temple`: Temple's inequality (G. Temple, Proc. R. Soc. Lond. A 119, 276 (1928)).
4. `Blocks.energy_floor`: the three together.  A trial state with energy `E < D + f` and variance `v` gives the floor
   `E - v / (D + f - E)` under every eigenvalue of `H` in the sector.
5. `model` is a concrete instance of the hypotheses; `weight_below_half_fails` shows that no weight below 1/2 works.

That `f` is a floor is a hypothesis.  Operators of different blocks are assumed to commute; for electrons this holds for
operators that are even in the fermions.
-/

open scoped InnerProductSpace
open Finset

namespace ProvedGaps

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

section Projections

/-- Pythagoras for an orthogonal projection. -/
theorem pyth {P : V →ₗ[ℂ] V} (h : P.IsSymmetricProjection) (v : V) :
    ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 := by
  have hid : P (P v) = P v := by
    have := congrArg (fun T : V →ₗ[ℂ] V => T v) h.isIdempotentElem.eq
    simpa using this
  have h0 : ⟪P v, v - P v⟫_ℂ = 0 := by
    rw [h.isSymmetric, map_sub, hid, sub_self, inner_zero_right]
  have := norm_add_sq (𝕜 := ℂ) (P v) (v - P v)
  rw [add_sub_cancel, h0] at this
  simpa using this

theorem norm_le_of_proj {P : V →ₗ[ℂ] V} (h : P.IsSymmetricProjection) (v : V) :
    ‖P v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have := pyth h v
  nlinarith [sq_nonneg ‖v - P v‖]

theorem compl_le_of_proj {P : V →ₗ[ℂ] V} (h : P.IsSymmetricProjection) (v : V) :
    ‖v - P v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have := pyth h v
  nlinarith [sq_nonneg ‖P v‖]

/-- The expectation value of a projection. -/
theorem inner_proj {P : V →ₗ[ℂ] V} (h : P.IsSymmetricProjection) (v : V) :
    (⟪v, P v⟫_ℂ).re = ‖P v‖ ^ 2 := by
  have hid : P (P v) = P v := by
    have := congrArg (fun T : V →ₗ[ℂ] V => T v) h.isIdempotentElem.eq
    simpa using this
  have : ⟪v, P v⟫_ℂ = ⟪P v, P v⟫_ℂ := by rw [h.isSymmetric, hid]
  rw [this, inner_self_eq_norm_sq_to_K]
  norm_cast

end Projections

/-- Blocks with reference projections, projections on the right conserved quantities, and the conserved quantities. -/
structure Blocks (ι X : Type*) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  /-- projection of a block on its reference state -/
  P : ι → V →ₗ[ℂ] V
  /-- projection of a block on the states with the right conserved quantities -/
  S : ι → V →ₗ[ℂ] V
  /-- the conserved quantities of a block -/
  K : ι → X → V →ₗ[ℂ] V
  /-- their values in the reference state -/
  k : ι → X → ℝ
  P_proj : ∀ b, (P b).IsSymmetricProjection
  S_proj : ∀ b, (S b).IsSymmetricProjection
  K_symm : ∀ b x, (K b x).IsSymmetric
  P_comm : ∀ a b, Commute (P a) (P b)
  SP_comm : ∀ a b, a ≠ b → Commute (S a) (P b)
  KP_comm : ∀ a b x, a ≠ b → Commute (K a x) (P b)
  /-- the reference state has the values `k` -/
  K_ref : ∀ b x v, K b x (P b v) = (k b x : ℂ) • P b v
  /-- `S b` contains every state on which all conserved quantities have the values `k` -/
  S_right : ∀ b v, (∀ x, K b x v = (k b x : ℂ) • v) → S b v = v

namespace Blocks

variable {ι X : Type*} [DecidableEq ι] (B : Blocks ι X V)

omit [DecidableEq ι] in
theorem P_pair (s : Finset ι) : (s : Set ι).Pairwise (Function.onFun Commute B.P) :=
  fun a _ b _ _ => B.P_comm a b

/-- product of the reference projections of the blocks in `s` -/
noncomputable def prod (s : Finset ι) : V →ₗ[ℂ] V :=
  s.noncommProd B.P (B.P_pair s)

omit [DecidableEq ι] in
@[simp] theorem prod_empty (v : V) : B.prod ∅ v = v := by
  have : B.prod ∅ = 1 := Finset.noncommProd_empty _ _
  rw [this]; rfl

theorem prod_insert {s : Finset ι} {c : ι} (hc : c ∉ s) (v : V) :
    B.prod (insert c s) v = B.prod s (B.P c v) := by
  have : B.prod (insert c s) = B.prod s * B.P c :=
    Finset.noncommProd_insert_of_notMem' s c B.P (B.P_pair _) hc
  rw [this]; rfl

omit [DecidableEq ι] in
theorem commute_prod {T : V →ₗ[ℂ] V} {s : Finset ι} (h : ∀ c ∈ s, Commute T (B.P c)) :
    Commute T (B.prod s) :=
  Finset.noncommProd_commute _ _ _ _ h

theorem prod_proj (s : Finset ι) : (B.prod s).IsSymmetricProjection := by
  induction s using Finset.induction_on with
  | empty =>
    have : B.prod ∅ = 1 := by ext v; simp
    rw [this]
    exact ⟨IsIdempotentElem.one, fun _ _ => rfl⟩
  | insert c s hc ih =>
    have hcm : Commute (B.P c) (B.prod s) := B.commute_prod (fun a _ => B.P_comm c a)
    have he : B.prod (insert c s) = B.prod s * B.P c := by ext v; exact B.prod_insert hc v
    refine ⟨?_, ?_⟩
    · rw [he]
      exact IsIdempotentElem.mul_of_commute hcm.symm ih.isIdempotentElem (B.P_proj c).isIdempotentElem
    · intro x y
      rw [B.prod_insert hc, ih.isSymmetric, (B.P_proj c).isSymmetric]
      have : B.P c (B.prod s y) = B.prod s (B.P c y) :=
        congrArg (fun T : V →ₗ[ℂ] V => T y) hcm.eq
      rw [this, B.prod_insert hc]

omit [DecidableEq ι] in
theorem P_compl_comm (a b : ι) (v : V) : B.P a (v - B.P b v) = B.P a v - B.P b (B.P a v) := by
  rw [map_sub]
  congr 1
  exact congrArg (fun T : V →ₗ[ℂ] V => T v) (B.P_comm a b).eq

/-- Union bound: either every block of `s` is in its reference state, or one is not. -/
theorem union_bound (s : Finset ι) (v : V) :
    ‖v‖ ^ 2 ≤ ‖B.prod s v‖ ^ 2 + ∑ b ∈ s, ‖v - B.P b v‖ ^ 2 := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | insert c s hc ih =>
    rw [B.prod_insert hc, Finset.sum_insert hc]
    have h1 := ih (B.P c v)
    have h2 := pyth (B.P_proj c) v
    have h3 : ∑ b ∈ s, ‖B.P c v - B.P b (B.P c v)‖ ^ 2 ≤ ∑ b ∈ s, ‖v - B.P b v‖ ^ 2 := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← B.P_compl_comm c b v]
      exact norm_le_of_proj (B.P_proj c) _
    linarith

/-- Counting: blocks out of their reference state, plus one more if there is exactly one, make at least two. -/
theorem count_two (s : Finset ι) (v : V) :
    2 * ‖v‖ ^ 2 - 2 * ‖B.prod s v‖ ^ 2 ≤
      ∑ b ∈ s, (‖v - B.P b v‖ ^ 2 + ‖B.prod (s.erase b) (v - B.P b v)‖ ^ 2) := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | insert c s hc ih =>
    rw [B.prod_insert hc, Finset.sum_insert hc, Finset.erase_insert hc]
    have h1 := ih (B.P c v)
    have h2 := pyth (B.P_proj c) v
    have h3 := B.union_bound s (v - B.P c v)
    have h4 : ∑ b ∈ s, (‖v - B.P b v‖ ^ 2 + ‖B.prod ((insert c s).erase b) (v - B.P b v)‖ ^ 2) =
        ∑ b ∈ s, (‖B.P c v - B.P b (B.P c v)‖ ^ 2 + ‖B.prod (s.erase b) (B.P c v - B.P b (B.P c v))‖ ^ 2) +
        ∑ b ∈ s, ‖(v - B.P c v) - B.P b (v - B.P c v)‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbc : b ≠ c := fun h => hc (h ▸ hb)
      rw [Finset.erase_insert_of_ne hbc.symm, B.prod_insert (fun h => hc (Finset.mem_of_mem_erase h)),
        B.P_compl_comm c b v]
      have h5 := pyth (B.P_proj c) (v - B.P b v)
      rw [B.P_compl_comm c b v] at h5
      have h6 : v - B.P b v - (B.P c v - B.P b (B.P c v)) = (v - B.P c v) - B.P b (v - B.P c v) := by
        rw [map_sub]; abel
      rw [h6] at h5
      rw [h5]; ring
    rw [h4]
    linarith

variable [Fintype ι]

/-- the states with the right totals -/
def sector : Submodule ℂ V where
  carrier := {v | ∀ x, ∑ b, B.K b x v = ((∑ b, B.k b x : ℝ) : ℂ) • v}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro v w hv hw x
    simp only [map_add, Finset.sum_add_distrib, smul_add, hv x, hw x]
  smul_mem' := by
    intro c v hv x
    simp only [map_smul, ← Finset.smul_sum, hv x]
    rw [smul_comm]

omit [DecidableEq ι] in
theorem mem_sector {v : V} : v ∈ B.sector ↔ ∀ x, ∑ b, B.K b x v = ((∑ b, B.k b x : ℝ) : ℂ) • v := Iff.rfl

omit [DecidableEq ι] [Fintype ι] in
theorem P_K (b : ι) (x : X) (v : V) : B.P b (B.K b x v) = (B.k b x : ℂ) • B.P b v := by
  refine ext_inner_left ℂ fun w => ?_
  rw [← (B.P_proj b).isSymmetric, ← B.K_symm b x, B.K_ref, inner_smul_left, inner_smul_right,
    (B.P_proj b).isSymmetric]
  simp

/-- If all other blocks are in their reference states, block `b` has the right conserved quantities. -/
theorem conserved {v : V} (hv : v ∈ B.sector) (b : ι) :
    B.S b (B.prod (univ.erase b) v) = B.prod (univ.erase b) v := by
  refine B.S_right b _ fun x => ?_
  have hc : B.K b x (B.prod (univ.erase b) v) = B.prod (univ.erase b) (B.K b x v) :=
    congrArg (fun T : V →ₗ[ℂ] V => T v)
      (B.commute_prod (fun c hc => B.KP_comm b c x (Finset.ne_of_mem_erase hc).symm)).eq
  have hK : B.K b x v = ((∑ c, B.k c x : ℝ) : ℂ) • v - ∑ c ∈ univ.erase b, B.K c x v := by
    rw [← hv x, ← Finset.add_sum_erase univ _ (Finset.mem_univ b)]; abel
  have hE : ∀ c ∈ univ.erase b, B.prod (univ.erase b) (B.K c x v) =
      (B.k c x : ℂ) • B.prod (univ.erase b) v := by
    intro c hc
    have hi : insert c ((univ.erase b).erase c) = univ.erase b := Finset.insert_erase hc
    rw [← hi, B.prod_insert (Finset.notMem_erase _ _), B.prod_insert (Finset.notMem_erase _ _), B.P_K, map_smul]
  rw [hc, hK, map_sub, map_smul, map_sum, Finset.sum_congr rfl hE, ← Finset.sum_smul, ← sub_smul]
  congr 1
  rw [← Finset.add_sum_erase univ (fun c => B.k c x) (Finset.mem_univ b)]
  push_cast; ring

/-- The operator of a block: 0 on the reference state, 1 on other states with the right conserved quantities, 1/2 on the rest. -/
noncomputable def Y (b : ι) : V →ₗ[ℂ] V :=
  (1 / 2 : ℂ) • LinearMap.id + (1 / 2 : ℂ) • B.S b - B.P b

theorem Y_bound {v : V} (hv : v ∈ B.sector) (b : ι) :
    (‖v - B.P b v‖ ^ 2 + ‖B.prod (univ.erase b) (v - B.P b v)‖ ^ 2) / 2 ≤ (⟪v, B.Y b v⟫_ℂ).re := by
  set E := B.prod (univ.erase b) with hEdef
  have hE := B.prod_proj (univ.erase b)
  -- the expectation value of `Y`
  have hY : (⟪v, B.Y b v⟫_ℂ).re = ‖v - B.P b v‖ ^ 2 - ‖v - B.S b v‖ ^ 2 / 2 := by
    have h1 := inner_proj (B.S_proj b) v
    have h2 := inner_proj (B.P_proj b) v
    have h3 := pyth (B.S_proj b) v
    have h4 := pyth (B.P_proj b) v
    have h5 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have : ⟪v, B.Y b v⟫_ℂ = (1 / 2 : ℂ) * ⟪v, v⟫_ℂ + (1 / 2 : ℂ) * ⟪v, B.S b v⟫_ℂ - ⟪v, B.P b v⟫_ℂ := by
      simp [Y, inner_sub_right, inner_add_right, inner_smul_right]
    rw [this]
    have hh : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = z.re / 2 := by
      intro z; simp [Complex.mul_re]; ring
    rw [Complex.sub_re, Complex.add_re, hh, hh, h1, h2, h5]
    linarith
  -- `S b` contains the reference state, on both sides
  have hSP : ∀ w, B.S b (B.P b w) = B.P b w := fun w => B.S_right b _ fun x => B.K_ref b x w
  have hSE : B.S b (E v) = E v := B.conserved hv b
  have hcomm : ∀ w, B.S b (E w) = E (B.S b w) := fun w =>
    congrArg (fun T : V →ₗ[ℂ] V => T w)
      (B.commute_prod (T := B.S b) (s := univ.erase b)
        (fun c hc => B.SP_comm b c (Finset.ne_of_mem_erase hc).symm)).eq
  have hEP : ∀ w, B.P b (E w) = E (B.P b w) := fun w =>
    congrArg (fun T : V →ₗ[ℂ] V => T w)
      (B.commute_prod (T := B.P b) (s := univ.erase b) (fun c _ => B.P_comm b c)).eq
  set q := v - B.P b v with hq
  have hW : v - B.S b v = (q - E q) - B.S b (q - E q) := by
    have h1 : B.S b q = B.S b v - B.P b v := by rw [hq, map_sub, hSP]
    have h2 : B.S b (E q) = E q := by
      rw [hq, map_sub, map_sub, hSE, ← hEP, hSP]
    rw [map_sub (B.S b), h1, h2, hq]; abel
  have h6 := compl_le_of_proj (B.S_proj b) (q - E q)
  have h7 := pyth hE q
  rw [hY, hW]
  linarith

/-- **Half weights.**  On the sector, the sum of the block operators is at least one minus the projection on the product
of the reference states. -/
theorem half_weight {v : V} (hv : v ∈ B.sector) :
    ‖v‖ ^ 2 - ‖B.prod univ v‖ ^ 2 ≤ (⟪v, (∑ b, B.Y b) v⟫_ℂ).re := by
  have h1 := B.count_two univ v
  have h2 : (⟪v, (∑ b, B.Y b) v⟫_ℂ).re = ∑ b, (⟪v, B.Y b v⟫_ℂ).re := by
    rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
  have h3 := Finset.sum_le_sum fun b (_ : b ∈ univ) => B.Y_bound hv b
  rw [← Finset.sum_div] at h3
  rw [h2]
  linarith

/-- **Second level, form version.**  Let `Φ` be such that the product of the reference projections kills every state of the
sector orthogonal to `Φ`.  If `f` is a floor of `H - D ∑ Y` on the sector, then `H ≥ D + f` there. -/
theorem form_bound {H : V →ₗ[ℂ] V} {D f : ℝ} (hD : 0 ≤ D) {Φ : V}
    (hΦ : ∀ w ∈ B.sector, ⟪Φ, w⟫_ℂ = 0 → B.prod univ w = 0)
    (hf : ∀ w ∈ B.sector, f * ‖w‖ ^ 2 ≤ (⟪w, H w - (D : ℂ) • (∑ b, B.Y b) w⟫_ℂ).re)
    {w : V} (hw : w ∈ B.sector) (h0 : ⟪Φ, w⟫_ℂ = 0) :
    (D + f) * ‖w‖ ^ 2 ≤ (⟪w, H w⟫_ℂ).re := by
  have h1 := B.half_weight hw
  rw [hΦ w hw h0, norm_zero] at h1
  have h2 := hf w hw
  rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul] at h2
  nlinarith

/-- **Second level.**  Of two orthogonal eigenvectors of `H` in the sector, the larger eigenvalue is at least `D + f`. -/
theorem second_level {H : V →ₗ[ℂ] V} {D f : ℝ} (hD : 0 ≤ D) {Φ : V}
    (hΦ : ∀ w ∈ B.sector, ⟪Φ, w⟫_ℂ = 0 → B.prod univ w = 0)
    (hf : ∀ w ∈ B.sector, f * ‖w‖ ^ 2 ≤ (⟪w, H w - (D : ℂ) • (∑ b, B.Y b) w⟫_ℂ).re)
    {v₁ v₂ : V} {a₁ a₂ : ℝ} (h₁ : v₁ ∈ B.sector) (h₂ : v₂ ∈ B.sector) (n₁ : v₁ ≠ 0) (n₂ : v₂ ≠ 0)
    (e₁ : H v₁ = (a₁ : ℂ) • v₁) (e₂ : H v₂ = (a₂ : ℂ) • v₂) (h₀ : ⟪v₁, v₂⟫_ℂ = 0) :
    D + f ≤ max a₁ a₂ := by
  have h₀' : ⟪v₂, v₁⟫_ℂ = 0 := inner_eq_zero_symm.mp h₀
  have self : ∀ u : V, ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := fun u => by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  by_cases hc : ⟪Φ, v₁⟫_ℂ = 0
  · have h := B.form_bound hD hΦ hf h₁ hc
    rw [e₁, inner_smul_right, self, Complex.re_ofReal_mul, Complex.ofReal_re] at h
    have hp : 0 < ‖v₁‖ ^ 2 := by positivity
    exact le_trans (le_of_mul_le_mul_right h hp) (le_max_left _ _)
  · set c₁ := ⟪Φ, v₁⟫_ℂ with hc₁
    set c₂ := ⟪Φ, v₂⟫_ℂ with hc₂
    set w := c₂ • v₁ - c₁ • v₂ with hw
    have hwS : w ∈ B.sector := B.sector.sub_mem (B.sector.smul_mem _ h₁) (B.sector.smul_mem _ h₂)
    have hw0 : ⟪Φ, w⟫_ℂ = 0 := by
      rw [hw, inner_sub_right, inner_smul_right, inner_smul_right, ← hc₁, ← hc₂]; ring
    have h := B.form_bound hD hΦ hf hwS hw0
    have ns : ∀ z : ℂ, (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hn : ‖w‖ ^ 2 = ‖c₂‖ ^ 2 * ‖v₁‖ ^ 2 + ‖c₁‖ ^ 2 * ‖v₂‖ ^ 2 := by
      have : ⟪w, w⟫_ℂ = ((‖c₂‖ ^ 2 * ‖v₁‖ ^ 2 + ‖c₁‖ ^ 2 * ‖v₂‖ ^ 2 : ℝ) : ℂ) := by
        rw [hw]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h₀, h₀', self v₁, self v₂]
        push_cast
        have a := ns c₁; have b := ns c₂
        push_cast at a b
        linear_combination (‖v₁‖ ^ 2 : ℂ) * b + (‖v₂‖ ^ 2 : ℂ) * a
      rw [self] at this
      exact_mod_cast this
    have hH : (⟪w, H w⟫_ℂ).re = a₁ * (‖c₂‖ ^ 2 * ‖v₁‖ ^ 2) + a₂ * (‖c₁‖ ^ 2 * ‖v₂‖ ^ 2) := by
      have : ⟪w, H w⟫_ℂ = ((a₁ * (‖c₂‖ ^ 2 * ‖v₁‖ ^ 2) + a₂ * (‖c₁‖ ^ 2 * ‖v₂‖ ^ 2) : ℝ) : ℂ) := by
        rw [hw, map_sub, map_smul, map_smul, e₁, e₂]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h₀, h₀', self v₁, self v₂]
        push_cast
        have a := ns c₁; have b := ns c₂
        push_cast at a b
        linear_combination (a₁ * ‖v₁‖ ^ 2 : ℂ) * b + (a₂ * ‖v₂‖ ^ 2 : ℂ) * a
      rw [this, Complex.ofReal_re]
    rw [hn, hH] at h
    have p₁ : 0 ≤ ‖c₂‖ ^ 2 * ‖v₁‖ ^ 2 := by positivity
    have p₂ : 0 < ‖c₁‖ ^ 2 * ‖v₂‖ ^ 2 := by
      have := norm_pos_iff.mpr hc; have := norm_pos_iff.mpr n₂; positivity
    have q₁ := mul_le_mul_of_nonneg_right (le_max_left a₁ a₂) p₁
    have q₂ := mul_le_mul_of_nonneg_right (le_max_right a₁ a₂) p₂.le
    refine le_of_mul_le_mul_right ?_ (add_pos_of_nonneg_of_pos p₁ p₂)
    linarith

end Blocks

section Temple

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- **Temple's inequality.**  `e` is an eigenvalue with eigenvector `φ`; every eigenvector orthogonal to `φ` belongs to a
level at least `μ`, unless `e` itself is.  Then a unit vector with energy `E < μ` gives a floor under `e`. -/
theorem temple {T : W →ₗ[ℂ] W} (hT : T.IsSymmetric) {e μ E : ℝ} {φ ψ : W} (hφ : T φ = (e : ℂ) • φ)
    (gap : ∀ (v : W) (c : ℝ), v ≠ 0 → T v = (c : ℂ) • v → ⟪φ, v⟫_ℂ = 0 → μ ≤ max e c)
    (hψ : ‖ψ‖ = 1) (hE : E = (⟪ψ, T ψ⟫_ℂ).re) (hμ : E < μ) :
    E - ‖T ψ - (E : ℂ) • ψ‖ ^ 2 / (μ - E) ≤ e := by
  have hpos : 0 < μ - E := sub_pos.mpr hμ
  rcases le_or_gt E e with h | h
  · have : 0 ≤ ‖T ψ - (E : ℂ) • ψ‖ ^ 2 / (μ - E) := by positivity
    linarith
  · let b := hT.eigenvectorBasis rfl
    let l := hT.eigenvalues rfl
    have hb : ∀ i, T (b i) = (l i : ℂ) • b i := fun i => hT.apply_eigenvectorBasis rfl i
    have hl : ∀ i, 0 ≤ (l i - e) * (l i - μ) := by
      intro i
      by_cases hi : l i = e
      · simp [hi]
      · have ho : ⟪φ, b i⟫_ℂ = 0 := by
          have h1 : ⟪T φ, b i⟫_ℂ = ⟪φ, T (b i)⟫_ℂ := hT φ (b i)
          rw [hφ, hb, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
          have h2 : ((e : ℂ) - l i) * ⟪φ, b i⟫_ℂ = 0 := by rw [sub_mul, h1, sub_self]
          rcases mul_eq_zero.mp h2 with h3 | h3
          · exact absurd (by exact_mod_cast (sub_eq_zero.mp h3).symm) hi
          · exact h3
        have hg := gap (b i) (l i) (b.orthonormal.ne_zero i) (hb i) ho
        rcases le_max_iff.mp hg with h3 | h3
        · linarith
        · exact mul_nonneg (by linarith) (by linarith)
    have hc : ∀ (i) (z : ℝ), ⟪b i, T ψ - (z : ℂ) • ψ⟫_ℂ = ((l i - z : ℝ) : ℂ) * ⟪b i, ψ⟫_ℂ := by
      intro i z
      rw [inner_sub_right, ← hT (b i) ψ, hb, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      push_cast; ring
    have hsum : 0 ≤ (⟪T ψ - (e : ℂ) • ψ, T ψ - (μ : ℂ) • ψ⟫_ℂ).re := by
      rw [← b.sum_inner_mul_inner, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [← inner_conj_symm, hc, hc, map_mul, Complex.conj_ofReal]
      have : ((l i - e : ℝ) : ℂ) * (starRingEnd ℂ) ⟪b i, ψ⟫_ℂ * (((l i - μ : ℝ) : ℂ) * ⟪b i, ψ⟫_ℂ) =
          (((l i - e) * (l i - μ) * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        have hz : (starRingEnd ℂ) ⟪b i, ψ⟫_ℂ * ⟪b i, ψ⟫_ℂ = ((‖⟪b i, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast at hz ⊢
        linear_combination ((l i : ℂ) - e) * ((l i : ℂ) - μ) * hz
      rw [this, Complex.ofReal_re]
      exact mul_nonneg (hl i) (by positivity)
    set r := T ψ - (E : ℂ) • ψ with hr
    have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
    have hreal : (⟪ψ, r⟫_ℂ).re = 0 := by
      rw [hr, inner_sub_right, inner_smul_right, hψψ, mul_one, Complex.sub_re, ← hE, Complex.ofReal_re, sub_self]
    have hreal' : (⟪r, ψ⟫_ℂ).re = 0 := by rw [← inner_conj_symm, Complex.conj_re, hreal]
    have hrr : (⟪r, r⟫_ℂ).re = ‖r‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hex : (⟪T ψ - (e : ℂ) • ψ, T ψ - (μ : ℂ) • ψ⟫_ℂ).re = ‖r‖ ^ 2 + (E - e) * (E - μ) := by
      have h1 : T ψ - (e : ℂ) • ψ = r + ((E - e : ℝ) : ℂ) • ψ := by
        rw [hr]; push_cast; rw [sub_smul]; abel
      have h2 : T ψ - (μ : ℂ) • ψ = r + ((E - μ : ℝ) : ℂ) • ψ := by
        rw [hr]; push_cast; rw [sub_smul]; abel
      rw [h1, h2, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, hψψ, Complex.conj_ofReal, Complex.add_re, Complex.add_re, Complex.add_re,
        hrr, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hreal, hreal', mul_one, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      ring
    rw [hex] at hsum
    rw [sub_le_comm, le_div_iff₀ hpos]
    linarith

end Temple

namespace Blocks

variable {ι X : Type*} [DecidableEq ι] [Fintype ι] (B : Blocks ι X V)

/-- **The whole method.**  `f` is a floor of `H - D ∑ Y` on the sector, `ψ` a trial state in the sector whose energy `E`
lies below `D + f`.  Then every eigenvalue `e` of `H` in the sector is at least `E - variance / (D + f - E)`. -/
theorem energy_floor [FiniteDimensional ℂ V] {H : V →ₗ[ℂ] V} (hH : H.IsSymmetric)
    (inv : ∀ v ∈ B.sector, H v ∈ B.sector) {D f : ℝ} (hD : 0 ≤ D) {Φ : V}
    (hΦ : ∀ w ∈ B.sector, ⟪Φ, w⟫_ℂ = 0 → B.prod univ w = 0)
    (hf : ∀ w ∈ B.sector, f * ‖w‖ ^ 2 ≤ (⟪w, H w - (D : ℂ) • (∑ b, B.Y b) w⟫_ℂ).re)
    {ψ : V} (hψS : ψ ∈ B.sector) (hψ : ‖ψ‖ = 1) (hE : (⟪ψ, H ψ⟫_ℂ).re < D + f)
    {φ : V} {e : ℝ} (hφS : φ ∈ B.sector) (hφ0 : φ ≠ 0) (hφ : H φ = (e : ℂ) • φ) :
    (⟪ψ, H ψ⟫_ℂ).re - ‖H ψ - ((⟪ψ, H ψ⟫_ℂ).re : ℂ) • ψ‖ ^ 2 / (D + f - (⟪ψ, H ψ⟫_ℂ).re) ≤ e := by
  let T : B.sector →ₗ[ℂ] B.sector := H.restrict inv
  have hT : T.IsSymmetric := hH.restrict_invariant inv
  have key := temple (T := T) hT (e := e) (μ := D + f) (E := (⟪ψ, H ψ⟫_ℂ).re) (φ := ⟨φ, hφS⟩) (ψ := ⟨ψ, hψS⟩)
    (by ext; exact hφ)
    (by
      intro v c hv hc h0
      exact B.second_level hD hΦ hf hφS v.2 hφ0 (fun h => hv (Subtype.ext h)) hφ (congrArg Subtype.val hc) h0)
    hψ rfl hE
  exact key

end Blocks

/-! ### A concrete model

Each block has a finite set `κ` of basis states with a charge `q`; `r` is the reference state of every block.  States of
the whole are functions of the configuration `ι → κ`.  This shows that the hypotheses can be met, and that the weight
`1/2` cannot be lowered. -/
section Model

variable {I : Type*} [Fintype I]

/-- multiplication by a real function -/
noncomputable def diag (g : I → ℝ) : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I where
  toFun v := WithLp.toLp 2 fun i => (g i : ℂ) * v i
  map_add' v w := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp; ring

omit [Fintype I] in
@[simp] theorem diag_apply (g : I → ℝ) (v : EuclideanSpace ℂ I) (i : I) : diag g v i = (g i : ℂ) * v i := rfl

theorem diag_symm (g : I → ℝ) : (diag g).IsSymmetric := by
  intro v w
  simp only [PiLp.inner_apply, diag_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype I] in
theorem diag_comm (g h : I → ℝ) : Commute (diag g) (diag h) := by
  ext v i
  change (g i : ℂ) * ((h i : ℂ) * v i) = (h i : ℂ) * ((g i : ℂ) * v i)
  ring

theorem diag_proj {g : I → ℝ} (h : ∀ i, g i * g i = g i) : (diag g).IsSymmetricProjection := by
  refine ⟨?_, diag_symm g⟩
  ext v i
  change (g i : ℂ) * ((g i : ℂ) * v i) = (g i : ℂ) * v i
  rw [← mul_assoc, ← Complex.ofReal_mul, h]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- blocks with charges `q` and reference state `r` -/
noncomputable def model (q : κ → ℝ) (r : κ) : Blocks ι Unit (EuclideanSpace ℂ (ι → κ)) where
  P b := diag fun x => if x b = r then 1 else 0
  S b := diag fun x => if q (x b) = q r then 1 else 0
  K b _ := diag fun x => q (x b)
  k _ _ := q r
  P_proj b := diag_proj fun x => by by_cases h : x b = r <;> simp [h]
  S_proj b := diag_proj fun x => by by_cases h : q (x b) = q r <;> simp [h]
  K_symm b _ := diag_symm _
  P_comm a b := diag_comm _ _
  SP_comm a b _ := diag_comm _ _
  KP_comm a b _ _ := diag_comm _ _
  K_ref b _ v := by
    ext x
    by_cases h : x b = r <;> simp [h]
  S_right b v h := by
    ext x
    have h1 := congrArg (fun u : EuclideanSpace ℂ (ι → κ) => u x) (h ())
    simp only [diag_apply, PiLp.smul_apply, smul_eq_mul] at h1
    by_cases hq : q (x b) = q r
    · simp [hq]
    · have h2 : ((q (x b) : ℂ) - q r) * v x = 0 := by rw [sub_mul, h1, sub_self]
      have h3 : v x = 0 := by
        rcases mul_eq_zero.mp h2 with h4 | h4
        · exact absurd (by exact_mod_cast sub_eq_zero.mp h4) hq
        · exact h4
      simp [h3]

/-- **The weight 1/2 is the smallest possible.**  Give a wrong charge the weight `t` instead of `1/2`.  For every `t < 1/2`
there are two blocks and a unit vector in the sector, orthogonal to the reference state, on which the sum of the block
operators `t + (1 - t) S b - P b` is below 1: one electron moved from one block to the other. -/
theorem weight_below_half_fails {t : ℝ} (ht : t < 1 / 2) :
    ∃ (B : Blocks (Fin 2) Unit (EuclideanSpace ℂ (Fin 2 → Fin 3))) (v : EuclideanSpace ℂ (Fin 2 → Fin 3)),
      v ∈ B.sector ∧ ‖v‖ = 1 ∧ B.prod univ v = 0 ∧
      (⟪v, ∑ b, ((t : ℂ) • v + ((1 - t : ℝ) : ℂ) • B.S b v - B.P b v)⟫_ℂ).re < 1 := by
  let q : Fin 3 → ℝ := ![0, 1, -1]
  let c : Fin 2 → Fin 3 := ![1, 2]
  let B : Blocks (Fin 2) Unit (EuclideanSpace ℂ (Fin 2 → Fin 3)) := model q 0
  let v : EuclideanSpace ℂ (Fin 2 → Fin 3) := EuclideanSpace.single c 1
  have hd : ∀ g : (Fin 2 → Fin 3) → ℝ, diag g v = (g c : ℂ) • v := by
    intro g; ext x
    by_cases hx : x = c
    · subst hx; simp [v]
    · simp [v, hx]
  have hP : ∀ b, B.P b v = 0 := by
    intro b
    have : B.P b v = ((if c b = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) • v := hd _
    rw [this]; fin_cases b <;> simp [c]
  have hS : ∀ b, B.S b v = 0 := by
    intro b
    have : B.S b v = ((if q (c b) = q 0 then (1 : ℝ) else 0 : ℝ) : ℂ) • v := hd _
    rw [this]; fin_cases b <;> simp [c, q]
  have hn : ‖v‖ = 1 := by simp [v]
  refine ⟨B, v, ?_, hn, ?_, ?_⟩
  · intro x
    have : ∀ b, B.K b x v = (q (c b) : ℂ) • v := fun b => hd _
    have hk : ∀ b, B.k b x = q 0 := fun b => rfl
    rw [Fin.sum_univ_two, Fin.sum_univ_two, this, this, hk, hk]
    simp [q, c]
  · have hu : (univ : Finset (Fin 2)) = insert 0 {1} := by decide
    rw [hu, B.prod_insert (by decide), hP 0, map_zero]
  · simp only [hP, hS, smul_zero, add_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [two_smul, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
    norm_num
    linarith

end Model
end ProvedGaps
