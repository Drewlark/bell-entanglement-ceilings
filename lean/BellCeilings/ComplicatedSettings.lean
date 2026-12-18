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

When the far setting is the XOR of `K` source bits and the near outcome sees each source through a private noisy
channel with bias `βᵢ`, the reduction and the piling-up lemma give `S ≤ 2 + 2 ∏ᵢ βᵢ` (`noisy_access_chsh_le`).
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

section NoisyAccess

/-! ### Noisy access to the sources of an XOR setting

The far setting is the XOR of `K` source bits. The near outcome sees the sources only through private binary
channels: source `i` is flipped with probability `(1 - βᵢ)/2`, independently of everything else, so the near side
predicts each source with bias `βᵢ`. Then `S ≤ 2 + 2 ∏ᵢ βᵢ` (`noisy_access_chsh_le`): the piling-up lemma, combined
with the circuit-evaluation reduction. With equal biases, `S ≤ 2 + 2 β^K` (`noisy_access_chsh_le_pow`). -/

variable {Λ : Type*} [Fintype Λ] {K : ℕ}

/-- The XOR of `K` bits. -/
def xorAll (y : Fin K → Bool) : Bool := decide ((univ.filter (fun i => y i = true)).card % 2 = 1)

/-- Bitwise XOR of two `K`-bit strings. -/
def xorVec (y n : Fin K → Bool) : Fin K → Bool := fun i => xor (y i) (n i)

lemma bitSign_xor (a b : Bool) : bitSign (xor a b) = bitSign a * bitSign b := by
  cases a <;> cases b <;> simp [bitSign]

lemma bitSign_xorAll (y : Fin K → Bool) : bitSign (xorAll y) = ∏ i, bitSign (y i) := by
  have hprod : ∏ i, bitSign (y i) = (-1 : ℝ) ^ (univ.filter (fun i => y i = true)).card := by
    simp only [bitSign]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [hprod, neg_one_pow_eq_pow_mod_two]
  unfold xorAll
  rcases Nat.mod_two_eq_zero_or_one (univ.filter (fun i => y i = true)).card with h | h <;>
    simp [h, bitSign]

lemma sum_bitSign_xorAll (hK : 0 < K) : ∑ y : Fin K → Bool, bitSign (xorAll y) = 0 := by
  simp_rw [bitSign_xorAll]
  rw [← Fintype.prod_sum (fun (_ : Fin K) (b : Bool) => bitSign b)]
  have h0 : ∑ b : Bool, bitSign b = 0 := by simp [bitSign]
  rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, hK⟩ : Fin K)) h0]

lemma balanced_xorAll (hK : 0 < K) : Balanced (xorAll (K := K)) := by
  have hsum := sum_bitSign_xorAll hK
  simp only [bitSign] at hsum
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  simp only [Bool.not_eq_true] at hsum
  unfold Balanced
  have : ((univ.filter (fun y : Fin K → Bool => xorAll y = true)).card : ℝ) =
      (univ.filter (fun y : Fin K → Bool => xorAll y = false)).card := by linarith
  exact_mod_cast this

/-- Law of the channel noise: bit `i` is flipped with probability `(1 - βᵢ)/2`. -/
noncomputable def noiseProb (β : Fin K → ℝ) (n : Fin K → Bool) : ℝ :=
  ∏ i, (if n i then (1 - β i) / 2 else (1 + β i) / 2)

/-- The near outcome when it reads the sources through the noisy channels: the noise-average of `g`. -/
noncomputable def noisyNear (β : Fin K → ℝ) (g : Bool → (Fin K → Bool) → Λ → ℝ) :
    Bool → (Fin K → Bool) → Λ → ℝ :=
  fun x y l => ∑ n, noiseProb β n * g x (xorVec y n) l

lemma noiseProb_nonneg (β : Fin K → ℝ) (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ 1) (n : Fin K → Bool) :
    0 ≤ noiseProb β n :=
  Finset.prod_nonneg (fun i _ => by
    have := hβ i; split_ifs <;> linarith)

lemma sum_noiseProb (β : Fin K → ℝ) : ∑ n, noiseProb β n = 1 := by
  unfold noiseProb
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b then (1 - β i) / 2 else (1 + β i) / 2)]
  exact Finset.prod_eq_one (fun i _ => by simp; ring)

/-- Piling-up: the noise's average sign is `∏ᵢ βᵢ`. -/
lemma sum_noiseProb_sign (β : Fin K → ℝ) : ∑ n, noiseProb β n * ∏ i, bitSign (n i) = ∏ i, β i := by
  unfold noiseProb
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (if b then (1 - β i) / 2 else (1 + β i) / 2) * bitSign b)]
  exact Finset.prod_congr rfl (fun i _ => by simp [bitSign]; ring)

lemma xorVec_xorVec (y n : Fin K → Bool) : xorVec (xorVec y n) n = y := by
  funext i; simp [xorVec]

/-- Shifting by the noise multiplies the XOR character by the noise's sign. -/
lemma sum_shift (f : (Fin K → Bool) → ℝ) (n : Fin K → Bool) :
    ∑ y, f (xorVec y n) * ∏ i, bitSign (y i) = (∏ i, bitSign (n i)) * ∑ u, f u * ∏ i, bitSign (u i) := by
  let e : (Fin K → Bool) ≃ (Fin K → Bool) :=
    ⟨fun y => xorVec y n, fun y => xorVec y n, fun y => xorVec_xorVec y n, fun y => xorVec_xorVec y n⟩
  rw [Fintype.sum_equiv e (fun y => f (xorVec y n) * ∏ i, bitSign (y i))
    (fun u => f u * ∏ i, bitSign (xorVec u n i)) (fun y => by simp [e, xorVec_xorVec])]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  simp only [xorVec, bitSign_xor, Finset.prod_mul_distrib]
  ring

omit [Fintype Λ] in
/-- The near outcome's correlation with the XOR is `∏ᵢ βᵢ` times that of the noiseless response `g`. -/
lemma sum_noisyNear_sign (β : Fin K → ℝ) (g : Bool → (Fin K → Bool) → Λ → ℝ) (x : Bool) (l : Λ) :
    ∑ y, noisyNear β g x y l * ∏ i, bitSign (y i) = (∏ i, β i) * ∑ u, g x u l * ∏ i, bitSign (u i) := by
  unfold noisyNear
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_shift (fun u => g x u l)]
  rw [← sum_noiseProb_sign β, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  ring

/-- **Noisy access to an XOR setting.** If the far setting is the XOR of `K ≥ 1` uniform source bits, the far
outcome reads them only through that XOR, and the near outcome sees each source through a private channel with bias
`βᵢ ∈ [0, 1]`, then `S ≤ 2 + 2 ∏ᵢ βᵢ`. -/
theorem noisy_access_chsh_le (hK : 0 < K) (w : Λ → ℝ) (hw : IsDist w) (β : Fin K → ℝ)
    (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ 1) (g : Bool → (Fin K → Bool) → Λ → ℝ) (hg : ∀ x u l, |g x u l| ≤ 1)
    (B : Bool → Λ → ℝ) (hB : ∀ b l, B b l = 1 ∨ B b l = -1) :
    fibreChsh w xorAll (noisyNear β g) B ≤ 2 + 2 * ∏ i, β i := by
  have hA : ∀ x y l, |noisyNear β g x y l| ≤ 1 := by
    intro x y l
    calc |noisyNear β g x y l| ≤ ∑ n, |noiseProb β n * g x (xorVec y n) l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n, noiseProb β n := Finset.sum_le_sum (fun n _ => by
          rw [abs_mul, abs_of_nonneg (noiseProb_nonneg β hβ n)]
          exact mul_le_of_le_one_right (noiseProb_nonneg β hβ n) (hg x _ l))
      _ = 1 := sum_noiseProb β
  obtain ⟨l, x, σ, hσ, hred⟩ := circuit_reduction w hw xorAll (balanced_xorAll hK) (noisyNear β g) B hA hB
  have hN : (0 : ℝ) < Fintype.card (Fin K → Bool) := by exact_mod_cast Fintype.card_pos
  have hP : 0 ≤ ∏ i, β i := Finset.prod_nonneg (fun i _ => (hβ i).1)
  set T := ∑ u, g x u l * ∏ i, bitSign (u i)
  have hT : |T| ≤ Fintype.card (Fin K → Bool) := sum_abs_le_card _ (fun u => by
    rw [← bitSign_xorAll, abs_mul]
    have : |bitSign (xorAll u)| = 1 := by unfold bitSign; split_ifs <;> simp
    rw [this, mul_one]; exact hg x u l)
  have hsum : ∑ y, σ * noisyNear β g x y l * bitSign (xorAll y) = σ * ((∏ i, β i) * T) := by
    simp_rw [bitSign_xorAll, mul_assoc, ← Finset.mul_sum, sum_noisyNear_sign]
    rfl
  rw [hsum] at hred
  have hσT : σ * ((∏ i, β i) * T) ≤ (∏ i, β i) * Fintype.card (Fin K → Bool) := by
    have h1 : σ * T ≤ |T| := by
      rcases hσ with rfl | rfl
      · simpa using le_abs_self T
      · simpa using neg_le_abs T
    calc σ * ((∏ i, β i) * T) = (∏ i, β i) * (σ * T) := by ring
      _ ≤ (∏ i, β i) * |T| := mul_le_mul_of_nonneg_left h1 hP
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hP
  have : (fibreChsh w xorAll (noisyNear β g) B - 2) / 2 ≤ ∏ i, β i := by
    calc _ ≤ σ * ((∏ i, β i) * T) / Fintype.card (Fin K → Bool) := hred
      _ ≤ (∏ i, β i) * Fintype.card (Fin K → Bool) / Fintype.card (Fin K → Bool) :=
          div_le_div_of_nonneg_right hσT hN.le
      _ = ∏ i, β i := by field_simp
  linarith

/-- **Equal biases**: `S ≤ 2 + 2 β^K`. So a CHSH value `S` forces `β ≥ ((S - 2)/2)^{1/K}`. -/
theorem noisy_access_chsh_le_pow (hK : 0 < K) (w : Λ → ℝ) (hw : IsDist w) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (g : Bool → (Fin K → Bool) → Λ → ℝ) (hg : ∀ x u l, |g x u l| ≤ 1)
    (B : Bool → Λ → ℝ) (hB : ∀ b l, B b l = 1 ∨ B b l = -1) :
    fibreChsh w xorAll (noisyNear (fun _ => β) g) B ≤ 2 + 2 * β ^ K := by
  have h := noisy_access_chsh_le hK w hw (fun _ => β) (fun _ => ⟨hβ0, hβ1⟩) g hg B hB
  simpa [Finset.prod_const] using h

end NoisyAccess

end CorrelationBudget
