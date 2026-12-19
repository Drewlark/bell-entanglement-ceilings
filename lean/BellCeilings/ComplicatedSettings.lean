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

section TwoSided

/-! ### Two-sided noisy access

Both settings are XORs of sources, and each outcome reads its own setting and the other side's sources through
private channels. Averaged over sources and noise, each side's outcome has the form `u + ε σ v` with `|u| + |v| ≤ 1`
(the diamond), and the CHSH value of any such pair is at most `2 + 2 max(ε_A, ε_B)` (`diamond_chsh_le`). With
`ε = ∏ βᵢ` this gives `two_sided_noisy_access_le`; it is exact for one source per side. -/

/-- The CHSH sign on bits: `-1` at `(true, true)`. -/
def chshB (x y : Bool) : ℝ := if x && y then -1 else 1

lemma abs_add_abs_sub_le_two {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a + b| + |a - b| ≤ 2 := by
  rcases abs_le.mp ha with ⟨ha1, ha2⟩
  rcases abs_le.mp hb with ⟨hb1, hb2⟩
  rcases abs_cases (a + b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (a - b) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    linarith

lemma bracket_le (u v X Y e : ℝ) (huv : |u| + |v| ≤ 1) (he : 0 ≤ e) :
    u * X + e * v * Y ≤ max |X| (e * |Y|) := by
  set M := max |X| (e * |Y|)
  have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg X)
  have h1 : u * X ≤ |u| * M :=
    calc u * X ≤ |u * X| := le_abs_self _
      _ = |u| * |X| := abs_mul _ _
      _ ≤ |u| * M := mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg u)
  have h2 : e * v * Y ≤ |v| * M :=
    calc e * v * Y ≤ |e * v * Y| := le_abs_self _
      _ = |v| * (e * |Y|) := by rw [abs_mul, abs_mul, abs_of_nonneg he]; ring
      _ ≤ |v| * M := mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg v)
  have h3 : (|u| + |v|) * M ≤ M := mul_le_of_le_one_left hM huv
  nlinarith

/-- **The diamond bound.** If Alice's averaged outcome is `u_x + ε_A σ_y v_x` and Bob's is `p_y + ε_B σ_x q_y`, with
`|u_x| + |v_x| ≤ 1` and `|p_y| + |q_y| ≤ 1`, the CHSH value is at most `2 + 2 max(ε_A, ε_B)`. -/
theorem diamond_chsh_le (eA eB : ℝ) (hA0 : 0 ≤ eA) (hA1 : eA ≤ 1) (hB0 : 0 ≤ eB) (hB1 : eB ≤ 1)
    (u v p q : Bool → ℝ) (huv : ∀ x, |u x| + |v x| ≤ 1) (hpq : ∀ y, |p y| + |q y| ≤ 1) :
    ∑ x, ∑ y, chshB x y * ((u x + eA * bitSign y * v x) * (p y + eB * bitSign x * q y)) ≤
      2 + 2 * max eA eB := by
  -- group by Alice's setting
  set Pp := p false + p true; set Pm := p false - p true
  set Qp := q false + q true; set Qm := q false - q true
  have hS : ∑ x, ∑ y, chshB x y * ((u x + eA * bitSign y * v x) * (p y + eB * bitSign x * q y)) =
      (u false * (Pp + eB * Qp) + eA * v false * (Pm + eB * Qm)) +
      (u true * (Pm - eB * Qm) + eA * v true * (Pp - eB * Qp)) := by
    simp only [Fintype.sum_bool, chshB, bitSign, Bool.and_self, Bool.and_false, Bool.false_and, Pp, Pm, Qp, Qm]
    norm_num; ring
  rw [hS]
  have b0 := bracket_le (u false) (v false) (Pp + eB * Qp) (Pm + eB * Qm) eA (huv false) hA0
  have b1 := bracket_le (u true) (v true) (Pm - eB * Qm) (Pp - eB * Qp) eA (huv true) hA0
  -- bounds on the pieces
  have hp0 : |p false| ≤ 1 := by linarith [abs_nonneg (q false), hpq false]
  have hp1 : |p true| ≤ 1 := by linarith [abs_nonneg (q true), hpq true]
  have hq0 : |q false| ≤ 1 := by linarith [abs_nonneg (p false), hpq false]
  have hq1 : |q true| ≤ 1 := by linarith [abs_nonneg (p true), hpq true]
  have hPP : |Pp| + |Pm| ≤ 2 := abs_add_abs_sub_le_two hp0 hp1
  have hQQ : |Qp| + |Qm| ≤ 2 := abs_add_abs_sub_le_two hq0 hq1
  have hPQp : |Pp| + |Qp| ≤ 2 := by
    have h1 : |Pp| ≤ |p false| + |p true| := abs_add_le _ _
    have h2 : |Qp| ≤ |q false| + |q true| := abs_add_le _ _
    linarith [hpq false, hpq true]
  have hPQm : |Pm| + |Qm| ≤ 2 := by
    have h1 : |Pm| ≤ |p false| + |p true| := abs_sub _ _
    have h2 : |Qm| ≤ |q false| + |q true| := abs_sub _ _
    linarith [hpq false, hpq true]
  have t1 : |Pp + eB * Qp| ≤ |Pp| + eB * |Qp| := by
    have := abs_add_le Pp (eB * Qp); rwa [abs_mul, abs_of_nonneg hB0] at this
  have t2 : |Pm + eB * Qm| ≤ |Pm| + eB * |Qm| := by
    have := abs_add_le Pm (eB * Qm); rwa [abs_mul, abs_of_nonneg hB0] at this
  have t3 : |Pm - eB * Qm| ≤ |Pm| + eB * |Qm| := by
    have := abs_sub Pm (eB * Qm); rwa [abs_mul, abs_of_nonneg hB0] at this
  have t4 : |Pp - eB * Qp| ≤ |Pp| + eB * |Qp| := by
    have := abs_sub Pp (eB * Qp); rwa [abs_mul, abs_of_nonneg hB0] at this
  have hQp1 : eB * |Qp| ≤ |Qp| := mul_le_of_le_one_left (abs_nonneg _) hB1
  have hQm1 : eB * |Qm| ≤ |Qm| := mul_le_of_le_one_left (abs_nonneg _) hB1
  have hQsum : eB * (|Qp| + |Qm|) ≤ 2 * eB := by nlinarith
  have hmaxA : eA ≤ max eA eB := le_max_left _ _
  have hmaxB : eB ≤ max eA eB := le_max_right _ _
  have hAB : eA * eB ≤ 1 := by nlinarith
  -- the four ways the two maxima can resolve
  have c1 : |Pp + eB * Qp| + |Pm - eB * Qm| ≤ 2 + 2 * max eA eB := by nlinarith
  have c2 : eA * |Pm + eB * Qm| + eA * |Pp - eB * Qp| ≤ 2 + 2 * max eA eB := by
    have : |Pm + eB * Qm| + |Pp - eB * Qp| ≤ 2 + 2 * eB := by nlinarith
    have h' : eA * (|Pm + eB * Qm| + |Pp - eB * Qp|) ≤ eA * (2 + 2 * eB) :=
      mul_le_mul_of_nonneg_left this hA0
    nlinarith
  have c3 : |Pp + eB * Qp| + eA * |Pp - eB * Qp| ≤ 2 + 2 * max eA eB := by
    have hs : |Pp| + eB * |Qp| ≤ 2 := by linarith
    have h' : eA * |Pp - eB * Qp| ≤ eA * (|Pp| + eB * |Qp|) := mul_le_mul_of_nonneg_left t4 hA0
    have h'' : eA * (|Pp| + eB * |Qp|) ≤ eA * 2 := mul_le_mul_of_nonneg_left hs hA0
    linarith
  have c4 : eA * |Pm + eB * Qm| + |Pm - eB * Qm| ≤ 2 + 2 * max eA eB := by
    have hs : |Pm| + eB * |Qm| ≤ 2 := by linarith
    have h' : eA * |Pm + eB * Qm| ≤ eA * (|Pm| + eB * |Qm|) := mul_le_mul_of_nonneg_left t2 hA0
    have h'' : eA * (|Pm| + eB * |Qm|) ≤ eA * 2 := mul_le_mul_of_nonneg_left hs hA0
    linarith
  rcases le_total |Pp + eB * Qp| (eA * |Pm + eB * Qm|) with h | h <;>
    rcases le_total |Pm - eB * Qm| (eA * |Pp - eB * Qp|) with h' | h' <;>
    simp only [max_eq_left, max_eq_right, h, h'] at b0 b1 <;> linarith

variable {K K' : ℕ}

/-- Average of `f` over the source strings whose XOR is `y`. -/
noncomputable def fibreAvg (y : Bool) (f : (Fin K → Bool) → ℝ) : ℝ :=
  (∑ s ∈ univ.filter (fun s => xorAll s = y), f s) / (univ.filter (fun s : Fin K → Bool => xorAll s = y)).card

lemma fibreAvg_eq (hK : 0 < K) (y : Bool) (f : (Fin K → Bool) → ℝ) :
    fibreAvg y f = (∑ s, f s) / 2 ^ K + bitSign y * ((∑ s, f s * ∏ i, bitSign (s i)) / 2 ^ K) := by
  unfold fibreAvg
  have hcard : ((univ.filter (fun s : Fin K → Bool => xorAll s = y)).card : ℝ) = 2 ^ K / 2 := by
    rw [balanced_card _ (balanced_xorAll hK) y]; simp [Fintype.card_bool, Fintype.card_fin]
  have hind : ∀ s : Fin K → Bool, (if xorAll s = y then f s else 0) =
      (f s + bitSign y * (f s * ∏ i, bitSign (s i))) / 2 := by
    intro s
    rw [← bitSign_xorAll]
    cases y <;> cases xorAll s <;> simp [bitSign]
  rw [Finset.sum_filter, Finset.sum_congr rfl (fun s _ => hind s), ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.mul_sum, hcard]
  field_simp

/-- A response bounded by `1` has `|E f| + |E f χ| ≤ 1`, with `χ` the XOR sign: the diamond. -/
lemma diamond_of_bounded (hK : 0 < K) (f : (Fin K → Bool) → ℝ) (hf : ∀ s, |f s| ≤ 1) :
    |(∑ s, f s) / 2 ^ K| + |(∑ s, f s * ∏ i, bitSign (s i)) / 2 ^ K| ≤ 1 := by
  have hN : (0 : ℝ) < 2 ^ K := by positivity
  have hchi : ∀ s : Fin K → Bool, ∏ i, bitSign (s i) = 1 ∨ ∏ i, bitSign (s i) = -1 := by
    intro s; rw [← bitSign_xorAll]; cases xorAll s <;> simp [bitSign]
  have hsum0 : ∑ s : Fin K → Bool, ∏ i, bitSign (s i) = 0 := by
    simp_rw [← bitSign_xorAll]; exact sum_bitSign_xorAll hK
  have hcount : ∑ _s : Fin K → Bool, (1 : ℝ) = 2 ^ K := by
    simp [Fintype.card_bool, Fintype.card_fin]
  -- |E f(1 ± χ)| ≤ E (1 ± χ) = 1
  have hplus : |(∑ s, f s) + (∑ s, f s * ∏ i, bitSign (s i))| ≤ 2 ^ K := by
    rw [← Finset.sum_add_distrib]
    calc |∑ s, (f s + f s * ∏ i, bitSign (s i))| ≤ ∑ s, |f s + f s * ∏ i, bitSign (s i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Fin K → Bool, (1 + ∏ i, bitSign (s i)) := Finset.sum_le_sum (fun s _ => by
          rcases hchi s with h | h <;> rw [h]
          · have := hf s; rw [show f s + f s * 1 = 2 * f s by ring, abs_mul]; norm_num; linarith
          · simp)
      _ = 2 ^ K := by rw [Finset.sum_add_distrib, hsum0, hcount, add_zero]
  have hminus : |(∑ s, f s) - (∑ s, f s * ∏ i, bitSign (s i))| ≤ 2 ^ K := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ s, (f s - f s * ∏ i, bitSign (s i))| ≤ ∑ s, |f s - f s * ∏ i, bitSign (s i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Fin K → Bool, (1 - ∏ i, bitSign (s i)) := Finset.sum_le_sum (fun s _ => by
          rcases hchi s with h | h <;> rw [h]
          · simp
          · have := hf s; rw [show f s - f s * -1 = 2 * f s by ring, abs_mul]; norm_num; linarith)
      _ = 2 ^ K := by rw [Finset.sum_sub_distrib, hsum0, hcount, sub_zero]
  set a := (∑ s, f s); set b := (∑ s, f s * ∏ i, bitSign (s i))
  rw [abs_div, abs_div, abs_of_pos hN, ← add_div, div_le_one hN]
  rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
    rcases abs_cases (a + b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (a - b) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    linarith

/-- Alice's outcome averaged over Bob's sources (given his setting `y`) and her channel noise. -/
noncomputable def sideAvg (β : Fin K → ℝ) (g : (Fin K → Bool) → ℝ) (y : Bool) : ℝ :=
  fibreAvg y (fun s => ∑ n, noiseProb β n * g (xorVec s n))

lemma sideAvg_eq (hK : 0 < K) (β : Fin K → ℝ) (g : (Fin K → Bool) → ℝ) (y : Bool) :
    sideAvg β g y = (∑ u, g u) / 2 ^ K + (∏ i, β i) * bitSign y * ((∑ u, g u * ∏ i, bitSign (u i)) / 2 ^ K) := by
  unfold sideAvg
  rw [fibreAvg_eq hK]
  have h1 : ∑ s : Fin K → Bool, ∑ n, noiseProb β n * g (xorVec s n) = ∑ u, g u := by
    rw [Finset.sum_comm]
    have : ∀ n, ∑ s : Fin K → Bool, noiseProb β n * g (xorVec s n) = noiseProb β n * ∑ u, g u := by
      intro n
      rw [← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv ⟨fun s => xorVec s n, fun s => xorVec s n, fun s => xorVec_xorVec s n,
        fun s => xorVec_xorVec s n⟩ _ _ (fun s => rfl)
    simp_rw [this, ← Finset.sum_mul, sum_noiseProb, one_mul]
  have h2 : ∑ s : Fin K → Bool, (∑ n, noiseProb β n * g (xorVec s n)) * ∏ i, bitSign (s i) =
      (∏ i, β i) * ∑ u, g u * ∏ i, bitSign (u i) := by
    have := sum_noisyNear_sign (Λ := Unit) β (fun _ u _ => g u) true ()
    simpa [noisyNear] using this
  rw [h1, h2]; ring

/-- **Two-sided noisy access to XOR settings.** Alice's setting is the XOR of her `K` uniform sources and Bob's of
his `K'`; Alice's outcome `a x (Bob's sources, seen through her channels)` and Bob's `b y (Alice's sources, seen
through his)` lie in `[-1, 1]`; the channels have biases `βA`, `βB` and private, independent noise. Given the
settings, the two outcomes are independent, so `E(x, y)` is the product of the two averages, and
`S ≤ 2 + 2 max(∏ βA, ∏ βB)`. Shared randomness only mixes such models, so the bound holds with it too. -/
theorem two_sided_noisy_access_le (hK : 0 < K) (hK' : 0 < K') (βA : Fin K' → ℝ) (βB : Fin K → ℝ)
    (hβA : ∀ i, 0 ≤ βA i ∧ βA i ≤ 1) (hβB : ∀ i, 0 ≤ βB i ∧ βB i ≤ 1)
    (a : Bool → (Fin K' → Bool) → ℝ) (b : Bool → (Fin K → Bool) → ℝ)
    (ha : ∀ x u, |a x u| ≤ 1) (hb : ∀ y u, |b y u| ≤ 1) :
    ∑ x, ∑ y, chshB x y * (sideAvg βA (a x) y * sideAvg βB (b y) x) ≤
      2 + 2 * max (∏ i, βA i) (∏ i, βB i) := by
  have hεA0 : 0 ≤ ∏ i, βA i := Finset.prod_nonneg (fun i _ => (hβA i).1)
  have hεA1 : ∏ i, βA i ≤ 1 := Finset.prod_le_one₀ (fun i _ => (hβA i).1) (fun i _ => (hβA i).2)
  have hεB0 : 0 ≤ ∏ i, βB i := Finset.prod_nonneg (fun i _ => (hβB i).1)
  have hεB1 : ∏ i, βB i ≤ 1 := Finset.prod_le_one₀ (fun i _ => (hβB i).1) (fun i _ => (hβB i).2)
  have h := diamond_chsh_le (∏ i, βA i) (∏ i, βB i) hεA0 hεA1 hεB0 hεB1
    (fun x => (∑ u, a x u) / 2 ^ K') (fun x => (∑ u, a x u * ∏ i, bitSign (u i)) / 2 ^ K')
    (fun y => (∑ u, b y u) / 2 ^ K) (fun y => (∑ u, b y u * ∏ i, bitSign (u i)) / 2 ^ K)
    (fun x => diamond_of_bounded hK' (a x) (ha x)) (fun y => diamond_of_bounded hK (b y) (hb y))
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [sideAvg_eq hK', sideAvg_eq hK]

end TwoSided

end CorrelationBudget
