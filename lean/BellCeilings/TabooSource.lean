/-
Copyright (c) 2026. Released under the MIT license.

# Hard-exclusion taboo source for `1 + cos Δ`

Consider a positive-weight nearest-neighbour random walk (steps `0, ±1`) on the `N`-cycle
(`N ≥ 4`, even) with the antipode `Δ = π` forbidden. Removing the antipode leaves the
`(N - 1)`-vertex path `P_{N-1}` indexed by `j : Fin (N - 1)` representing offset `j.val + 1 ∈ {1, …, N - 1}`
from the antipode, i.e., relative angle `Δ(j) = 2π(j + 1)/N - π ∈ (-π, π)`.

Counting all surviving histories with `T` steps before and `T` steps after the mid-time record
gives mid-time weight `W_T(j) = ((A_N^T · 1)_j)^2` (and `0` at the forbidden antipode).
This module proves:

1. **Exact orthonormal eigenbasis (`pathTransfer_mulVec_pathMode`, `pathMode_orthonormal`):**
   `v_m(j) = √(2/N) sin(π (m+1)(j+1) / N)` with eigenvalues `λ_m = 1 + 2 cos(π(m+1)/N)`.
2. **Even-mode cancellation (`pathMode_sum_even_eq_zero`):**
   Every even mode (`Even (m + 1)`) has zero overlap `∑_j v_m(j) = 0` with the uniform start/end `1`.
3. **Top eigenvector squared equals `1 + cos Δ` (`top_mode_sq_eq_one_add_cos`):**
   `N · v_0(j)^2 = 1 + cos(2π(j+1)/N - π)` identically for every `N ≥ 2` and `j`.
4. **Strict spectral dominance (`pathEigval_strict_gap_three`):**
   For every even `N ≥ 4`, `λ_0 = 1 + 2 cos(π/N) > 0`, and every mode `m ≥ 2` satisfies
   `|λ_m| ≤ |λ_2| < λ_0`, giving strict spectral ratio `r_3(N) = |1 + 2 cos(3π/N)| / (1 + 2 cos(π/N)) < 1`.
5. **Exact `T → ∞` limit and explicit exponential convergence rate (`taboo_normalized_coupling_rate`,
   `taboo_normalized_coupling_tendsto`):**
   For every even `N ≥ 4`, there is an explicit `C > 0` depending only on `N` such that for
   **all** `T : ℕ` and every `j : Fin (N - 1)`,
   `|N · W_T(j) / ∑_k W_T(k) - (1 + cos Δ(j))| ≤ C · r_3(N)^T`,
   and consequently `N · W_T(j) / ∑_k W_T(k) → 1 + cos Δ(j)` as `T → ∞`.
6. **Past-only (one-sided, `T_+ = 0`) taboo stays strictly local (`one_sided_taboo_chsh_eq`,
   `one_sided_taboo_chsh_lt_two`):**
   Without the future half, the quasi-stationary distribution `cos(Δ/2)` gives CHSH
   `4 (cos(π/8) - cos(3π/8)) / (cos(π/8) + cos(3π/8)) = 4(√2 - 1) < 2`.
-/
import Mathlib

namespace CorrelationBudget

open scoped BigOperators
open Matrix Filter Topology

-- ============================================================================
-- Part 1: Path transfer matrix, sine modes, and eigenvalues
-- ============================================================================

section PathSpectrum

/-- Transfer matrix of the lazy `0, ±1` walk on the `(N - 1)`-vertex path obtained by
deleting the antipode from the `N`-cycle. -/
def pathTransfer (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  fun i k => if i.val = k.val ∨ i.val + 1 = k.val ∨ k.val + 1 = i.val then 1 else 0

/-- `m`-th normalised sine mode (`m : Fin (N - 1)` represents frequency `m.val + 1`)
evaluated at vertex `j : Fin (N - 1)` (representing offset `j.val + 1` from the antipode). -/
noncomputable def pathMode (N : ℕ) (m j : Fin (N - 1)) : ℝ :=
  Real.sqrt (2 / (N : ℝ)) *
    Real.sin (Real.pi * ((m.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / (N : ℝ))

/-- `m`-th eigenvalue `1 + 2 cos(π (m + 1) / N)` of `pathTransfer N`. -/
noncomputable def pathEigval (N : ℕ) (m : Fin (N - 1)) : ℝ :=
  1 + 2 * Real.cos (Real.pi * ((m.val + 1 : ℕ) : ℝ) / (N : ℝ))

/-- Relative angle `Δ(j) = 2π(j + 1)/N - π ∈ (-π, π)` corresponding to path vertex `j`. -/
noncomputable def pathAngle (N : ℕ) (j : Fin (N - 1)) : ℝ :=
  2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / (N : ℝ) - Real.pi

/-- Mid-time history count `W_T(j) = ((A_N^T · 1)_j)^2` for `T` steps before and `T` steps
after the mid-time record (uniform sum over allowed starts and ends). -/
def tabooMidtimeCount (N T : ℕ) (j : Fin (N - 1)) : ℝ :=
  (((pathTransfer N) ^ T).mulVec (fun _ => (1 : ℝ)) j) ^ 2

/-- Subleading spectral contraction rate `r_3(N) = |1 + 2 cos(3π/N)| / (1 + 2 cos(π/N))`
governing convergence of symmetric taboo starts to `1 + cos Δ`. -/
noncomputable def tabooSpectralRate (N : ℕ) : ℝ :=
  |1 + 2 * Real.cos (3 * Real.pi / (N : ℝ))| / (1 + 2 * Real.cos (Real.pi / (N : ℝ)))

lemma pathTransfer_symm (N : ℕ) : (pathTransfer N)ᵀ = pathTransfer N := by
  ext i k
  simp only [transpose_apply, pathTransfer]
  by_cases h1 : k.val = i.val ∨ k.val + 1 = i.val ∨ i.val + 1 = k.val
  · have h2 : i.val = k.val ∨ i.val + 1 = k.val ∨ k.val + 1 = i.val := by omega
    simp [h1, h2]
  · have h2 : ¬ (i.val = k.val ∨ i.val + 1 = k.val ∨ k.val + 1 = i.val) := by omega
    simp [h1, h2]

/-- Helper: splitting `pathTransfer N i k` into three disjoint indicator functions. -/
lemma pathTransfer_split (N : ℕ) (i k : Fin (N - 1)) :
    pathTransfer N i k =
      (if k.val = i.val then (1 : ℝ) else 0) +
      (if k.val = i.val + 1 then (1 : ℝ) else 0) +
      (if k.val + 1 = i.val then (1 : ℝ) else 0) := by
  unfold pathTransfer
  split_ifs <;> first | omega | norm_num

/-- **Exact eigenpair theorem:** for every `N ≥ 2` and `m : Fin (N - 1)`,
`(pathTransfer N).mulVec (pathMode N m) = pathEigval N m • pathMode N m`. -/
theorem pathTransfer_mulVec_pathMode (N : ℕ) (hN : 2 ≤ N) (m : Fin (N - 1)) :
    (pathTransfer N).mulVec (pathMode N m) = pathEigval N m • pathMode N m := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let c : ℝ := Real.sqrt (2 / (N : ℝ))
  let ω : ℝ := Real.pi * ((m.val + 1 : ℕ) : ℝ) / (N : ℝ)
  let g : ℕ → ℝ := fun n => Real.sin (ω * (n : ℝ))
  have hg0 : g 0 = 0 := by simp [g]
  have hgN : g N = 0 := by
    simp only [g, ω]
    have harg : Real.pi * ((m.val + 1 : ℕ) : ℝ) / (N : ℝ) * (N : ℝ) =
        ((m.val + 1 : ℕ) : ℝ) * Real.pi := by
      field_simp [hNpos.ne']
    rw [harg, Real.sin_nat_mul_pi]
  have hmode : ∀ k : Fin (N - 1), pathMode N m k = c * g (k.val + 1) := by
    intro k
    simp only [pathMode, c, g, ω]
    congr 2; ring
  ext i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hmode]
  have hsum : ∑ k : Fin (N - 1), pathTransfer N i k * (c * g (k.val + 1)) =
      c * (g (i.val + 1) + g (i.val + 2) + g i.val) := by
    have hrew : ∀ k : Fin (N - 1), pathTransfer N i k * (c * g (k.val + 1)) =
        c * ((if k.val = i.val then g (k.val + 1) else 0) +
             (if k.val = i.val + 1 then g (k.val + 1) else 0) +
             (if k.val + 1 = i.val then g (k.val + 1) else 0)) := by
      intro k
      rw [pathTransfer_split]
      split_ifs <;> ring
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    have s1 : ∑ k : Fin (N - 1), (if k.val = i.val then g (k.val + 1) else 0) = g (i.val + 1) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have : k.val ≠ i.val := fun h => hki (Fin.ext h)
        simp [this]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have s2 : ∑ k : Fin (N - 1), (if k.val = i.val + 1 then g (k.val + 1) else 0) = g (i.val + 2) := by
      by_cases hlt : i.val + 1 < N - 1
      · let i' : Fin (N - 1) := ⟨i.val + 1, hlt⟩
        rw [Finset.sum_eq_single i']
        · simp [i']
        · intro k _ hki
          have : k.val ≠ i.val + 1 := fun h => hki (Fin.ext h)
          simp [this]
        · intro hi; exact absurd (Finset.mem_univ i') hi
      · have heq : i.val + 2 = N := by omega
        rw [heq, hgN]
        apply Finset.sum_eq_zero; intro k _
        have : k.val ≠ i.val + 1 := by omega
        simp [this]
    have s3 : ∑ k : Fin (N - 1), (if k.val + 1 = i.val then g (k.val + 1) else 0) = g i.val := by
      by_cases hpos : 0 < i.val
      · let i' : Fin (N - 1) := ⟨i.val - 1, by omega⟩
        rw [Finset.sum_eq_single i']
        · have hsub : i'.val + 1 = i.val := by simp [i']; omega
          simp [hsub]
        · intro k _ hki
          have : k.val + 1 ≠ i.val := by
            intro h; apply hki; apply Fin.ext; simp [i']; omega
          simp [this]
        · intro hi; exact absurd (Finset.mem_univ i') hi
      · have heq : i.val = 0 := by omega
        rw [heq, hg0]
        apply Finset.sum_eq_zero; intro k _
        simp
    rw [s1, s2, s3]
  rw [hsum]
  have htrig : g i.val + g (i.val + 2) = 2 * Real.cos ω * g (i.val + 1) := by
    simp only [g]
    have h1 : ω * ((i.val : ℕ) : ℝ) = ω * ((i.val + 1 : ℕ) : ℝ) - ω := by push_cast; ring
    have h2 : ω * ((i.val + 2 : ℕ) : ℝ) = ω * ((i.val + 1 : ℕ) : ℝ) + ω := by push_cast; ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]
    ring
  simp only [pathEigval, ω] at htrig ⊢
  calc c * (g (i.val + 1) + g (i.val + 2) + g i.val)
      = c * (g (i.val + 1) + (g i.val + g (i.val + 2))) := by ring
    _ = c * (g (i.val + 1) + 2 * Real.cos (Real.pi * ((m.val + 1 : ℕ) : ℝ) / (N : ℝ)) * g (i.val + 1)) := by
        rw [htrig]
    _ = (1 + 2 * Real.cos (Real.pi * ((m.val + 1 : ℕ) : ℝ) / (N : ℝ))) * (c * g (i.val + 1)) := by ring

/-- Eigenvalues `pathEigval N` are strictly decreasing on `Fin (N - 1)`. -/
lemma pathEigval_strictAnti (N : ℕ) (hN : 2 ≤ N) : StrictAnti (pathEigval N) := by
  intro m₁ m₂ hlt
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold pathEigval
  have ha1 : 0 ≤ Real.pi * ((m₁.val + 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
  have ha2 : Real.pi * ((m₂.val + 1 : ℕ) : ℝ) / (N : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hNpos]
    have hle : ((m₂.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show m₂.val + 1 ≤ N by omega)
    nlinarith [Real.pi_pos]
  have halt : Real.pi * ((m₁.val + 1 : ℕ) : ℝ) / (N : ℝ) <
      Real.pi * ((m₂.val + 1 : ℕ) : ℝ) / (N : ℝ) := by
    apply div_lt_div_of_pos_right _ hNpos
    have hm : ((m₁.val + 1 : ℕ) : ℝ) < ((m₂.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show m₁.val + 1 < m₂.val + 1 by omega)
    exact mul_lt_mul_of_pos_left hm Real.pi_pos
  have hcos := Real.strictAntiOn_cos ⟨ha1, halt.le.trans ha2⟩ ⟨ha1.trans halt.le, ha2⟩ halt
  linarith

/-- Telescoping cosine sum: `∑_{j=0}^{N-1} cos(2π k j / N) = 0` for `1 ≤ k < N`. -/
lemma sum_cos_two_pi_mul_div_eq_zero (N k : ℕ) (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hk2 : k < N) :
    ∑ j ∈ Finset.range N, Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let θ : ℝ := Real.pi * (k : ℝ) / (N : ℝ)
  have hθ0 : 0 < θ := by
    apply div_pos (mul_pos Real.pi_pos (by exact_mod_cast (show 0 < k by omega))) hNpos
  have hθpi : θ < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    have hlt : (k : ℝ) < (N : ℝ) := by exact_mod_cast hk2
    nlinarith [Real.pi_pos]
  have hsin_ne : 2 * Real.sin θ ≠ 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
    linarith
  have hterm : ∀ j : ℕ, 2 * Real.sin θ * Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) =
      Real.sin ((2 * (j : ℝ) + 1) * θ) - Real.sin ((2 * (j : ℝ) - 1) * θ) := by
    intro j
    have harg : 2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ) = 2 * (j : ℝ) * θ := by
      simp only [θ]; ring
    rw [harg]
    have h1 := Real.sin_add (2 * (j : ℝ) * θ) θ
    have h2 := Real.sin_sub (2 * (j : ℝ) * θ) θ
    have e1 : (2 * (j : ℝ) + 1) * θ = 2 * (j : ℝ) * θ + θ := by ring
    have e2 : (2 * (j : ℝ) - 1) * θ = 2 * (j : ℝ) * θ - θ := by ring
    rw [e1, e2, h1, h2]
    ring
  have htele : ∀ M : ℕ,
      ∑ j ∈ Finset.range M,
        (Real.sin ((2 * (j : ℝ) + 1) * θ) - Real.sin ((2 * (j : ℝ) - 1) * θ)) =
      Real.sin ((2 * (M : ℝ) - 1) * θ) - Real.sin (-θ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : (2 * ((M + 1 : ℕ) : ℝ) - 1) * θ = (2 * (M : ℝ) + 1) * θ := by push_cast; ring
      rw [hcast]; ring
  have hprod : 2 * Real.sin θ *
      ∑ j ∈ Finset.range N, Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) = 0 := by
    rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [htele N]
    have hNarg : (2 * (N : ℝ) - 1) * θ = -θ + ((k : ℕ) : ℝ) * (2 * Real.pi) := by
      simp only [θ]; field_simp [hNpos.ne']; ring
    rw [hNarg, Real.sin_add_nat_mul_two_pi, sub_self]
  exact (mul_eq_zero.mp hprod).resolve_left hsin_ne

/-- **Orthonormality of the path sine modes:** `⟨v_{m₁}, v_{m₂}⟩ = δ_{m₁, m₂}`. -/
theorem pathMode_orthonormal (N : ℕ) (hN : 2 ≤ N) (m₁ m₂ : Fin (N - 1)) :
    dotProduct (pathMode N m₁) (pathMode N m₂) = if m₁ = m₂ then 1 else 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases h : m₁ = m₂
  · subst h
    simp only [↓reduceIte, dotProduct, pathMode]
    have hsq : ∀ j : Fin (N - 1),
        (Real.sqrt (2 / (N : ℝ)) *
          Real.sin (Real.pi * ((m₁.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / (N : ℝ))) *
        (Real.sqrt (2 / (N : ℝ)) *
          Real.sin (Real.pi * ((m₁.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / (N : ℝ))) =
        (1 / (N : ℝ)) * (1 - Real.cos (2 * Real.pi * ((m₁.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / (N : ℝ))) := by
      intro j
      set a := Real.pi * ((m₁.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / (N : ℝ)
      have hr : Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / (N : ℝ)) = 2 / (N : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have hcos2 : Real.cos (2 * a) = 1 - 2 * Real.sin a ^ 2 := by
        rw [Real.cos_two_mul, Real.cos_sq']; ring
      have h2a : 2 * Real.pi * ((m₁.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / (N : ℝ) = 2 * a := by
        simp only [a]; ring
      rw [h2a, hcos2]
      calc (Real.sqrt (2 / (N : ℝ)) * Real.sin a) * (Real.sqrt (2 / (N : ℝ)) * Real.sin a)
          = (Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / (N : ℝ))) * Real.sin a ^ 2 := by ring
        _ = (2 / (N : ℝ)) * Real.sin a ^ 2 := by rw [hr]
        _ = (1 / (N : ℝ)) * (1 - (1 - 2 * Real.sin a ^ 2)) := by ring
    simp_rw [hsq, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hcard : ∑ _j : Fin (N - 1), (1 : ℝ) = (N : ℝ) - 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
    have hcos_sum :
        ∑ j : Fin (N - 1), Real.cos (2 * Real.pi * ((m₁.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / (N : ℝ)) = -1 := by
      have hfull := sum_cos_two_pi_mul_div_eq_zero N (m₁.val + 1) hN (by omega) (by omega)
      let f : ℕ → ℝ := fun j => Real.cos (2 * Real.pi * ((m₁.val + 1 : ℕ) : ℝ) * (j : ℝ) / (N : ℝ))
      have hsplit : ∑ j ∈ Finset.range N, f j =
          1 + ∑ j : Fin (N - 1), f (j.val + 1) := by
        rw [show Finset.range N = Finset.range ((N - 1) + 1) by congr 1; omega,
          Finset.sum_range_succ']
        have hf0 : f 0 = 1 := by simp [f]
        rw [hf0, add_comm, Fin.sum_univ_eq_sum_range (fun j => f (j + 1)) (N - 1)]
      dsimp only [f] at hsplit
      linarith
    rw [hcard, hcos_sum]
    field_simp [hNpos.ne']
    ring
  · simp only [h, ↓reduceIte]
    have heig_ne : pathEigval N m₁ ≠ pathEigval N m₂ :=
      (pathEigval_strictAnti N hN).injective.ne h
    have h1 := pathTransfer_mulVec_pathMode N hN m₁
    have h2 := pathTransfer_mulVec_pathMode N hN m₂
    have hsymm : dotProduct ((pathTransfer N).mulVec (pathMode N m₁)) (pathMode N m₂) =
        dotProduct (pathMode N m₁) ((pathTransfer N).mulVec (pathMode N m₂)) := by
      simp only [dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro k _
      have ht := congrFun (congrFun (pathTransfer_symm N) k) i
      simp only [Matrix.transpose_apply] at ht
      rw [ht]; ring
    rw [h1, h2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hsymm
    have hzero : (pathEigval N m₁ - pathEigval N m₂) * dotProduct (pathMode N m₁) (pathMode N m₂) = 0 := by
      linarith
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr heig_ne)

/-- **Even-mode cancellation:** for every even frequency `m + 1` (`Even (m.val + 1)`),
the mode `pathMode N m` is orthogonal to the uniform vector `1`. -/
theorem pathMode_sum_even_eq_zero (N : ℕ) (hN : 2 ≤ N) (m : Fin (N - 1))
    (heven : Even (m.val + 1)) :
    ∑ j : Fin (N - 1), pathMode N m j = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rcases heven with ⟨q, hq⟩
  have hrev : ∀ j : Fin (N - 1), pathMode N m (Fin.rev j) = -pathMode N m j := by
    intro j
    simp only [pathMode, Fin.val_rev]
    have hsum_idx : ((N - 1 - (j.val + 1) + 1 : ℕ) : ℝ) = (N : ℝ) - ((j.val + 1 : ℕ) : ℝ) := by
      have h2 : N - 1 - (j.val + 1) + 1 = N - (j.val + 1) := by omega
      rw [h2, Nat.cast_sub (by omega)]
    rw [hsum_idx]
    have harg : Real.pi * ((m.val + 1 : ℕ) : ℝ) * ((N : ℝ) - ((j.val + 1 : ℕ) : ℝ)) / (N : ℝ) =
        -(Real.pi * ((m.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / (N : ℝ)) +
        (q : ℝ) * (2 * Real.pi) := by
      have hmq : ((m.val + 1 : ℕ) : ℝ) = 2 * (q : ℝ) := by exact_mod_cast (show m.val + 1 = 2 * q by omega)
      field_simp [hNpos.ne']
      rw [hmq]; ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
    ring
  have hS : ∑ j : Fin (N - 1), pathMode N m j = ∑ j : Fin (N - 1), pathMode N m (Fin.rev j) := by
    exact (Equiv.sum_comp Fin.revPerm (fun j => pathMode N m j)).symm
  simp_rw [hrev, Finset.sum_neg_distrib] at hS
  linarith

/-- **Top eigenvector squared equals `1 + cos Δ`:**
`N * (pathMode N 0 j)^2 = 1 + cos(2π(j+1)/N - π)` identically for all `N ≥ 2` and `j`. -/
theorem top_mode_sq_eq_one_add_cos (N : ℕ) (hN : 2 ≤ N) (j : Fin (N - 1)) :
    (N : ℝ) * (pathMode N ⟨0, by omega⟩ j) ^ 2 = 1 + Real.cos (pathAngle N j) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  simp only [pathMode, pathAngle]
  set φ : ℝ := Real.pi * ((0 + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / (N : ℝ)
  have hr : (Real.sqrt (2 / (N : ℝ))) ^ 2 = 2 / (N : ℝ) := Real.sq_sqrt (by positivity)
  have h2φ : 2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / (N : ℝ) = 2 * φ := by
    simp only [φ]; norm_num; ring
  rw [h2φ, Real.cos_sub_pi, Real.cos_two_mul, Real.cos_sq']
  calc (N : ℝ) * (Real.sqrt (2 / (N : ℝ)) * Real.sin φ) ^ 2
      = (N : ℝ) * ((Real.sqrt (2 / (N : ℝ))) ^ 2 * Real.sin φ ^ 2) := by ring
    _ = (N : ℝ) * ((2 / (N : ℝ)) * Real.sin φ ^ 2) := by rw [hr]
    _ = 2 * Real.sin φ ^ 2 := by field_simp [hNpos.ne']
    _ = 1 + -(2 * (1 - Real.sin φ ^ 2) - 1) := by ring

/-- The top sine mode `v_0` is strictly positive at every path vertex. -/
lemma pathMode_zero_pos (N : ℕ) (hN : 2 ≤ N) (j : Fin (N - 1)) :
    0 < pathMode N ⟨0, by omega⟩ j := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold pathMode
  apply mul_pos (Real.sqrt_pos.mpr (by positivity))
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ hNpos]
    have hlt : ((j.val : ℝ) + 1) < (N : ℝ) := by
      have : ((j.val + 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast (show j.val + 1 < N by omega)
      push_cast at this; exact this
    norm_num
    nlinarith [Real.pi_pos]

/-- Strict positivity of the top-mode overlap `c_0 = ∑_j v_0(j)`. -/
lemma pathMode_zero_sum_pos (N : ℕ) (hN : 2 ≤ N) :
    0 < ∑ j : Fin (N - 1), pathMode N ⟨0, by omega⟩ j := by
  have : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
  exact Finset.sum_pos (fun j _ => pathMode_zero_pos N hN j) Finset.univ_nonempty

/-- **Strict spectral gap for all modes `m ≥ 2` (every even `N ≥ 4`):**
`λ_0 = 1 + 2 cos(π/N) > 0`, and every mode `m : Fin (N - 1)` with `2 ≤ m.val`
satisfies `|λ_m| ≤ |λ_2| < λ_0` (so `tabooSpectralRate N = |λ_2| / λ_0 < 1`). -/
theorem pathEigval_strict_gap_three (N : ℕ) (hN : 4 ≤ N) (heven : Even N) :
    0 < pathEigval N ⟨0, by omega⟩ ∧
    |pathEigval N ⟨2, by omega⟩| < pathEigval N ⟨0, by omega⟩ ∧
    ∀ m : Fin (N - 1), 2 ≤ m.val → |pathEigval N m| ≤ |pathEigval N ⟨2, by omega⟩| := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hcos_pi_N_pos : 0 < Real.cos (Real.pi / (N : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos, div_pos Real.pi_pos hNpos]
    · exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (show 2 < N by omega))
  have hcos_pi_N_lt_one : Real.cos (Real.pi / (N : ℝ)) < 1 := by
    have h1 := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
      ⟨(div_pos Real.pi_pos hNpos).le, by
        rw [div_le_iff₀ hNpos]; nlinarith [Real.pi_pos, show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (show 1 ≤ N by omega)]⟩
      (div_pos Real.pi_pos hNpos)
    simpa [Real.cos_zero] using h1
  have hlam0_eq : pathEigval N ⟨0, by omega⟩ = 1 + 2 * Real.cos (Real.pi / (N : ℝ)) := by
    simp [pathEigval]
  have hlam0_pos : 0 < pathEigval N ⟨0, by omega⟩ := by linarith
  have hlam_ge : ∀ m : Fin (N - 1), 1 - 2 * Real.cos (Real.pi / (N : ℝ)) ≤ pathEigval N m := by
    intro m
    have hle : m ≤ ⟨N - 2, by omega⟩ := by show m.val ≤ N - 2; omega
    have hmono : pathEigval N ⟨N - 2, by omega⟩ ≤ pathEigval N m :=
      (pathEigval_strictAnti N (by omega)).antitone hle
    have hlast : pathEigval N ⟨N - 2, by omega⟩ = 1 - 2 * Real.cos (Real.pi / (N : ℝ)) := by
      unfold pathEigval
      have harg : Real.pi * ((N - 2 + 1 : ℕ) : ℝ) / (N : ℝ) = Real.pi - Real.pi / (N : ℝ) := by
        have hsub : ((N - 2 + 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          have : N - 2 + 1 = N - 1 := by omega
          rw [this, Nat.cast_sub (by omega), Nat.cast_one]
        rw [hsub]; field_simp [hNpos.ne']
      rw [harg, Real.cos_pi_sub]; ring
    linarith
  have hlam2_lt : pathEigval N ⟨2, by omega⟩ < pathEigval N ⟨0, by omega⟩ :=
    pathEigval_strictAnti N (by omega) (by simp [Fin.lt_def])
  have hlam2_neg_lt : -pathEigval N ⟨2, by omega⟩ < pathEigval N ⟨0, by omega⟩ := by
    have hlo := hlam_ge ⟨2, by omega⟩
    linarith
  have hgap : |pathEigval N ⟨2, by omega⟩| < pathEigval N ⟨0, by omega⟩ :=
    abs_lt.mpr ⟨by linarith, hlam2_lt⟩
  refine ⟨hlam0_pos, hgap, ?_⟩
  intro m hm
  have hcases : N = 4 ∨ 6 ≤ N := by
    rcases heven with ⟨k, hk⟩; omega
  rcases hcases with rfl | hN6
  · have hm2 : m = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hm2]
  · have hupper : pathEigval N m ≤ pathEigval N ⟨2, by omega⟩ :=
      (pathEigval_strictAnti N (by omega)).antitone (show (⟨2, by omega⟩ : Fin (N - 1)) ≤ m from hm)
    have hcos3 : 0 ≤ Real.cos (Real.pi * ((2 + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · linarith [Real.pi_pos, div_pos (mul_pos Real.pi_pos (by norm_num : (0 : ℝ) < 3)) hNpos]
      · rw [div_le_div_iff₀ hNpos (by norm_num)]
        have h6 : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN6
        norm_num; nlinarith [Real.pi_pos]
    have hlam2_ge_one : 1 ≤ pathEigval N ⟨2, by omega⟩ := by
      unfold pathEigval; linarith
    have hlo := hlam_ge m
    rw [abs_le, abs_of_nonneg (by linarith)]
    constructor <;> linarith

end PathSpectrum

-- ============================================================================
-- Part 2: Spectral expansion, Parseval, and T → ∞ convergence to 1 + cos Δ
-- ============================================================================

section Convergence

/-- Orthogonal eigenvector matrix `V` with columns `pathMode N m`. -/
noncomputable def pathModeMatrix (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  fun j m => pathMode N m j

lemma pathModeMatrix_transpose_mul_self (N : ℕ) (hN : 2 ≤ N) :
    (pathModeMatrix N)ᵀ * pathModeMatrix N = 1 := by
  ext m₁ m₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa [Matrix.transpose_apply, pathModeMatrix, dotProduct] using pathMode_orthonormal N hN m₁ m₂

lemma pathModeMatrix_mul_transpose_self (N : ℕ) (hN : 2 ≤ N) :
    pathModeMatrix N * (pathModeMatrix N)ᵀ = 1 :=
  mul_eq_one_comm.mp (pathModeMatrix_transpose_mul_self N hN)

lemma pathTransfer_mul_pathModeMatrix (N : ℕ) (hN : 2 ≤ N) :
    pathTransfer N * pathModeMatrix N = pathModeMatrix N * Matrix.diagonal (pathEigval N) := by
  ext j m
  have heig := congrFun (pathTransfer_mulVec_pathMode N hN m) j
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
  simpa [pathModeMatrix, mul_comm] using heig

lemma pathTransfer_pow_mul_pathModeMatrix (N : ℕ) (hN : 2 ≤ N) (T : ℕ) :
    (pathTransfer N) ^ T * pathModeMatrix N =
      pathModeMatrix N * Matrix.diagonal (fun m => (pathEigval N m) ^ T) := by
  induction T with
  | zero =>
    ext j m
    simp
  | succ T ih =>
    calc (pathTransfer N) ^ (T + 1) * pathModeMatrix N
        = pathTransfer N * ((pathTransfer N) ^ T * pathModeMatrix N) := by
          rw [pow_succ', Matrix.mul_assoc]
      _ = pathTransfer N * (pathModeMatrix N * Matrix.diagonal (fun m => (pathEigval N m) ^ T)) := by
          rw [ih]
      _ = (pathTransfer N * pathModeMatrix N) * Matrix.diagonal (fun m => (pathEigval N m) ^ T) := by
          rw [Matrix.mul_assoc]
      _ = pathModeMatrix N * (Matrix.diagonal (pathEigval N) *
            Matrix.diagonal (fun m => (pathEigval N m) ^ T)) := by
          rw [pathTransfer_mul_pathModeMatrix N hN, Matrix.mul_assoc]
      _ = pathModeMatrix N * Matrix.diagonal (fun m => (pathEigval N m) ^ (T + 1)) := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext m; rw [pow_succ']

/-- **Exact spectral expansion** of `((pathTransfer N)^T · x)_j` in the sine eigenbasis. -/
theorem pathTransfer_pow_mulVec_eq (N : ℕ) (hN : 2 ≤ N) (T : ℕ) (x : Fin (N - 1) → ℝ) :
    ((pathTransfer N) ^ T).mulVec x =
      (pathModeMatrix N).mulVec (fun m => (pathEigval N m) ^ T * dotProduct (pathMode N m) x) := by
  have hspec : (pathTransfer N) ^ T =
      pathModeMatrix N * Matrix.diagonal (fun m => (pathEigval N m) ^ T) * (pathModeMatrix N)ᵀ := by
    calc (pathTransfer N) ^ T
        = (pathTransfer N) ^ T * (pathModeMatrix N * (pathModeMatrix N)ᵀ) := by
          rw [pathModeMatrix_mul_transpose_self N hN, Matrix.mul_one]
      _ = ((pathTransfer N) ^ T * pathModeMatrix N) * (pathModeMatrix N)ᵀ := by
          rw [Matrix.mul_assoc]
      _ = pathModeMatrix N * Matrix.diagonal (fun m => (pathEigval N m) ^ T) * (pathModeMatrix N)ᵀ := by
          rw [pathTransfer_pow_mul_pathModeMatrix N hN T]
  rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  ext m
  rw [Matrix.mulVec_diagonal]
  simp only [mulVec, dotProduct, Matrix.transpose_apply, pathModeMatrix]

/-- Parseval identity for `pathModeMatrix N`: `‖V y‖₂² = ‖y‖₂²`. -/
lemma pathModeMatrix_mulVec_sq_sum (N : ℕ) (hN : 2 ≤ N) (y : Fin (N - 1) → ℝ) :
    ∑ j : Fin (N - 1), ((pathModeMatrix N).mulVec y j) ^ 2 = ∑ m : Fin (N - 1), (y m) ^ 2 := by
  have hdot : dotProduct ((pathModeMatrix N).mulVec y) ((pathModeMatrix N).mulVec y) =
      dotProduct y y := by
    calc dotProduct ((pathModeMatrix N).mulVec y) ((pathModeMatrix N).mulVec y)
        = dotProduct (vecMul ((pathModeMatrix N).mulVec y) (pathModeMatrix N)) y := by
          rw [dotProduct_mulVec]
      _ = dotProduct ((pathModeMatrix N)ᵀ.mulVec ((pathModeMatrix N).mulVec y)) y := by
          rw [mulVec_transpose]
      _ = dotProduct (((pathModeMatrix N)ᵀ * pathModeMatrix N).mulVec y) y := by
          rw [Matrix.mulVec_mulVec]
      _ = dotProduct y y := by
          rw [pathModeMatrix_transpose_mul_self N hN, one_mulVec]
  simpa [dotProduct, sq] using hdot

lemma tabooSpectralRate_eq (N : ℕ) (hN : 4 ≤ N) :
    tabooSpectralRate N = |pathEigval N ⟨2, by omega⟩| / pathEigval N ⟨0, by omega⟩ := by
  unfold tabooSpectralRate pathEigval
  have h3 : Real.pi * ((2 + 1 : ℕ) : ℝ) / (N : ℝ) = 3 * Real.pi / (N : ℝ) := by norm_num; ring
  have h1 : Real.pi * ((0 + 1 : ℕ) : ℝ) / (N : ℝ) = Real.pi / (N : ℝ) := by norm_num
  rw [h3, h1]

/-- **Explicit exponential convergence bound for every even `N ≥ 4` and all `T : ℕ`:**
With `r_3(N) = |1 + 2 cos(3π/N)| / (1 + 2 cos(π/N)) < 1`, there exists `C > 0` (depending
only on `N`) such that for every `T : ℕ` and every path vertex `j : Fin (N - 1)`,
`|N · W_T(j) / ∑_k W_T(k) - (1 + cos Δ(j))| ≤ C · r_3(N)^T`. -/
theorem taboo_normalized_coupling_rate (N : ℕ) (hN : 4 ≤ N) (heven : Even N) :
    0 ≤ tabooSpectralRate N ∧ tabooSpectralRate N < 1 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℕ) (j : Fin (N - 1)),
      |(N : ℝ) * tabooMidtimeCount N T j / (∑ k : Fin (N - 1), tabooMidtimeCount N T k)
        - (1 + Real.cos (pathAngle N j))| ≤ C * (tabooSpectralRate N) ^ T := by
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hlam0_pos, hlam2_lt, hlam_le⟩ := pathEigval_strict_gap_three N hN heven
  set m0 : Fin (N - 1) := ⟨0, by omega⟩
  set m2 : Fin (N - 1) := ⟨2, by omega⟩
  set r : ℝ := tabooSpectralRate N
  have hr_eq : r = |pathEigval N m2| / pathEigval N m0 := tabooSpectralRate_eq N hN
  have hr_nn : 0 ≤ r := by rw [hr_eq]; positivity
  have hr_lt : r < 1 := by rw [hr_eq, div_lt_one hlam0_pos]; exact hlam2_lt
  refine ⟨hr_nn, hr_lt, ?_⟩
  let ones : Fin (N - 1) → ℝ := fun _ => (1 : ℝ)
  let c : Fin (N - 1) → ℝ := fun m => dotProduct (pathMode N m) ones
  have hc0_pos : 0 < c m0 := by
    have : c m0 = ∑ j : Fin (N - 1), pathMode N m0 j := by simp [c, ones, dotProduct]
    rw [this]; exact pathMode_zero_sum_pos N hN2
  have hc1_zero : c ⟨1, by omega⟩ = 0 := by
    have : c ⟨1, by omega⟩ = ∑ j : Fin (N - 1), pathMode N ⟨1, by omega⟩ j := by
      simp [c, ones, dotProduct]
    rw [this]; exact pathMode_sum_even_eq_zero N hN2 ⟨1, by omega⟩ ⟨1, by dsimp⟩
  let Bsq : ℝ := ∑ m ∈ Finset.univ.erase m0, (c m / c m0) ^ 2
  have hBsq_nn : 0 ≤ Bsq := Finset.sum_nonneg fun m _ => sq_nonneg _
  let B : ℝ := Real.sqrt Bsq
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hB_sq : B ^ 2 = Bsq := Real.sq_sqrt hBsq_nn
  refine ⟨(N : ℝ) * (2 * B + 2 * B ^ 2), by positivity, ?_⟩
  intro T j
  -- Rescaled amplitude vector u_T = (A^T · 1) / (λ_0^T · c_0)
  let scale : ℝ := (pathEigval N m0) ^ T * c m0
  have hscale_pos : 0 < scale := mul_pos (pow_pos hlam0_pos T) hc0_pos
  let y : Fin (N - 1) → ℝ := fun m => ((pathEigval N m) ^ T * c m) / scale
  let u : Fin (N - 1) → ℝ := (pathModeMatrix N).mulVec y
  have hu_eq : ∀ k : Fin (N - 1),
      ((pathTransfer N) ^ T).mulVec ones k = scale * u k := by
    intro k
    have hspec := congrFun (pathTransfer_pow_mulVec_eq N hN2 T ones) k
    rw [hspec]
    simp only [u, y, mulVec]
    rw [dotProduct, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _
    change pathModeMatrix N k m * ((pathEigval N m) ^ T * c m) =
      scale * (pathModeMatrix N k m * ((pathEigval N m) ^ T * c m / scale))
    field_simp [hscale_pos.ne']
  have hy0 : y m0 = 1 := by
    simp only [y, scale]; field_simp [hscale_pos.ne']
  -- Split y = e_{m0} + y_rem, so u = v_0 + δ
  let y_rem : Fin (N - 1) → ℝ := fun m => if m = m0 then 0 else y m
  let δ : Fin (N - 1) → ℝ := (pathModeMatrix N).mulVec y_rem
  have hu_split : ∀ k : Fin (N - 1), u k = pathMode N m0 k + δ k := by
    intro k
    have h1 : u k = pathMode N m0 k * y m0 + ∑ m ∈ Finset.univ.erase m0, pathMode N m k * y m := by
      simp only [u, mulVec, dotProduct, pathModeMatrix]
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ m0)).symm
    have h2 : δ k = ∑ m ∈ Finset.univ.erase m0, pathMode N m k * y m := by
      simp only [δ, mulVec, dotProduct, pathModeMatrix]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m0)]
      simp only [y_rem, ↓reduceIte, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun m hm => by simp [Finset.ne_of_mem_erase hm]
    rw [h1, hy0, mul_one, h2]
  -- Bound ‖δ‖₂² = ‖y_rem‖₂² ≤ B² · r^(2T)
  have hδ_norm_sq : ∑ k : Fin (N - 1), (δ k) ^ 2 = ∑ m ∈ Finset.univ.erase m0, (y m) ^ 2 := by
    rw [pathModeMatrix_mulVec_sq_sum N hN2 y_rem]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m0)]
    simp only [y_rem, ↓reduceIte, sq, mul_zero, zero_add]
    apply Finset.sum_congr rfl; intro m hm
    simp [Finset.ne_of_mem_erase hm]
  have hy_bound : ∀ m ∈ Finset.univ.erase m0, (y m) ^ 2 ≤ (c m / c m0) ^ 2 * r ^ (2 * T) := by
    intro m hm
    have hne0 : m ≠ m0 := Finset.ne_of_mem_erase hm
    by_cases hm1 : m.val = 1
    · have hm1_eq : m = ⟨1, by omega⟩ := Fin.ext hm1
      have hcm0 : c m = 0 := by rw [hm1_eq]; exact hc1_zero
      simp only [y, hcm0, mul_zero, zero_div, zero_pow (by norm_num : 2 ≠ 0), zero_mul, le_refl]
    · have hm2 : 2 ≤ m.val := by
        have hne0_val : m.val ≠ 0 := fun h => hne0 (Fin.ext h)
        omega
      have hratio : |pathEigval N m| / pathEigval N m0 ≤ r := by
        rw [hr_eq]
        exact div_le_div_of_nonneg_right (hlam_le m hm2) hlam0_pos.le
      have hy_eq : (y m) ^ 2 = (c m / c m0) ^ 2 * ((|pathEigval N m| / pathEigval N m0) ^ 2) ^ T := by
        simp only [y, scale]
        have hnum : ((pathEigval N m) ^ T) ^ 2 = ((|pathEigval N m|) ^ 2) ^ T := by
          rw [← pow_mul, mul_comm T 2, pow_mul, sq_abs]
        have hden : ((pathEigval N m0) ^ T) ^ 2 = ((pathEigval N m0) ^ 2) ^ T := by
          rw [← pow_mul, mul_comm T 2, pow_mul]
        rw [div_pow, mul_pow, mul_pow, hnum, hden, div_pow, div_pow, div_pow]
        have hlam0T : ((pathEigval N m0) ^ 2) ^ T ≠ 0 := by positivity
        have hc0sq : (c m0) ^ 2 ≠ 0 := by positivity
        field_simp [hlam0T, hc0sq]
      rw [hy_eq, pow_mul]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) hratio 2) T
  have hδ_le_B : ∑ k : Fin (N - 1), (δ k) ^ 2 ≤ B ^ 2 * r ^ (2 * T) := by
    rw [hδ_norm_sq, hB_sq]
    calc ∑ m ∈ Finset.univ.erase m0, (y m) ^ 2
        ≤ ∑ m ∈ Finset.univ.erase m0, (c m / c m0) ^ 2 * r ^ (2 * T) :=
          Finset.sum_le_sum hy_bound
      _ = Bsq * r ^ (2 * T) := by rw [← Finset.sum_mul]
  -- Pointwise bound |δ j| ≤ B · r^T and |v_0 j| ≤ 1
  have hδj_le : |δ j| ≤ B * r ^ T := by
    have hsq_le : (δ j) ^ 2 ≤ (B * r ^ T) ^ 2 := by
      calc (δ j) ^ 2 ≤ ∑ k : Fin (N - 1), (δ k) ^ 2 :=
            Finset.single_le_sum (fun k _ => sq_nonneg (δ k)) (Finset.mem_univ j)
        _ ≤ B ^ 2 * r ^ (2 * T) := hδ_le_B
        _ = (B * r ^ T) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm T 2]
    rw [← abs_of_nonneg (mul_nonneg hB_nn (pow_nonneg hr_nn T))]
    exact sq_le_sq.mp hsq_le
  have hv0_le : |pathMode N m0 j| ≤ 1 := by
    have hsq_le : (pathMode N m0 j) ^ 2 ≤ 1 ^ 2 := by
      have hunit : ∑ k : Fin (N - 1), (pathMode N m0 k) ^ 2 = 1 := by
        simpa [dotProduct, sq] using pathMode_orthonormal N hN2 m0 m0
      calc (pathMode N m0 j) ^ 2 ≤ ∑ k : Fin (N - 1), (pathMode N m0 k) ^ 2 :=
            Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
        _ = 1 := hunit
        _ = 1 ^ 2 := by ring
    simpa using sq_le_sq.mp hsq_le
  -- Parseval on u: ∑ u_k^2 = 1 + ∑ δ_k^2 ≥ 1
  have hu_norm_sq : ∑ k : Fin (N - 1), (u k) ^ 2 = 1 + ∑ k : Fin (N - 1), (δ k) ^ 2 := by
    rw [pathModeMatrix_mulVec_sq_sum N hN2 y, hδ_norm_sq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m0), hy0, one_pow]
  set D : ℝ := ∑ k : Fin (N - 1), (δ k) ^ 2
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hdenom_pos : 0 < 1 + D := by linarith
  -- Rewrite normalized mid-time coupling in terms of u and 1 + D
  have hratio_eq :
      (N : ℝ) * tabooMidtimeCount N T j / (∑ k : Fin (N - 1), tabooMidtimeCount N T k) =
      (N : ℝ) * ((u j) ^ 2 / (1 + D)) := by
    have hW : ∀ k : Fin (N - 1), tabooMidtimeCount N T k = scale ^ 2 * (u k) ^ 2 := by
      intro k; unfold tabooMidtimeCount; rw [hu_eq k, mul_pow]
    simp_rw [hW, ← Finset.mul_sum, hu_norm_sq]
    have hs2 : scale ^ 2 ≠ 0 := pow_ne_zero 2 hscale_pos.ne'
    field_simp [hs2, hdenom_pos.ne']
  rw [hratio_eq, ← top_mode_sq_eq_one_add_cos N hN2 j]
  have hfactor :
      (N : ℝ) * ((u j) ^ 2 / (1 + D)) - (N : ℝ) * (pathMode N m0 j) ^ 2 =
      (N : ℝ) * (((u j) ^ 2 - (pathMode N m0 j) ^ 2 - (pathMode N m0 j) ^ 2 * D) / (1 + D)) := by
    field_simp [hdenom_pos.ne']; ring
  rw [hfactor, abs_mul, abs_of_pos hNpos, abs_div, abs_of_pos hdenom_pos, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hNpos.le
  have hr2T_le : r ^ (2 * T) ≤ r ^ T := by
    rw [two_mul, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hr_nn T) (pow_le_one₀ hr_nn hr_lt.le)
  have hrT_le_one : r ^ T ≤ 1 := pow_le_one₀ hr_nn hr_lt.le
  have hnum_le :
      |(u j) ^ 2 - (pathMode N m0 j) ^ 2 - (pathMode N m0 j) ^ 2 * D| ≤
      (2 * B + 2 * B ^ 2) * r ^ T := by
    have hdiff : (u j) ^ 2 - (pathMode N m0 j) ^ 2 = (2 * pathMode N m0 j + δ j) * δ j := by
      rw [hu_split j]; ring
    rw [hdiff]
    have h1 : |(2 * pathMode N m0 j + δ j) * δ j - (pathMode N m0 j) ^ 2 * D| ≤
        |(2 * pathMode N m0 j + δ j) * δ j| + |(pathMode N m0 j) ^ 2 * D| := abs_sub _ _
    have h2 : |(2 * pathMode N m0 j + δ j) * δ j| ≤ (2 + B) * (B * r ^ T) := by
      rw [abs_mul]
      have hlin : |2 * pathMode N m0 j + δ j| ≤ 2 + B := by
        calc |2 * pathMode N m0 j + δ j|
            ≤ |2 * pathMode N m0 j| + |δ j| := abs_add_le _ _
          _ = 2 * |pathMode N m0 j| + |δ j| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * 1 + B * r ^ T := by linarith
          _ ≤ 2 + B * 1 := by nlinarith
          _ = 2 + B := by ring
      exact mul_le_mul hlin hδj_le (abs_nonneg _) (by positivity)
    have h3 : |(pathMode N m0 j) ^ 2 * D| ≤ B ^ 2 * r ^ T := by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hD_nn)]
      have hvsq : (pathMode N m0 j) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (pathMode N m0 j)]
      calc (pathMode N m0 j) ^ 2 * D ≤ 1 * D := mul_le_mul_of_nonneg_right hvsq hD_nn
        _ = D := one_mul D
        _ ≤ B ^ 2 * r ^ (2 * T) := hδ_le_B
        _ ≤ B ^ 2 * r ^ T := mul_le_mul_of_nonneg_left hr2T_le (sq_nonneg B)
    linarith [show (2 + B) * (B * r ^ T) + B ^ 2 * r ^ T = (2 * B + 2 * B ^ 2) * r ^ T by ring]
  calc |(u j) ^ 2 - (pathMode N m0 j) ^ 2 - (pathMode N m0 j) ^ 2 * D| / (1 + D)
      ≤ |(u j) ^ 2 - (pathMode N m0 j) ^ 2 - (pathMode N m0 j) ^ 2 * D| :=
        div_le_self (abs_nonneg _) (by linarith)
    _ ≤ (2 * B + 2 * B ^ 2) * r ^ T := hnum_le

/-- **`T → ∞` hard-exclusion limit theorem:**
For every even `N ≥ 4` and every path site `j : Fin (N - 1)`, the normalised mid-time
history count converges to `1 + cos Δ(j)` as `T → ∞`. -/
theorem taboo_normalized_coupling_tendsto (N : ℕ) (hN : 4 ≤ N) (heven : Even N) (j : Fin (N - 1)) :
    Tendsto
      (fun T : ℕ =>
        (N : ℝ) * tabooMidtimeCount N T j / (∑ k : Fin (N - 1), tabooMidtimeCount N T k))
      atTop (𝓝 (1 + Real.cos (pathAngle N j))) := by
  obtain ⟨hr_nn, hr_lt, C, _, hbound⟩ := taboo_normalized_coupling_rate N hN heven
  have hzero : Tendsto (fun T : ℕ => C * (tabooSpectralRate N) ^ T) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
    simpa [mul_zero] using hpow.const_mul C
  refine squeeze_zero_norm' (Eventually.of_forall fun T => ?_) hzero |> tendsto_sub_nhds_zero_iff.mp
  simpa [Real.norm_eq_abs] using hbound T j

end Convergence

-- ============================================================================
-- Part 3: Past-only (one-sided, T_+ = 0) taboo stays strictly local
-- ============================================================================

section OneSidedLocal

/-- **Exact one-sided (past-only, `T_+ = 0`) taboo CHSH value:**
Without the future half, the quasi-stationary distribution `W(Δ) = cos(Δ/2)` gives
`E(π/4) = (cos(π/8) - cos(3π/8)) / (cos(π/8) + cos(3π/8)) = √2 - 1`, hence
`S = 4(√2 - 1)`. -/
theorem one_sided_taboo_chsh_eq :
    4 * ((Real.cos (Real.pi / 8) - Real.cos (3 * Real.pi / 8)) /
         (Real.cos (Real.pi / 8) + Real.cos (3 * Real.pi / 8))) = 4 * (Real.sqrt 2 - 1) := by
  have hc1_pos : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc3_pos : 0 < Real.cos (3 * Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsum_pos : 0 < Real.cos (Real.pi / 8) + Real.cos (3 * Real.pi / 8) := by linarith
  have hsq1 : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
    have h := Real.cos_two_mul (Real.pi / 8)
    have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rw [h2, Real.cos_pi_div_four] at h
    linarith
  have hsq3 : Real.cos (3 * Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
    have h := Real.cos_two_mul (3 * Real.pi / 8)
    have h2 : 2 * (3 * Real.pi / 8) = Real.pi - Real.pi / 4 := by ring
    rw [h2, Real.cos_pi_sub, Real.cos_pi_div_four] at h
    linarith
  have hprod : Real.cos (Real.pi / 8) * Real.cos (3 * Real.pi / 8) = Real.sqrt 2 / 4 := by
    have hadd := Real.cos_add (3 * Real.pi / 8) (Real.pi / 8)
    have hsub := Real.cos_sub (3 * Real.pi / 8) (Real.pi / 8)
    have ha : 3 * Real.pi / 8 + Real.pi / 8 = Real.pi / 2 := by ring
    have hs : 3 * Real.pi / 8 - Real.pi / 8 = Real.pi / 4 := by ring
    rw [ha, Real.cos_pi_div_two] at hadd
    rw [hs, Real.cos_pi_div_four] at hsub
    linarith
  have hsq_sum : (Real.cos (Real.pi / 8) + Real.cos (3 * Real.pi / 8)) ^ 2 = (2 + Real.sqrt 2) / 2 := by
    nlinarith
  have hdiff_sq : (Real.cos (Real.pi / 8) - Real.cos (3 * Real.pi / 8)) *
      (Real.cos (Real.pi / 8) + Real.cos (3 * Real.pi / 8)) = Real.sqrt 2 / 2 := by
    nlinarith
  have hr2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2r_pos : 0 < 2 + Real.sqrt 2 := by positivity
  have hdiv : (Real.cos (Real.pi / 8) - Real.cos (3 * Real.pi / 8)) /
      (Real.cos (Real.pi / 8) + Real.cos (3 * Real.pi / 8)) = Real.sqrt 2 - 1 := by
    rw [div_eq_iff hsum_pos.ne']
    have hmul : ((Real.cos (Real.pi / 8) - Real.cos (3 * Real.pi / 8)) -
        (Real.sqrt 2 - 1) * (Real.cos (Real.pi / 8) + Real.cos (3 * Real.pi / 8))) *
        (Real.cos (Real.pi / 8) + Real.cos (3 * Real.pi / 8)) = 0 := by
      have : ((Real.cos (Real.pi / 8) - Real.cos (3 * Real.pi / 8)) -
          (Real.sqrt 2 - 1) * (Real.cos (Real.pi / 8) + Real.cos (3 * Real.pi / 8))) *
          (Real.cos (Real.pi / 8) + Real.cos (3 * Real.pi / 8)) =
          (Real.cos (Real.pi / 8) - Real.cos (3 * Real.pi / 8)) *
          (Real.cos (Real.pi / 8) + Real.cos (3 * Real.pi / 8)) -
          (Real.sqrt 2 - 1) * (Real.cos (Real.pi / 8) + Real.cos (3 * Real.pi / 8)) ^ 2 := by ring
      rw [this, hdiff_sq, hsq_sum]
      nlinarith
    have := (mul_eq_zero.mp hmul).resolve_right hsum_pos.ne'
    linarith
  rw [hdiv]

/-- **Past-only taboo is strictly local (`4(√2 - 1) < 2`):**
Both the past half and the future half of the taboo bridge are indispensable to violate Bell. -/
theorem one_sided_taboo_chsh_lt_two :
    4 * ((Real.cos (Real.pi / 8) - Real.cos (3 * Real.pi / 8)) /
         (Real.cos (Real.pi / 8) + Real.cos (3 * Real.pi / 8))) < 2 := by
  rw [one_sided_taboo_chsh_eq]
  have hlt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end OneSidedLocal

end CorrelationBudget
