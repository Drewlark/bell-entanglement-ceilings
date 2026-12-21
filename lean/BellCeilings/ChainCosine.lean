/-
Copyright (c) 2026. Released under the MIT license.

# Maximal chains force the cosine

A mirror-symmetric law with a positive semidefinite coupling `K` and flat setting frequencies on a common set of
settings, equal settings included, has correlators `E(x, y) = ⟨G x, K G y⟩ / Z` with `E(x, x) ≤ 1`. The chain over `2n`
settings is `∑ E(j, j+1) - E(2n-1, 0)`.

**Scope.** The class only bounds the chain. That a chain is maximal, or nearly so, is an assumption in every theorem
below, not something the class explains.

* `fan_identity`, `FlatRPLaw.chain_gap`: the gap between `N cos(π/N)` and the chain is an explicit sum of squares, over
  the triangles `(0, j, j+1)`, plus the deficits `1 - E(j, j)`. `FlatRPLaw.chain_le` is the resulting bound.
* `FlatRPLaw.arc_theorem`, `kernel_arc_theorem`: **a maximal chain over `2n ≥ 4` settings has
  `E(i, j) = cos((i - j) π/2n)` for every pair**, also the pairs the chain does not contain.
  `FlatRPLaw.recurrence_null` is the recurrence `G(j) + G(j+2) = 2 cos(π/2n) G(j+1)` modulo the null space of `K`.
* `arc_le`: `m` links whose ends have correlator `cos ψ` add up to at most `m cos(ψ/m)`.
* `FlatRPLaw.arc_stable`: a chain within `ε` of maximal has all correlators within `√(14 n ε)` of the cosine.
* `FlatRPLaw.cosine_of_continuous`: **one law for all settings in `[0, π)`, with maximal chains for `n = 2^m` and a
  separately continuous correlator, has `E(x, y) = cos(x - y)` everywhere.**
* `FlatRPLaw.lipschitz_bound`, `FlatRPLaw.lipschitz_stable`: at finite `n` and Lipschitz rate `l` the error is at most
  `(2l + 1) π/(2n)`, plus `√(14 n ε)` for a chain within `ε` of maximal.
* `FlatRPLaw.rotorLaw_maximal`: the rotor coupling `1 + cos(s - t)` with point-mass readings satisfies every hypothesis.
* `card_settings_le`, `maximal_chain_le_card`: a finite boundary space of `N` states has maximal chains only up to
  `2n ≤ 4 ^ N`, so the continuity theorem needs an infinite boundary space and is stated for one.
-/
import Mathlib
import BellCeilings.ChainTrig
import BellCeilings.ReflectionPositivity

namespace BellCeilings.ChainCosine

open Real Finset

/-! ### Chains of vectors for a positive semidefinite form -/

section Form

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

/-- The fan triangle `(0, j, j+1)`: `sin φ u₀ - sin((j+1)φ) uⱼ + sin(jφ) uⱼ₊₁`. -/
noncomputable def fan (φ : ℝ) (u : ℕ → V) (j : ℕ) : V :=
  sin φ • u 0 - sin ((j + 1 : ℕ) * φ) • u j + sin (j * φ) • u (j + 1)

variable (hs : ∀ u v, B u v = B v u)
include hs

/-- **Fan identity.** The links of an open chain, its end correlator and its norms differ by a weighted sum of the
squares of the fan triangles. -/
lemma fan_identity (φ : ℝ) (u : ℕ → V) (m : ℕ) (hS : ∀ k, 1 ≤ k → k ≤ m + 1 → sin (k * φ) ≠ 0) :
    ∑ j ∈ range (m + 1), B (u j) (u (j + 1))
      + ∑ j ∈ range m, B (fan φ u (j + 1)) (fan φ u (j + 1))
          / (2 * sin ((j + 1 : ℕ) * φ) * sin ((j + 2 : ℕ) * φ))
      = cos φ * ∑ j ∈ range m, B (u (j + 1)) (u (j + 1))
        + (cos φ - sin φ * cos ((m + 1 : ℕ) * φ) / sin ((m + 1 : ℕ) * φ)) / 2
            * (B (u 0) (u 0) + B (u (m + 1)) (u (m + 1)))
        + sin φ / sin ((m + 1 : ℕ) * φ) * B (u 0) (u (m + 1)) := by
  induction m with
  | zero =>
    have h1 : sin φ ≠ 0 := by simpa using hS 1 le_rfl le_rfl
    simp only [zero_add, Nat.cast_one, one_mul, Finset.sum_range_one, Finset.sum_range_zero]
    field_simp
    ring
  | succ m ih =>
    have h1 : sin φ ≠ 0 := by simpa using hS 1 le_rfl (by omega)
    have hm : sin ((m + 1 : ℕ) * φ) ≠ 0 := hS (m + 1) (by omega) (by omega)
    have hm2 : sin ((m + 2 : ℕ) * φ) ≠ 0 := hS (m + 2) (by omega) (by omega)
    have ih' := ih fun k h h' => hS k h (by omega)
    rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ (fun j => B (fan φ u (j + 1)) (fan φ u (j + 1))
        / (2 * sin ((j + 1 : ℕ) * φ) * sin ((j + 2 : ℕ) * φ))) m,
      Finset.sum_range_succ (fun j => B (u (j + 1)) (u (j + 1))) m]
    have hfan : B (fan φ u (m + 1)) (fan φ u (m + 1)) =
        sin φ ^ 2 * B (u 0) (u 0) + sin ((m + 2 : ℕ) * φ) ^ 2 * B (u (m + 1)) (u (m + 1))
          + sin ((m + 1 : ℕ) * φ) ^ 2 * B (u (m + 2)) (u (m + 2))
          - 2 * sin φ * sin ((m + 2 : ℕ) * φ) * B (u 0) (u (m + 1))
          + 2 * sin φ * sin ((m + 1 : ℕ) * φ) * B (u 0) (u (m + 2))
          - 2 * sin ((m + 2 : ℕ) * φ) * sin ((m + 1 : ℕ) * φ) * B (u (m + 1)) (u (m + 2)) := by
      simp only [fan, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul]
      rw [hs (u (m + 1)) (u 0), hs (u (m + 1 + 1)) (u 0), hs (u (m + 1 + 1)) (u (m + 1))]
      ring
    have ea : ((m + 2 : ℕ) : ℝ) * φ = (m + 1 : ℕ) * φ + φ := by push_cast; ring
    have es : sin ((m + 2 : ℕ) * φ) = sin ((m + 1 : ℕ) * φ) * cos φ + cos ((m + 1 : ℕ) * φ) * sin φ := by
      rw [ea, sin_add]
    have ec : cos ((m + 2 : ℕ) * φ) = cos ((m + 1 : ℕ) * φ) * cos φ - sin ((m + 1 : ℕ) * φ) * sin φ := by
      rw [ea, cos_add]
    have p1 := sin_sq_add_cos_sq φ
    have p2 := sin_sq_add_cos_sq ((m + 1 : ℕ) * φ)
    show _ + B (u (m + 1)) (u (m + 2)) + (_ + B (fan φ u (m + 1)) (fan φ u (m + 1)) /
        (2 * sin ((m + 1 : ℕ) * φ) * sin ((m + 2 : ℕ) * φ))) = cos φ * (_ + B (u (m + 1)) (u (m + 1)))
        + (cos φ - sin φ * cos ((m + 2 : ℕ) * φ) / sin ((m + 2 : ℕ) * φ)) / 2
          * (B (u 0) (u 0) + B (u (m + 2)) (u (m + 2)))
        + sin φ / sin ((m + 2 : ℕ) * φ) * B (u 0) (u (m + 2))
    rw [hfan]
    set S := sin ((m + 1 : ℕ) * φ)
    set C := cos ((m + 1 : ℕ) * φ)
    set T := sin ((m + 2 : ℕ) * φ)
    set s := sin φ
    set c := cos φ
    -- coefficient identities
    have k0 : s ^ 2 / (2 * S * T) + (c - s * C / S) / 2 = (c - s * cos ((m + 2 : ℕ) * φ) / T) / 2 := by
      rw [ec]; field_simp; rw [es]; linear_combination (-s ^ 2) * p2
    have k1 : T ^ 2 / (2 * S * T) + (c - s * C / S) / 2 = c := by
      field_simp; rw [es]; ring
    have k2 : S ^ 2 / (2 * S * T) = (c - s * cos ((m + 2 : ℕ) * φ) / T) / 2 := by
      rw [ec]; field_simp; rw [es]; linear_combination (-S) * p1
    have k3 : 2 * s * T / (2 * S * T) = s / S := by field_simp
    have k4 : 2 * s * S / (2 * S * T) = s / T := by field_simp
    have k5 : 2 * T * S / (2 * S * T) = 1 := by field_simp
    have hdiv : (s ^ 2 * B (u 0) (u 0) + T ^ 2 * B (u (m + 1)) (u (m + 1)) + S ^ 2 * B (u (m + 2)) (u (m + 2))
          - 2 * s * T * B (u 0) (u (m + 1)) + 2 * s * S * B (u 0) (u (m + 2))
          - 2 * T * S * B (u (m + 1)) (u (m + 2))) / (2 * S * T)
        = s ^ 2 / (2 * S * T) * B (u 0) (u 0) + T ^ 2 / (2 * S * T) * B (u (m + 1)) (u (m + 1))
          + S ^ 2 / (2 * S * T) * B (u (m + 2)) (u (m + 2)) - 2 * s * T / (2 * S * T) * B (u 0) (u (m + 1))
          + 2 * s * S / (2 * S * T) * B (u 0) (u (m + 2))
          - 2 * T * S / (2 * S * T) * B (u (m + 1)) (u (m + 2)) := by ring
    rw [hdiv, k3, k4, k5]
    linear_combination ih' + B (u 0) (u 0) * k0 + B (u (m + 1)) (u (m + 1)) * k1
      + B (u (m + 2)) (u (m + 2)) * k2

variable (hp : ∀ v, 0 ≤ B v v)
include hp

/-- An open chain of `m + 1` links against a free angle `φ`. -/
lemma arc_linear (φ : ℝ) (u : ℕ → V) (hq : ∀ k, B (u k) (u k) ≤ 1) (m : ℕ) (h0 : 0 < φ)
    (h1 : (m + 1 : ℕ) * φ < π) :
    ∑ j ∈ range (m + 1), B (u j) (u (j + 1)) ≤ (m + 1 : ℕ) * cos φ
      + sin φ / sin ((m + 1 : ℕ) * φ) * (B (u 0) (u (m + 1)) - cos ((m + 1 : ℕ) * φ)) := by
  have hpos : ∀ k : ℕ, 1 ≤ k → k ≤ m + 1 → 0 < sin (k * φ) := by
    intro k hk hk'
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : (k : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast hk'
    exact sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hid := fan_identity B hs φ u m fun k h h' => (hpos k h h').ne'
  have hsos : 0 ≤ ∑ j ∈ range m, B (fan φ u (j + 1)) (fan φ u (j + 1))
      / (2 * sin ((j + 1 : ℕ) * φ) * sin ((j + 2 : ℕ) * φ)) := by
    refine Finset.sum_nonneg fun j hj => ?_
    have := Finset.mem_range.mp hj
    have a1 := hpos (j + 1) (by omega) (by omega)
    have a2 := hpos (j + 2) (by omega) (by omega)
    exact div_nonneg (hp _) (by positivity)
  have hS := hpos (m + 1) (by omega) le_rfl
  have hint : ∑ j ∈ range m, B (u (j + 1)) (u (j + 1)) ≤ m := by
    calc _ ≤ ∑ _j ∈ range m, (1 : ℝ) := Finset.sum_le_sum fun j _ => hq _
      _ = m := by simp
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hh : 0 ≤ (cos φ - sin φ * cos ((m + 1 : ℕ) * φ) / sin ((m + 1 : ℕ) * φ)) / 2 := by
    have e : cos φ - sin φ * cos ((m + 1 : ℕ) * φ) / sin ((m + 1 : ℕ) * φ)
        = sin (m * φ) / sin ((m + 1 : ℕ) * φ) := by
      have : (m : ℝ) * φ = (m + 1 : ℕ) * φ - φ := by push_cast; ring
      rw [this, sin_sub]; field_simp
    rw [e]
    have : 0 ≤ sin (m * φ) :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity) (by push_cast at h1; nlinarith)
    positivity
  have hcos : 0 ≤ (m : ℝ) * cos φ := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have h2 : (1 : ℝ) ≤ m := by exact_mod_cast h
      refine mul_nonneg hm0 (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], ?_⟩)
      push_cast at h1; nlinarith
  have hint' : cos φ * ∑ j ∈ range m, B (u (j + 1)) (u (j + 1)) ≤ cos φ * m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have h2 : (0 : ℝ) < m := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left hint (nonneg_of_mul_nonneg_right hcos h2)
  have hends := mul_le_mul_of_nonneg_left (add_le_add (hq 0) (hq (m + 1))) hh
  have e : ((m + 1 : ℕ) : ℝ) * cos φ
      + sin φ / sin ((m + 1 : ℕ) * φ) * (B (u 0) (u (m + 1)) - cos ((m + 1 : ℕ) * φ))
      = cos φ * m + (cos φ - sin φ * cos ((m + 1 : ℕ) * φ) / sin ((m + 1 : ℕ) * φ)) / 2 * (1 + 1)
        + sin φ / sin ((m + 1 : ℕ) * φ) * B (u 0) (u (m + 1)) := by
    push_cast; ring
  rw [e]; linarith

omit hp in
/-- Cauchy-Schwarz for vectors of norm at most one. -/
lemma abs_form_le_one (hp : ∀ v, 0 ≤ B v v) (u v : V) (hu : B u u ≤ 1) (hv : B v v ≤ 1) : |B u v| ≤ 1 := by
  have h1 := hp (u + v)
  have h2 := hp (u - v)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h1 h2
  rw [hs v u] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- **Arc bound.** `m ≥ 1` links between vectors of norm at most one whose ends have correlator `cos ψ` add up to at
most `m cos(ψ/m)`. -/
theorem arc_le (u : ℕ → V) (hq : ∀ k, B (u k) (u k) ≤ 1) (m : ℕ) (hm : 1 ≤ m) (ψ : ℝ) (h0 : 0 ≤ ψ)
    (h1 : ψ ≤ π) (hψ : B (u 0) (u m) = cos ψ) :
    ∑ j ∈ range m, B (u j) (u (j + 1)) ≤ m * cos (ψ / m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]
    calc _ ≤ ∑ _j ∈ range m, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => (abs_le.mp (abs_form_le_one B hs hp _ _ (hq _) (hq _))).2
      _ = m * cos (0 / m) := by simp
  -- every angle below `ψ/m` gives a bound; pass to the limit
  have hstep : ∀ φ ∈ Set.Ioo 0 (ψ / m), ∑ j ∈ range m, B (u j) (u (j + 1)) ≤ m * cos φ := by
    rintro φ ⟨hφ0, hφ1⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hφ2 : ((k + 1 : ℕ) : ℝ) * φ < ψ := by rw [lt_div_iff₀ hm0] at hφ1; linarith
    have hlin := arc_linear B hs hp φ u hq k hφ0 (by linarith)
    have hsn : 0 < sin ((k + 1 : ℕ) * φ) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast hm
    have hs0 : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ0.le (by nlinarith)
    have hle : B (u 0) (u (k + 1)) - cos ((k + 1 : ℕ) * φ) ≤ 0 := by
      rw [hψ]
      linarith [cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) * φ) h1 hφ2.le]
    have := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hs0 hsn.le) hle
    linarith
  have hpos : 0 < ψ / m := by positivity
  have hcl : ψ / m ∈ closure (Set.Ioo 0 (ψ / m)) := by
    rw [closure_Ioo hpos.ne]; exact ⟨hpos.le, le_rfl⟩
  exact le_on_closure (f := fun _ => ∑ j ∈ range m, B (u j) (u (j + 1))) (g := fun φ => m * cos φ)
    hstep continuousOn_const (by fun_prop) hcl

omit hs hp in
/-- The window sum of an `N`-periodic sequence does not depend on where the window starts. -/
lemma sum_window (t : ℕ → ℝ) (N : ℕ) (ht : ∀ k, t (k + N) = t k) (i : ℕ) :
    ∑ k ∈ range N, t (i + k) = ∑ k ∈ range N, t k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih]
    have a := Finset.sum_range_succ (fun k => t (i + k)) N
    have b := Finset.sum_range_succ' (fun k => t (i + k)) N
    rw [ht i] at a
    have c : ∑ k ∈ range N, t (i + 1 + k) = ∑ k ∈ range N, t (i + (k + 1)) :=
      Finset.sum_congr rfl fun k _ => by congr 1; ring
    rw [c]
    simp only [add_zero] at b
    linarith

omit hs hp in
/-- An angle gap `d` spread over `m` links costs at least `d² / (7m)`. -/
lemma gap_sq {m l z d ε : ℝ} (hm : 1 ≤ m) (hl : 0 ≤ l) (hd : m * z = d) (h : m * (z ^ 2 / 7) ≤ ε) :
    d ^ 2 ≤ 7 * (m + l) * ε := by
  have hε : 0 ≤ ε := le_trans (by positivity) h
  have h1 : d ^ 2 = 7 * m * (m * (z ^ 2 / 7)) := by rw [← hd]; ring
  rw [h1]
  calc 7 * m * (m * (z ^ 2 / 7)) ≤ 7 * m * ε := mul_le_mul_of_nonneg_left h (by linarith)
    _ ≤ 7 * (m + l) * ε := by nlinarith [mul_nonneg hl hε]

/-- **Stable arc theorem for a form.** A twisted cycle (`a (k + N) = - a k`) of `N ≥ 4` vectors of norm at most one
whose links add up to at least `N cos(π/N) - ε` has all its correlators within `√(7Nε)` of the cosine. -/
theorem twisted_chain_stable (a : ℕ → V) (N : ℕ) (hN : 4 ≤ N) (ha : ∀ k, a (k + N) = -a k)
    (hq : ∀ k, B (a k) (a k) ≤ 1) (ε : ℝ)
    (hI : N * cos (π / N) - ε ≤ ∑ k ∈ range N, B (a k) (a (k + 1))) (i m : ℕ) (hm : 1 ≤ m) (hmN : m < N) :
    |B (a i) (a (i + m)) - cos (m * (π / N))| ≤ √(7 * N * ε) := by
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set θ := π / N with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ π / 4 := by
    rw [hθ]; exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) hN4
  have hNθ : N * θ = π := by rw [hθ]; field_simp
  obtain ⟨l, rfl⟩ : ∃ l, N = m + l := ⟨N - m, by omega⟩
  have hl : 1 ≤ l := by omega
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl0 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  set x := B (a i) (a (i + m)) with hx
  have hx1 := abs_le.mp (abs_form_le_one B hs hp _ _ (hq i) (hq (i + m)))
  set ψ := arccos x with hψ
  have hcosψ : cos ψ = x := cos_arccos hx1.1 hx1.2
  have hψ0 : 0 ≤ ψ := arccos_nonneg x
  have hψ1 : ψ ≤ π := arccos_le_pi x
  -- split the window at `i + m`
  have hwin := sum_window (fun k => B (a k) (a (k + 1))) (m + l) (fun k => by
    show B (a (k + (m + l))) (a (k + (m + l) + 1)) = _
    rw [show k + (m + l) + 1 = (k + 1) + (m + l) by ring, ha, ha]; simp) i
  rw [← hwin, Finset.sum_range_add] at hI
  have A1 := arc_le B hs hp (fun k => a (i + k)) (fun k => hq _) m hm ψ hψ0 hψ1 (by simpa using hcosψ.symm)
  have A2 := arc_le B hs hp (fun k => a (i + m + k)) (fun k => hq _) l hl (π - ψ) (by linarith) (by linarith) (by
    show B (a (i + m + 0)) (a (i + m + l)) = _
    rw [show i + m + l = i + (m + l) by ring, ha, map_neg, hs, cos_pi_sub, hcosψ]; rfl)
  have A2' : ∑ k ∈ range l, B (a (i + (m + k))) (a (i + (m + k) + 1)) ≤ l * cos ((π - ψ) / l) := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) A2
    simp only [add_assoc]
  have A1' : ∑ k ∈ range m, B (a (i + k)) (a (i + k + 1)) ≤ m * cos (ψ / m) := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) A1
    simp only [add_assoc]
  have hsplit : (m : ℝ) * θ + l * θ = π := by rw [← hNθ]; push_cast; ring
  have ey1 : (m : ℝ) * (ψ / m - θ) = ψ - m * θ := by field_simp
  have ey2 : (l : ℝ) * ((π - ψ) / l - θ) = -(ψ - m * θ) := by
    have : (l : ℝ) * ((π - ψ) / l - θ) = π - ψ - l * θ := by field_simp
    rw [this]; linarith
  have y1 : ψ / m ≤ π := (div_le_self hψ0 hm0).trans hψ1
  have y2 : (π - ψ) / l ≤ π := (div_le_self (by linarith) hl0).trans (by linarith)
  have y10 : 0 ≤ ψ / m := by positivity
  have y20 : 0 ≤ (π - ψ) / l := div_nonneg (by linarith) (by linarith)
  have t1 := mul_le_mul_of_nonneg_left (cos_le_tangent hθ0 hθ1 y10 y1) (by linarith : (0 : ℝ) ≤ m)
  have t2 := mul_le_mul_of_nonneg_left (cos_le_tangent hθ0 hθ1 y20 y2) (by linarith : (0 : ℝ) ≤ l)
  have e1 : (m : ℝ) * (cos θ - sin θ * (ψ / m - θ)) = m * cos θ - sin θ * (ψ - m * θ) := by
    rw [← ey1]; ring
  have e2 : (l : ℝ) * (cos θ - sin θ * ((π - ψ) / l - θ)) = l * cos θ + sin θ * (ψ - m * θ) := by
    linear_combination (-sin θ) * ey2
  rw [e1] at t1
  rw [e2] at t2
  have hcast : ((m + l : ℕ) : ℝ) = m + l := by push_cast; ring
  rw [hcast] at hI ⊢
  have hsq : (ψ - m * θ) ^ 2 ≤ 7 * (m + l) * ε := by
    rcases le_total m l with hml | hml
    · have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast (by omega : 2 ≤ l)
      have h3 : (π - ψ) / l ≤ π / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      have t := mul_le_mul_of_nonneg_left (cos_le_tangent_sub_sq hθ0 hθ1 y20 h3) (by linarith : (0 : ℝ) ≤ l)
      rw [mul_sub, e2] at t
      have := gap_sq (ε := ε) hl0 (by linarith : (0 : ℝ) ≤ m) ey2 (by linarith)
      rw [neg_sq] at this; linarith
    · have hl2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
      have h3 : ψ / m ≤ π / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      have t := mul_le_mul_of_nonneg_left (cos_le_tangent_sub_sq hθ0 hθ1 y10 h3) (by linarith : (0 : ℝ) ≤ m)
      rw [mul_sub, e1] at t
      exact gap_sq (ε := ε) hm0 (by linarith : (0 : ℝ) ≤ l) ey1 (by linarith)
  rw [← hcosψ]
  refine (abs_cos_sub_cos_le ψ (m * θ)).trans ?_
  exact Real.abs_le_sqrt hsq

end Form

/-! ### Mirror laws with flat setting frequencies -/

/-- A mirror-symmetric law with flat setting frequencies and a positive semidefinite coupling, for an arbitrary
(possibly infinite) boundary space. `V` is the real vector space of boundary weights, `B f g = ⟨f, K g⟩` the coupling
across the source, and `M x a` the weight of setting `x` with outcome `a`, the same on both sides. Only the table
entries `⟨M x a, K M y b⟩` are required to be non-negative; this follows from `K ≥ 0`, `M ≥ 0` (`ofKernel`).
Flatness is required on every pair of settings, equal settings included. -/
structure FlatRPLaw (X V : Type*) [AddCommGroup V] [Module ℝ V] where
  B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  symm : ∀ u v, B u v = B v u
  psd : ∀ v, 0 ≤ B v v
  M : X → Bool → V
  nonneg : ∀ x a y b, 0 ≤ B (M x a) (M y b)
  Z : ℝ
  Z_pos : 0 < Z
  flat : ∀ x y, B (M x true + M x false) (M y true + M y false) = Z

namespace FlatRPLaw

variable {X V : Type*} [AddCommGroup V] [Module ℝ V] (W : FlatRPLaw X V)

/-- The outcome difference `G x = M(x, +) - M(x, -)`. -/
def G (x : X) : V := W.M x true - W.M x false

/-- The correlator of a pair of settings. -/
noncomputable def E (x y : X) : ℝ := W.B (W.G x) (W.G y) / W.Z

lemma E_symm (x y : X) : W.E x y = W.E y x := by rw [E, E, W.symm]

lemma E_self_le_one (x : X) : W.E x x ≤ 1 := by
  rw [E, div_le_one W.Z_pos, ← W.flat x x, G]
  have h1 := W.nonneg x true x false
  have h2 := W.nonneg x false x true
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  linarith

/-- The value of the chain over the `N` settings `s 0, …, s (N - 1)`: neighbours count positively and the closing
pair negatively. For `N = 2n` this is the chained Bell expression with `n` settings on each side. -/
noncomputable def chain (s : ℕ → X) (N : ℕ) : ℝ :=
  ∑ j ∈ range (N - 1), W.E (s j) (s (j + 1)) - W.E (s (N - 1)) (s 0)

/-- The antiperiodic extension of the vectors of a chain. -/
noncomputable def ext (s : ℕ → X) (N k : ℕ) : V := (-1 : ℝ) ^ (k / N) • W.G (s (k % N))

lemma ext_add (s : ℕ → X) {N : ℕ} (hN : 0 < N) (k : ℕ) : W.ext s N (k + N) = -W.ext s N k := by
  rw [ext, ext, Nat.add_div_right _ hN, Nat.add_mod_right, pow_succ]; simp

lemma ext_of_lt (s : ℕ → X) {N k : ℕ} (hk : k < N) : W.ext s N k = W.G (s k) := by
  rw [ext, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]; simp

lemma ext_self (s : ℕ → X) {N : ℕ} (hN : 0 < N) : W.ext s N N = -W.G (s 0) := by
  have := W.ext_add s hN 0
  rwa [zero_add, W.ext_of_lt s hN] at this

/-- The coupling normalised by the setting frequency. -/
noncomputable def nB : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := W.Z⁻¹ • W.B

lemma nB_apply (u v : V) : W.nB u v = W.B u v / W.Z := by
  simp [nB, div_eq_inv_mul]

lemma nB_symm (u v : V) : W.nB u v = W.nB v u := by rw [nB_apply, nB_apply, W.symm]

lemma nB_psd (v : V) : 0 ≤ W.nB v v := by rw [nB_apply]; exact div_nonneg (W.psd v) W.Z_pos.le

lemma nB_ext_le (s : ℕ → X) (N k : ℕ) : W.nB (W.ext s N k) (W.ext s N k) ≤ 1 := by
  have h : W.nB (W.ext s N k) (W.ext s N k) = W.E (s (k % N)) (s (k % N)) := by
    simp only [ext, map_smul, LinearMap.smul_apply, smul_eq_mul, nB_apply, E]
    rw [← mul_assoc, ← mul_pow]; norm_num
  rw [h]; exact W.E_self_le_one _

lemma chain_eq (s : ℕ → X) {N : ℕ} (hN : 1 ≤ N) :
    W.chain s N = ∑ k ∈ range N, W.nB (W.ext s N k) (W.ext s N (k + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ, chain, Nat.add_sub_cancel, W.ext_self s (by omega), W.ext_of_lt s (Nat.lt_succ_self n),
    map_neg, nB_apply, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.mp hk
  rw [W.ext_of_lt s (by omega), W.ext_of_lt s (by omega), nB_apply]; rfl

/-- **Fan identity for a law.** The gap between `N cos(π/N)` and the chain is a sum of non-negative terms: the
deficits of the diagonal correlators and the squares of the fan triangles. -/
theorem chain_gap (s : ℕ → X) (n : ℕ) :
    (n + 2 : ℕ) * cos (π / (n + 2 : ℕ)) - W.chain s (n + 2)
      = cos (π / (n + 2 : ℕ)) * ∑ j ∈ range (n + 2), (1 - W.E (s j) (s j))
        + ∑ j ∈ range n, W.nB (fan (π / (n + 2 : ℕ)) (fun k => W.G (s k)) (j + 1))
              (fan (π / (n + 2 : ℕ)) (fun k => W.G (s k)) (j + 1))
            / (2 * sin ((j + 1 : ℕ) * (π / (n + 2 : ℕ))) * sin ((j + 2 : ℕ) * (π / (n + 2 : ℕ)))) := by
  set θ := π / (n + 2 : ℕ) with hθ
  have hN0 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
  have hNθ : ((n + 2 : ℕ) : ℝ) * θ = π := by rw [hθ]; field_simp
  have hθ0 : 0 < θ := by positivity
  have hS : ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 → sin (k * θ) ≠ 0 := by
    intro k hk hk'
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : (k : ℝ) + 1 ≤ (n + 2 : ℕ) := by exact_mod_cast (by omega : k + 1 ≤ n + 2)
    exact (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)).ne'
  have hid := fan_identity W.nB W.nB_symm θ (fun k => W.G (s k)) n hS
  have hlast : ((n + 1 : ℕ) : ℝ) * θ = π - θ := by rw [← hNθ]; push_cast; ring
  have hs0 : sin θ ≠ 0 := by simpa using hS 1 le_rfl (by omega)
  rw [hlast, sin_pi_sub, cos_pi_sub] at hid
  have e1 : (cos θ - sin θ * -cos θ / sin θ) / 2 = cos θ := by field_simp; ring
  rw [e1, div_self hs0, one_mul] at hid
  have hE : ∀ x y, W.nB (W.G x) (W.G y) = W.E x y := fun x y => W.nB_apply _ _
  simp only [hE] at hid
  rw [chain, show n + 2 - 1 = n + 1 from rfl, Finset.sum_sub_distrib,
    Finset.sum_range_succ (fun j => W.E (s j) (s j)) (n + 1), Finset.sum_range_succ' (fun j => W.E (s j) (s j)) n,
    W.E_symm (s (n + 1)) (s 0)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  linear_combination -hid

/-- The deficits of the diagonal correlators cost at least their sum times `cos(π/N)`. -/
theorem diag_deficit_le (s : ℕ → X) (N : ℕ) (hN : 2 ≤ N) :
    cos (π / N) * ∑ j ∈ range N, (1 - W.E (s j) (s j)) ≤ N * cos (π / N) - W.chain s N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hgap := W.chain_gap s n
  set θ := π / (n + 2 : ℕ) with hθ
  have hN0 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
  have hNθ : ((n + 2 : ℕ) : ℝ) * θ = π := by rw [hθ]; field_simp
  have hθ0 : 0 < θ := by positivity
  have h3 : 0 ≤ ∑ j ∈ range n, W.nB (fan θ (fun k => W.G (s k)) (j + 1)) (fan θ (fun k => W.G (s k)) (j + 1))
      / (2 * sin ((j + 1 : ℕ) * θ) * sin ((j + 2 : ℕ) * θ)) := by
    refine Finset.sum_nonneg fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hS : ∀ k : ℕ, k ≤ n + 2 → 0 ≤ sin (k * θ) := by
      intro k hk
      have h3 : (k : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast hk
      exact sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    have a1 := hS (j + 1) (by omega)
    have a2 := hS (j + 2) (by omega)
    exact div_nonneg (W.nB_psd _) (by positivity)
  linarith

/-- **The chain bound.** `N ≥ 2` settings give a chain of at most `N cos(π/N)`. -/
theorem chain_le (s : ℕ → X) (N : ℕ) (hN : 2 ≤ N) : W.chain s N ≤ N * cos (π / N) := by
  have h := W.diag_deficit_le s N hN
  have hN0 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 0 ≤ cos (π / N) := cos_nonneg_of_mem_Icc
    ⟨by linarith [pi_pos, div_nonneg pi_pos.le (by linarith : (0 : ℝ) ≤ N)],
      div_le_div_of_nonneg_left pi_pos.le (by norm_num) hN0⟩
  have h2 : 0 ≤ ∑ j ∈ range N, (1 - W.E (s j) (s j)) :=
    Finset.sum_nonneg fun j _ => by linarith [W.E_self_le_one (s j)]
  linarith [mul_nonneg h1 h2]

lemma E_self_nonneg (x : X) : 0 ≤ W.E x x := div_nonneg (W.psd _) W.Z_pos.le

/-- **Stable arc theorem.** If the chain over `N ≥ 4` settings is within `ε` of its maximum `N cos(π/N)`, every
correlator of two settings of the chain, equal settings included, is within `√(7Nε)` of the cosine. -/
theorem arc_stable (s : ℕ → X) (N : ℕ) (hN : 4 ≤ N) (ε : ℝ) (hI : N * cos (π / N) - ε ≤ W.chain s N)
    (i j : ℕ) (hi : i < N) (hj : j < N) :
    |W.E (s i) (s j) - cos (((i : ℝ) - j) * (π / N))| ≤ √(7 * N * ε) := by
  have key : ∀ i j : ℕ, i < j → j < N →
      |W.E (s i) (s j) - cos (((i : ℝ) - j) * (π / N))| ≤ √(7 * N * ε) := by
    intro i j hij hj
    have hI' := hI
    rw [W.chain_eq s (by omega)] at hI'
    have h := twisted_chain_stable W.nB W.nB_symm W.nB_psd (W.ext s N) N hN (W.ext_add s (by omega))
      (W.nB_ext_le s N) ε hI' i (j - i) (by omega) (by omega)
    rw [show i + (j - i) = j by omega, W.ext_of_lt s (by omega), W.ext_of_lt s hj, nB_apply] at h
    have e : ((i : ℝ) - j) * (π / N) = -(((j - i : ℕ) : ℝ) * (π / N)) := by
      rw [Nat.cast_sub hij.le]; ring
    rw [e, cos_neg]; exact h
  rcases lt_trichotomy i j with h | h | h
  · exact key i j h hj
  · subst h
    have hN0 : (4 : ℝ) ≤ N := by exact_mod_cast hN
    have hε : 0 ≤ ε := by linarith [W.chain_le s N (by omega)]
    have hr : (1.4142 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hc := sqrt_two_div_two_le_cos (θ := π / N) (by positivity)
      (div_le_div_of_nonneg_left pi_pos.le (by norm_num) hN0)
    have h1 := W.diag_deficit_le s N (by omega)
    have h2 : 1 - W.E (s i) (s i) ≤ ∑ j ∈ range N, (1 - W.E (s j) (s j)) :=
      Finset.single_le_sum (f := fun j => 1 - W.E (s j) (s j))
        (fun j _ => by linarith [W.E_self_le_one (s j)]) (Finset.mem_range.mpr hi)
    have h3 := W.E_self_le_one (s i)
    have h4 := W.E_self_nonneg (s i)
    have h5 : 1 - W.E (s i) (s i) ≤ 2 * ε := by
      have : (0.7 : ℝ) * (1 - W.E (s i) (s i)) ≤ cos (π / N) * ∑ j ∈ range N, (1 - W.E (s j) (s j)) :=
        mul_le_mul (by linarith) h2 (by linarith) (by linarith)
      linarith
    rw [sub_self, zero_mul, cos_zero]
    refine Real.abs_le_sqrt ?_
    have h6 : (W.E (s i) (s i) - 1) ^ 2 ≤ 2 * ε := by nlinarith
    nlinarith
  · rw [W.E_symm, ← cos_neg, show -(((i : ℝ) - j) * (π / N)) = ((j : ℝ) - i) * (π / N) by ring]
    exact key j i h hi

/-- The chain over the `2n` settings `s 0, …, s (2n - 1)` is maximal. -/
def Maximal (s : ℕ → X) (n : ℕ) : Prop := W.chain s (2 * n) = 2 * n * cos (π / (2 * n))

/-- **Arc theorem.** If the chain over `2n ≥ 4` settings is maximal, `∑ E(j, j+1) - E(2n-1, 0) = 2n cos(π/2n)`, then
`E(i, j) = cos((i - j) π/2n)` for every pair of settings of the chain, equal settings included. Maximality is an
assumption: the class bounds the chain and does not say why a law would reach the bound. -/
theorem arc_theorem (s : ℕ → X) (n : ℕ) (hn : 2 ≤ n) (hI : W.Maximal s n) (i j : ℕ) (hi : i < 2 * n)
    (hj : j < 2 * n) : W.E (s i) (s j) = cos (((i : ℝ) - j) * (π / (2 * n))) := by
  have hI' : W.chain s (2 * n) = (2 * n : ℕ) * cos (π / (2 * n : ℕ)) := by push_cast; exact hI
  have h := W.arc_stable s (2 * n) (by omega) 0 (by rw [hI', sub_zero]) i j hi hj
  rw [mul_zero, sqrt_zero] at h
  have := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  push_cast at this; linarith

/-- **The recurrence behind the arc theorem.** At a maximal chain `G(j) + G(j+2) = 2 cos(π/2n) G(j+1)` in the quotient
by the null space of the coupling: the difference is orthogonal to every boundary weight. -/
theorem recurrence_null (s : ℕ → X) (n : ℕ) (hn : 2 ≤ n) (hI : W.Maximal s n) (j : ℕ) (hj : j + 2 < 2 * n) (w : V) :
    W.B (W.G (s j) + W.G (s (j + 2)) - (2 * cos (π / (2 * n))) • W.G (s (j + 1))) w = 0 := by
  set c := cos (π / (2 * n)) with hc
  set v := W.G (s j) + W.G (s (j + 2)) - (2 * c) • W.G (s (j + 1)) with hv
  have hE : ∀ x y, W.B (W.G x) (W.G y) = W.Z * W.E x y := fun x y => by
    rw [E, mul_div_cancel₀ _ W.Z_pos.ne']
  have e : ∀ i k : ℕ, i < 2 * n → k < 2 * n → W.E (s i) (s k) = cos (((i : ℝ) - k) * (π / (2 * n))) :=
    fun i k hi hk => W.arc_theorem s n hn hI i k hi hk
  have a0 : ∀ i, i < 2 * n → W.E (s i) (s i) = 1 := fun i hi => by rw [e i i hi hi]; simp
  have a1 : W.E (s j) (s (j + 1)) = c := by
    rw [e _ _ (by omega) (by omega), hc, ← cos_neg]; congr 1; push_cast; ring
  have a2 : W.E (s (j + 1)) (s (j + 2)) = c := by
    rw [e _ _ (by omega) (by omega), hc, ← cos_neg]; congr 1; push_cast; ring
  have a3 : W.E (s j) (s (j + 2)) = 2 * c ^ 2 - 1 := by
    rw [e _ _ (by omega) (by omega), hc, ← cos_two_mul, ← cos_neg]; congr 1; push_cast; ring
  have hvv : W.B v v = 0 := by
    simp only [hv, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hE]
    rw [W.E_symm (s (j + 2)) (s j), W.E_symm (s (j + 1)) (s j), W.E_symm (s (j + 2)) (s (j + 1)),
      a0 j (by omega), a0 (j + 1) (by omega), a0 (j + 2) (by omega), a1, a2, a3]
    ring
  -- a vector of zero norm is orthogonal to everything
  have hq : ∀ t : ℝ, 0 ≤ W.B w w + 2 * t * W.B v w := by
    intro t
    have h := W.psd (w + t • v)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hvv, W.symm w v] at h
    linarith
  by_contra hne
  have h := hq (-(W.B w w + 1) / (2 * W.B v w))
  have e2 : 2 * (-(W.B w w + 1) / (2 * W.B v w)) * W.B v w = -(W.B w w + 1) := by field_simp
  rw [e2] at h; linarith

/-! ### One law for every setting in `[0, π)` -/

/-- The `j`-th of `N` equally spaced settings in `[0, π)`. -/
noncomputable def grid (N j : ℕ) : Set.Ico (0 : ℝ) π :=
  ⟨(j % N : ℕ) * (π / N), by positivity, by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp [pi_pos]
    · have h0 : (0 : ℝ) < N := by exact_mod_cast h
      have h1 : ((j % N : ℕ) : ℝ) < N := by exact_mod_cast Nat.mod_lt j h
      calc ((j % N : ℕ) : ℝ) * (π / N) < N * (π / N) := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = π := by field_simp⟩

lemma grid_val {N j : ℕ} (hj : j < N) : (grid N j : ℝ) = j * (π / N) := by
  simp only [grid, Nat.mod_eq_of_lt hj]

lemma exists_grid_near {N : ℕ} (hN : 0 < N) (y : Set.Ico (0 : ℝ) π) :
    ∃ j, j < N ∧ 0 ≤ (y : ℝ) - grid N j ∧ (y : ℝ) - grid N j < π / N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hθ : 0 < π / N := by positivity
  have h1 := Nat.floor_le (div_nonneg y.2.1 hθ.le)
  have h2 := Nat.lt_floor_add_one ((y : ℝ) / (π / N))
  rw [le_div_iff₀ hθ] at h1
  rw [div_lt_iff₀ hθ] at h2
  have hj : ⌊(y : ℝ) / (π / N)⌋₊ < N := by
    rw [Nat.floor_lt (div_nonneg y.2.1 hθ.le), div_lt_iff₀ hθ]
    have : (N : ℝ) * (π / N) = π := by field_simp
    rw [this]; exact y.2.2
  refine ⟨_, hj, ?_, ?_⟩ <;> rw [grid_val hj] <;> linarith

variable (L : FlatRPLaw (Set.Ico (0 : ℝ) π) V)

lemma grid_cos (n : ℕ) (hn : 2 ≤ n) (hI : L.Maximal (grid (2 * n)) n) (i j : ℕ) (hi : i < 2 * n) (hj : j < 2 * n) :
    L.E (grid (2 * n) i) (grid (2 * n) j) = cos ((grid (2 * n) i : ℝ) - grid (2 * n) j) := by
  rw [L.arc_theorem _ n hn hI i j hi hj, grid_val hi, grid_val hj]; congr 1; push_cast; ring

/-- **Continuity theorem.** One law covers every setting in `[0, π)`, its equally spaced chains are maximal for
`n = 2^m`, every `m ≥ 1`, and its correlator is continuous in one argument (hence in each separately, by mirror
symmetry). Then `E(x, y) = cos(x - y)` everywhere. -/
theorem cosine_of_continuous (hmax : ∀ m, 1 ≤ m → L.Maximal (grid (2 * 2 ^ m)) (2 ^ m))
    (hc : ∀ x, Continuous (L.E x)) (x y : Set.Ico (0 : ℝ) π) : L.E x y = cos ((x : ℝ) - y) := by
  have two_le : ∀ m, 1 ≤ m → 2 ≤ 2 ^ m := fun m hm => by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  -- the dyadic settings are dense, at every level from `k` on
  have dense : ∀ (k : ℕ) (P : Set (Set.Ico (0 : ℝ) π)), IsClosed P →
      (∀ m, k ≤ m → ∀ j, j < 2 * 2 ^ m → grid (2 * 2 ^ m) j ∈ P) → ∀ z, z ∈ P := by
    intro k P hP hgrid z
    rw [← hP.closure_eq, Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_gt (π / δ)
    have hpow : ((m + k : ℕ) : ℝ) < (2 * 2 ^ (m + k) : ℕ) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m + k)).trans_le (by omega)
    obtain ⟨j, hj, h1, h2⟩ := exists_grid_near (N := 2 * 2 ^ (m + k)) (by positivity) z
    refine ⟨_, hgrid (m + k) (by omega) j hj, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg h1]
    refine h2.trans ?_
    have hN0 : (0 : ℝ) < (2 * 2 ^ (m + k) : ℕ) := by positivity
    rw [div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hδ] at hm
    have : (m : ℝ) < (2 * 2 ^ (m + k) : ℕ) := lt_of_le_of_lt (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]) hpow
    nlinarith
  have closed : ∀ x : Set.Ico (0 : ℝ) π, IsClosed {y | L.E x y = cos ((x : ℝ) - y)} := fun x =>
    isClosed_eq (hc x) (by fun_prop)
  -- a dyadic setting stays on every finer grid
  have nest : ∀ k l i, i < 2 * 2 ^ k → i * 2 ^ l < 2 * 2 ^ (k + l) ∧
      grid (2 * 2 ^ k) i = grid (2 * 2 ^ (k + l)) (i * 2 ^ l) := by
    intro k l i hi
    have h : i * 2 ^ l < 2 * 2 ^ (k + l) := by
      rw [pow_add, ← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hi (by positivity)
    refine ⟨h, Subtype.ext ?_⟩
    rw [grid_val hi, grid_val h]
    push_cast; rw [pow_add]; field_simp
  have step : ∀ k, 1 ≤ k → ∀ i, i < 2 * 2 ^ k → ∀ y, L.E (grid (2 * 2 ^ k) i) y =
      cos ((grid (2 * 2 ^ k) i : ℝ) - y) := by
    intro k hk i hi
    refine dense k _ (closed _) fun m hm j hj => ?_
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨h1, h2⟩ := nest k l i hi
    show L.E _ _ = _
    rw [h2]
    exact L.grid_cos _ (two_le _ (by omega)) (hmax _ (by omega)) _ _ h1 hj
  rw [L.E_symm, ← neg_sub, cos_neg]
  refine dense 1 {x | L.E y x = cos ((y : ℝ) - x)} (closed y) (fun m hm j hj => ?_) x
  show L.E _ _ = _
  rw [L.E_symm, step m hm j hj, ← neg_sub, cos_neg]

/-- **Finite chain, Lipschitz correlator.** If a single chain of `2n` equally spaced settings is within `ε` of maximal
and `E` is Lipschitz with rate `l` in one argument, `E` is within `(2l + 1) π/(2n) + √(14 n ε)` of the cosine at every
pair of settings in `[0, π)`. -/
theorem lipschitz_stable (n : ℕ) (hn : 2 ≤ n) (ε : ℝ)
    (hI : 2 * n * cos (π / (2 * n)) - ε ≤ L.chain (grid (2 * n)) (2 * n)) (l : ℝ)
    (hl : ∀ x y y', |L.E x y - L.E x y'| ≤ l * |(y : ℝ) - y'|) (x y : Set.Ico (0 : ℝ) π) :
    |L.E x y - cos ((x : ℝ) - y)| ≤ (2 * l + 1) * (π / (2 * n)) + √(14 * n * ε) := by
  have hl0 : 0 ≤ l := by
    have h := (abs_nonneg _).trans (hl ⟨0, le_rfl, pi_pos⟩ ⟨π / 2, by positivity, by linarith [pi_pos]⟩ ⟨0, le_rfl, pi_pos⟩)
    simp only [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < π / 2)] at h
    exact nonneg_of_mul_nonneg_left h (by positivity)
  obtain ⟨i, hi, x1, x2⟩ := exists_grid_near (N := 2 * n) (by omega) x
  obtain ⟨j, hj, y1, y2⟩ := exists_grid_near (N := 2 * n) (by omega) y
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * n := by push_cast; ring
  have h1 := L.arc_stable (grid (2 * n)) (2 * n) (by omega) ε (by rw [hcast]; exact hI) i j hi hj
  have e : ((i : ℝ) - j) * (π / (2 * n : ℕ)) = (grid (2 * n) i : ℝ) - grid (2 * n) j := by
    rw [grid_val hi, grid_val hj]; ring
  rw [e, hcast, show (7 : ℝ) * (2 * n) * ε = 14 * n * ε by ring] at h1
  rw [hcast] at x2 y2
  set gx := grid (2 * n) i
  set gy := grid (2 * n) j
  have h2 : |L.E x y - L.E x gy| ≤ l * (π / (2 * n)) :=
    (hl x y gy).trans (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg y1]; exact y2.le) hl0)
  have h3 : |L.E x gy - L.E gx gy| ≤ l * (π / (2 * n)) := by
    rw [L.E_symm x gy, L.E_symm gx gy]
    exact (hl gy x gx).trans (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg x1]; exact x2.le) hl0)
  have h4 : |cos ((gx : ℝ) - gy) - cos ((x : ℝ) - y)| ≤ π / (2 * n) := by
    refine (abs_cos_sub_cos_le _ _).trans ?_
    rw [abs_le]; constructor <;> linarith
  have e2 : L.E x y - cos ((x : ℝ) - y) = (L.E x y - L.E x gy) + (L.E x gy - L.E gx gy)
      + (L.E gx gy - cos ((gx : ℝ) - gy)) + (cos ((gx : ℝ) - gy) - cos ((x : ℝ) - y)) := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  have := (abs_add_le (L.E x y - L.E x gy + (L.E x gy - L.E gx gy)) (L.E gx gy - cos ((gx : ℝ) - gy)))
  have := abs_add_le (L.E x y - L.E x gy) (L.E x gy - L.E gx gy)
  linarith

/-- The Lipschitz bound at an exactly maximal chain: the error is at most `(2l + 1) π/(2n)`. -/
theorem lipschitz_bound (n : ℕ) (hn : 2 ≤ n) (hI : L.Maximal (grid (2 * n)) n) (l : ℝ)
    (hl : ∀ x y y', |L.E x y - L.E x y'| ≤ l * |(y : ℝ) - y'|) (x y : Set.Ico (0 : ℝ) π) :
    |L.E x y - cos ((x : ℝ) - y)| ≤ (2 * l + 1) * (π / (2 * n)) := by
  have h := L.lipschitz_stable n hn 0 (by rw [sub_zero]; exact hI.ge) l hl x y
  rwa [mul_zero, sqrt_zero, add_zero] at h

/-! ### A law that satisfies every hypothesis: point masses on the circle -/

/-- The rotor coupling `K(s, t) = 1 + cos(s - t)` on finitely supported weights on the circle. -/
noncomputable def rotorForm : (ℝ →₀ ℝ) →ₗ[ℝ] (ℝ →₀ ℝ) →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ fun _ => (1 : ℝ)).smulRight (Finsupp.linearCombination ℝ fun _ => (1 : ℝ))
    + (Finsupp.linearCombination ℝ cos).smulRight (Finsupp.linearCombination ℝ cos)
    + (Finsupp.linearCombination ℝ sin).smulRight (Finsupp.linearCombination ℝ sin)

lemma rotorForm_apply (u v : ℝ →₀ ℝ) : rotorForm u v =
    Finsupp.linearCombination ℝ (fun _ => (1 : ℝ)) u * Finsupp.linearCombination ℝ (fun _ => (1 : ℝ)) v
      + Finsupp.linearCombination ℝ cos u * Finsupp.linearCombination ℝ cos v
      + Finsupp.linearCombination ℝ sin u * Finsupp.linearCombination ℝ sin v := by
  simp [rotorForm]

lemma rotorForm_single (s t : ℝ) : rotorForm (Finsupp.single s 1) (Finsupp.single t 1) = 1 + cos (s - t) := by
  rw [rotorForm_apply, cos_sub]; simp; ring

/-- The rotor law: setting `x` reads the boundary state at `angle x` (outcome `+`) or at the opposite point. -/
noncomputable def rotorLaw {X : Type*} (angle : X → ℝ) : FlatRPLaw X (ℝ →₀ ℝ) where
  B := rotorForm
  symm u v := by rw [rotorForm_apply, rotorForm_apply]; ring
  psd v := by
    rw [rotorForm_apply]
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  M x a := Finsupp.single (if a then angle x else angle x + π) 1
  nonneg x a y b := by
    rw [rotorForm_single]; linarith [neg_one_le_cos ((if a then angle x else angle x + π) - if b then angle y else angle y + π)]
  Z := 4
  Z_pos := by norm_num
  flat x y := by
    simp only [map_add, LinearMap.add_apply, ite_true, rotorForm_single]
    simp only [Bool.false_eq_true, ite_false]
    rw [show angle x + π - angle y = angle x - angle y + π by ring,
      show angle x - (angle y + π) = angle x - angle y - π by ring,
      show angle x + π - (angle y + π) = angle x - angle y by ring, cos_add_pi, cos_sub_pi]
    ring

theorem rotorLaw_E {X : Type*} (angle : X → ℝ) (x y : X) : (rotorLaw angle).E x y = cos (angle x - angle y) := by
  simp only [E, G, rotorLaw, map_sub, LinearMap.sub_apply, ite_true, rotorForm_single]
  simp only [Bool.false_eq_true, ite_false]
  rw [show angle x + π - angle y = angle x - angle y + π by ring,
    show angle x - (angle y + π) = angle x - angle y - π by ring,
    show angle x + π - (angle y + π) = angle x - angle y by ring, cos_add_pi, cos_sub_pi]
  ring

/-- **The hypotheses of the continuity theorem are satisfiable:** the rotor law has a continuous correlator and a
maximal chain for every `n ≥ 1`. -/
theorem rotorLaw_maximal :
    (∀ x, Continuous ((rotorLaw fun x : Set.Ico (0 : ℝ) π => (x : ℝ)).E x)) ∧
      ∀ n, 1 ≤ n → (rotorLaw fun x : Set.Ico (0 : ℝ) π => (x : ℝ)).Maximal (grid (2 * n)) n := by
  constructor
  · intro x
    simp only [funext (rotorLaw_E (fun x : Set.Ico (0 : ℝ) π => (x : ℝ)) x)]
    fun_prop
  · intro n hn
    obtain ⟨k, hk⟩ : ∃ k, 2 * n = k + 1 := ⟨2 * n - 1, by omega⟩
    have hcast : (2 * n : ℝ) = k + 1 := by exact_mod_cast hk
    rw [Maximal, chain, hk, Nat.add_sub_cancel, hcast]
    simp only [rotorLaw_E]
    have h1 : ∀ j ∈ range k, cos ((grid (k + 1) j : ℝ) - grid (k + 1) (j + 1)) = cos (π / (k + 1)) := by
      intro j hj
      have := Finset.mem_range.mp hj
      rw [grid_val (by omega), grid_val (by omega), ← cos_neg]; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl h1, grid_val (Nat.lt_succ_self k), grid_val (Nat.succ_pos k)]
    have h2 : (k : ℝ) * (π / ((k + 1 : ℕ) : ℝ)) - ((0 : ℕ) : ℝ) * (π / ((k + 1 : ℕ) : ℝ)) = π - π / (k + 1) := by
      push_cast; field_simp; ring
    rw [h2, cos_pi_sub]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

end FlatRPLaw

/-! ### Finite boundary spaces -/

section Kernel

open CorrelationBudget

variable {σ X : Type*} [Fintype σ]

/-- The crossing form of a finite kernel as a bilinear form. -/
noncomputable def kernelForm (K : σ → σ → ℝ) : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (crossForm K) (crossForm_add_left K) (fun c f g => crossForm_smul_left K c f g)
    (crossForm_add_right K) (fun c f g => crossForm_smul_right K c f g)

@[simp] lemma kernelForm_apply (K : σ → σ → ℝ) (f g : σ → ℝ) : kernelForm K f g = crossForm K f g := rfl

lemma crossForm_nonneg (K : σ → σ → ℝ) (hK : ∀ i j, 0 ≤ K i j) (f g : σ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) : 0 ≤ crossForm K f g :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hf i) (hK i j)) (hg j)

/-- A finite mirror law: coupling `K ≥ 0` symmetric and positive semidefinite, lab weights `M ≥ 0`, flat setting
frequencies. -/
noncomputable def ofKernel (K : σ → σ → ℝ) (hsym : ∀ i j, K i j = K j i) (hpsd : ∀ h : σ → ℝ, 0 ≤ crossForm K h h)
    (hK : ∀ i j, 0 ≤ K i j) (M : X → Bool → σ → ℝ) (hM : ∀ x a s, 0 ≤ M x a s) (Z : ℝ) (hZ : 0 < Z)
    (hflat : ∀ x y, crossForm K (M x true + M x false) (M y true + M y false) = Z) : FlatRPLaw X (σ → ℝ) where
  B := kernelForm K
  symm := crossForm_symm K hsym
  psd := hpsd
  M := M
  nonneg x a y b := crossForm_nonneg K hK _ _ (hM x a) (hM y b)
  Z := Z
  Z_pos := hZ
  flat := hflat

/-- **Arc theorem for a finite reflection-positive law**, in terms of the coupling and the lab weights. With
`E(x, y) = ⟨M(x,+) - M(x,-), K (M(y,+) - M(y,-))⟩ / Z`, a maximal chain over `2n` settings forces
`E(i, j) = cos((i - j) π/2n)` for every pair of them. -/
theorem kernel_arc_theorem (K : σ → σ → ℝ) (hsym : ∀ i j, K i j = K j i) (hpsd : ∀ h : σ → ℝ, 0 ≤ crossForm K h h)
    (hK : ∀ i j, 0 ≤ K i j) (M : X → Bool → σ → ℝ) (hM : ∀ x a s, 0 ≤ M x a s) (Z : ℝ) (hZ : 0 < Z)
    (hflat : ∀ x y, crossForm K (M x true + M x false) (M y true + M y false) = Z) (E : X → X → ℝ)
    (hE : ∀ x y, E x y = crossForm K (M x true - M x false) (M y true - M y false) / Z) (s : ℕ → X) (n : ℕ)
    (hn : 2 ≤ n)
    (hmax : ∑ j ∈ range (2 * n - 1), E (s j) (s (j + 1)) - E (s (2 * n - 1)) (s 0) = 2 * n * cos (π / (2 * n)))
    (i j : ℕ) (hi : i < 2 * n) (hj : j < 2 * n) : E (s i) (s j) = cos (((i : ℝ) - j) * (π / (2 * n))) := by
  have e : ∀ x y, (ofKernel K hsym hpsd hK M hM Z hZ hflat).E x y = E x y := fun x y => (hE x y).symm
  rw [← e]
  refine FlatRPLaw.arc_theorem _ s n hn ?_ i j hi hj
  simp only [FlatRPLaw.Maximal, FlatRPLaw.chain, e]
  exact hmax

/-- **A finite boundary holds finitely many self-correlated settings.** For any non-negative coupling (positive
semidefinite or not) and flat setting frequencies, settings with `E(x, x) = 1` and `E(x, y) ≠ 1` for `x ≠ y` number at
most `4 ^ (number of boundary states)`: two settings whose outcome weights have the same supports have `E(x, y) = 1`. -/
theorem card_settings_le (K : σ → σ → ℝ) (hK : ∀ i j, 0 ≤ K i j) (M : X → Bool → σ → ℝ)
    (hM : ∀ x a s, 0 ≤ M x a s) (Z : ℝ) (hZ : 0 < Z)
    (hflat : ∀ x y, crossForm K (M x true + M x false) (M y true + M y false) = Z) (E : X → X → ℝ)
    (hE : ∀ x y, E x y = crossForm K (M x true - M x false) (M y true - M y false) / Z) (T : Finset X)
    (hdiag : ∀ x ∈ T, E x x = 1) (hne : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → E x y ≠ 1) : T.card ≤ 4 ^ Fintype.card σ := by
  classical
  have hnn : ∀ x a y b, 0 ≤ crossForm K (M x a) (M y b) := fun x a y b => crossForm_nonneg K hK _ _ (hM x a) (hM y b)
  have hodd : ∀ x y, crossForm K (M x true) (M y false) + crossForm K (M x false) (M y true) = Z * (1 - E x y) / 2 := by
    intro x y
    have h1 := hflat x y
    have h2 : crossForm K (M x true - M x false) (M y true - M y false) = Z * E x y := by
      rw [hE, mul_div_cancel₀ _ hZ.ne']
    simp only [crossForm_add_left, crossForm_add_right, crossForm_sub_left, crossForm_sub_right] at h1 h2
    linarith
  -- a zero form means disjoint supports
  have hterm : ∀ x a y b, crossForm K (M x a) (M y b) = 0 → ∀ s t, M x a s * K s t * M y b t = 0 := by
    intro x a y b h s t
    have h0 : ∀ s t, 0 ≤ M x a s * K s t * M y b t := fun s t =>
      mul_nonneg (mul_nonneg (hM x a s) (hK s t)) (hM y b t)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => Finset.sum_nonneg fun t _ => h0 s t).mp h s (mem_univ s)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun t _ => h0 s t).mp h1 t (mem_univ t)
  have hself : ∀ x ∈ T, crossForm K (M x true) (M x false) = 0 ∧ crossForm K (M x false) (M x true) = 0 := by
    intro x hx
    have h := hodd x x
    rw [hdiag x hx] at h
    constructor <;> linarith [hnn x true x false, hnn x false x true]
  let supp : X → Finset σ × Finset σ := fun x => (univ.filter fun s => M x true s ≠ 0, univ.filter fun s => M x false s ≠ 0)
  have hinj : Set.InjOn supp T := by
    intro x hx y hy hxy
    by_contra hxy'
    have hs : ∀ a s, M x a s = 0 ↔ M y a s = 0 := by
      intro a s
      have h1 := congrArg (fun p => s ∈ p.1) hxy
      have h2 := congrArg (fun p => s ∈ p.2) hxy
      simp only [supp, mem_filter, mem_univ, true_and, eq_iff_iff] at h1 h2
      cases a
      · exact not_iff_not.mp h2
      · exact not_iff_not.mp h1
    have hz : ∀ a b, crossForm K (M x a) (M x b) = 0 → crossForm K (M x a) (M y b) = 0 := by
      intro a b h
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
      rcases mul_eq_zero.mp (hterm x a x b h s t) with h' | h'
      · rw [h', zero_mul]
      · rw [(hs b t).mp h', mul_zero]
    have h := hodd x y
    rw [hz _ _ (hself x hx).1, hz _ _ (hself x hx).2] at h
    refine hne x hx y hy hxy' ?_
    have : Z * (1 - E x y) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hZ.ne'
    · linarith
  calc T.card = (T.image supp).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (univ : Finset (Finset σ × Finset σ)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 4 ^ Fintype.card σ := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, ← mul_pow]; norm_num

/-- **A finite reflection-positive law has a longest maximal chain:** `2n ≤ 4 ^ (number of boundary states)`. No finite
boundary space satisfies the hypotheses of `FlatRPLaw.cosine_of_continuous`, which is why that theorem is stated for
arbitrary boundary spaces. -/
theorem maximal_chain_le_card (K : σ → σ → ℝ) (hsym : ∀ i j, K i j = K j i)
    (hpsd : ∀ h : σ → ℝ, 0 ≤ crossForm K h h) (hK : ∀ i j, 0 ≤ K i j) (M : X → Bool → σ → ℝ)
    (hM : ∀ x a s, 0 ≤ M x a s) (Z : ℝ) (hZ : 0 < Z)
    (hflat : ∀ x y, crossForm K (M x true + M x false) (M y true + M y false) = Z) (s : ℕ → X) (n : ℕ) (hn : 2 ≤ n)
    (hmax : (ofKernel K hsym hpsd hK M hM Z hZ hflat).Maximal s n) : 2 * n ≤ 4 ^ Fintype.card σ := by
  classical
  set W := ofKernel K hsym hpsd hK M hM Z hZ hflat with hW
  have hE := fun i j hi hj => W.arc_theorem s n hn hmax i j hi hj
  have hn0 : (0 : ℝ) < 2 * n := by positivity
  have hneq : ∀ i j, i < 2 * n → j < 2 * n → i ≠ j → W.E (s i) (s j) ≠ 1 := by
    have key : ∀ i j, i < j → j < 2 * n → W.E (s i) (s j) ≠ 1 := by
      intro i j hij hj h
      rw [hE i j (by omega) hj, ← cos_neg] at h
      have h1 : (0 : ℝ) < j - i := by rw [sub_pos]; exact_mod_cast hij
      have h2 : ((j : ℝ) - i) < 2 * n := by
        have : (j : ℝ) < 2 * n := by exact_mod_cast hj
        linarith [Nat.cast_nonneg (α := ℝ) i]
      have h3 : -(((i : ℝ) - j) * (π / (2 * n))) = ((j : ℝ) - i) * (π / (2 * n)) := by ring
      rw [h3] at h
      have h4 : 0 < ((j : ℝ) - i) * (π / (2 * n)) := by positivity
      have h5 : ((j : ℝ) - i) * (π / (2 * n)) < π := by
        calc _ < 2 * n * (π / (2 * n)) := mul_lt_mul_of_pos_right h2 (by positivity)
          _ = π := by field_simp
      have := (cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp h
      linarith
    intro i j hi hj hij
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i j h hj
    · rw [W.E_symm]; exact key j i h hi
  have hdiag : ∀ i, i < 2 * n → W.E (s i) (s i) = 1 := fun i hi => by rw [hE i i hi hi]; simp
  have hinj : Set.InjOn s (range (2 * n)) := by
    intro i hi j hj hij
    by_contra h
    have hi' : i < 2 * n := by simpa using hi
    have hj' : j < 2 * n := by simpa using hj
    exact hneq i j hi' hj' h (by rw [← hij]; exact hdiag i hi')
  have h := card_settings_le K hK M hM Z hZ hflat W.E (fun _ _ => rfl) ((range (2 * n)).image s)
    (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hdiag i (Finset.mem_range.mp hi))
    (by
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact hneq i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) fun h => hxy (by rw [h]))
  rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at h

end Kernel

end BellCeilings.ChainCosine
