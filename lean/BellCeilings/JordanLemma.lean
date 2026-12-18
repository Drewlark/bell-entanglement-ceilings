import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Jordan's Lemma for Pairs of Hermitian Involutions

This file proves Jordan's lemma for any pair of self-adjoint involutions `A₀, A₁` on a
finite-dimensional complex inner product space `E`, directly from Mathlib's spectral theorem
(`LinearMap.IsSymmetric.eigenvectorBasis`):

- `H := A₀ + A₁` and `K := A₀ - A₁` are self-adjoint, anti-commute (`H K + K H = 0`), and
  satisfy `H² + K² = 4 I`.
- Strong induction on `Module.finrank ℂ E` peels off either:
  - a 1D common eigenspace (`K v = 0`, or `H v = 0` via `v ± A₀ v`), or
  - a 2D invariant subspace spanned by orthonormal `(v, w)` (`w = ‖K v‖⁻¹ • K v`) in which
    `A₀ = c Z + s X` and `A₁ = c Z - s X` with `c² + s² = 1`.
- The resulting `JordanDecomp A₀ A₁` gives an explicit finite list of mutually orthogonal 1D/2D
  invariant blocks whose orthogonal projections sum to the identity and satisfy Parseval's identity.
-/

namespace BellCeilings.Jordan

open scoped BigOperators InnerProductSpace

/-- A single 1D or 2D invariant Jordan block for a pair of Hermitian involutions `(A₀, A₁)` on a
complex inner product space `E`. -/
inductive JordanBlock {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A₀ A₁ : E →ₗ[ℂ] E) where
  | dim1 (e : E) (a₀ a₁ : ℝ)
      (he : ‖e‖ = 1)
      (ha₀ : a₀ = 1 ∨ a₀ = -1) (ha₁ : a₁ = 1 ∨ a₁ = -1)
      (hA₀ : A₀ e = (a₀ : ℂ) • e) (hA₁ : A₁ e = (a₁ : ℂ) • e)
  | dim2 (e₀ e₁ : E) (c s : ℝ)
      (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : inner ℂ e₀ e₁ = 0)
      (hcs : c ^ 2 + s ^ 2 = 1)
      (hA₀_0 : A₀ e₀ = (c : ℂ) • e₀ + (s : ℂ) • e₁)
      (hA₀_1 : A₀ e₁ = (s : ℂ) • e₀ - (c : ℂ) • e₁)
      (hA₁_0 : A₁ e₀ = (c : ℂ) • e₀ - (s : ℂ) • e₁)
      (hA₁_1 : A₁ e₁ = -(s : ℂ) • e₀ - (c : ℂ) • e₁)

namespace JordanBlock

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A₀ A₁ : E →ₗ[ℂ] E}

/-- The orthogonal projection onto a Jordan block `B`. -/
noncomputable def proj (B : JordanBlock A₀ A₁) (x : E) : E :=
  match B with
  | .dim1 e _ _ _ _ _ _ _ => inner ℂ e x • e
  | .dim2 e₀ e₁ _ _ _ _ _ _ _ _ _ _ => inner ℂ e₀ x • e₀ + inner ℂ e₁ x • e₁

/-- The span subspace of a Jordan block `B`. -/
def subspace (B : JordanBlock A₀ A₁) : Submodule ℂ E :=
  match B with
  | .dim1 e _ _ _ _ _ _ _ => Submodule.span ℂ {e}
  | .dim2 e₀ e₁ _ _ _ _ _ _ _ _ _ _ => Submodule.span ℂ {e₀, e₁}

lemma proj_mem_subspace (B : JordanBlock A₀ A₁) (x : E) : B.proj x ∈ B.subspace := by
  cases B with
  | dim1 e _ _ _ _ _ _ _ =>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e))
  | dim2 e₀ e₁ _ _ _ _ _ _ _ _ _ _ =>
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

lemma sub_proj_mem_orthogonal (B : JordanBlock A₀ A₁) (x : E) :
    x - B.proj x ∈ B.subspaceᗮ := by
  rw [Submodule.mem_orthogonal]
  cases B with
  | dim1 e _ _ he _ _ _ _ =>
    intro u hu
    dsimp only [subspace] at hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    have hee : inner ℂ e e = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he]; norm_num
    simp only [proj, inner_smul_left, inner_sub_right, inner_smul_right, hee, mul_one]
    ring
  | dim2 e₀ e₁ _ _ he₀ he₁ horth _ _ _ _ _ =>
    intro u hu
    dsimp only [subspace] at hu
    rw [Submodule.mem_span_pair] at hu
    rcases hu with ⟨c₀, c₁, rfl⟩
    have h00 : inner ℂ e₀ e₀ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; norm_num
    have h11 : inner ℂ e₁ e₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁]; norm_num
    have h10 : inner ℂ e₁ e₀ = 0 := by rw [← inner_conj_symm, horth]; simp
    have hp0 : inner ℂ e₀ (x - (inner ℂ e₀ x • e₀ + inner ℂ e₁ x • e₁)) = 0 := by
      simp only [inner_sub_right, inner_add_right, inner_smul_right, h00, horth, mul_one, mul_zero,
        add_zero, sub_self]
    have hp1 : inner ℂ e₁ (x - (inner ℂ e₀ x • e₀ + inner ℂ e₁ x • e₁)) = 0 := by
      simp only [inner_sub_right, inner_add_right, inner_smul_right, h10, h11, mul_zero, mul_one,
        zero_add, sub_self]
    simp only [proj, inner_add_left, inner_smul_left, hp0, hp1, mul_zero, add_zero]

lemma proj_of_mem_orthogonal (B : JordanBlock A₀ A₁) {x : E} (hx : x ∈ B.subspaceᗮ) :
    B.proj x = 0 := by
  rw [Submodule.mem_orthogonal] at hx
  cases B with
  | dim1 e _ _ _ _ _ _ _ =>
    have h0 : inner ℂ e x = 0 := hx e (Submodule.subset_span (Set.mem_singleton e))
    simp [proj, h0]
  | dim2 e₀ e₁ _ _ _ _ _ _ _ _ _ _ =>
    have h0 : inner ℂ e₀ x = 0 := hx e₀ (Submodule.subset_span (by simp))
    have h1 : inner ℂ e₁ x = 0 := hx e₁ (Submodule.subset_span (by simp))
    simp [proj, h0, h1]

lemma proj_add (B : JordanBlock A₀ A₁) (x y : E) : B.proj (x + y) = B.proj x + B.proj y := by
  cases B with
  | dim1 e _ _ _ _ _ _ _ =>
    simp only [proj, inner_add_right, add_smul]
  | dim2 e₀ e₁ _ _ _ _ _ _ _ _ _ _ =>
    simp only [proj, inner_add_right, add_smul]; abel

lemma proj_smul (B : JordanBlock A₀ A₁) (α : ℂ) (x : E) : B.proj (α • x) = α • B.proj x := by
  cases B with
  | dim1 e _ _ _ _ _ _ _ =>
    simp only [proj, inner_smul_right, smul_smul]
  | dim2 e₀ e₁ _ _ _ _ _ _ _ _ _ _ =>
    simp only [proj, inner_smul_right, smul_add, smul_smul]

lemma subspace_invariant_A₀ (B : JordanBlock A₀ A₁) : ∀ x ∈ B.subspace, A₀ x ∈ B.subspace := by
  cases B with
  | dim1 e a₀ _ _ _ _ hA₀ _ =>
    intro x hx
    dsimp only [subspace] at hx ⊢
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨α, rfl⟩
    rw [map_smul, hA₀, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e))
  | dim2 e₀ e₁ c s _ _ _ _ hA₀_0 hA₀_1 _ _ =>
    intro x hx
    dsimp only [subspace] at hx ⊢
    rw [Submodule.mem_span_pair] at hx
    rcases hx with ⟨α, β, rfl⟩
    rw [map_add, map_smul, map_smul, hA₀_0, hA₀_1]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))

lemma subspace_invariant_A₁ (B : JordanBlock A₀ A₁) : ∀ x ∈ B.subspace, A₁ x ∈ B.subspace := by
  cases B with
  | dim1 e _ a₁ _ _ _ _ hA₁ =>
    intro x hx
    dsimp only [subspace] at hx ⊢
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨α, rfl⟩
    rw [map_smul, hA₁, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e))
  | dim2 e₀ e₁ c s _ _ _ _ _ _ hA₁_0 hA₁_1 =>
    intro x hx
    dsimp only [subspace] at hx ⊢
    rw [Submodule.mem_span_pair] at hx
    rcases hx with ⟨α, β, rfl⟩
    rw [map_add, map_smul, map_smul, hA₁_0, hA₁_1]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))

lemma finrank_subspace_pos [FiniteDimensional ℂ E] (B : JordanBlock A₀ A₁) :
    0 < Module.finrank ℂ B.subspace := by
  cases B with
  | dim1 e _ _ he _ _ _ _ =>
    have hne : e ≠ 0 := by intro h; rw [h, norm_zero] at he; norm_num at he
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨e, Submodule.subset_span (Set.mem_singleton e)⟩, fun h => hne (congrArg Subtype.val h)⟩
  | dim2 e₀ e₁ _ _ he₀ _ _ _ _ _ _ _ =>
    have hne : e₀ ≠ 0 := by intro h; rw [h, norm_zero] at he₀; norm_num at he₀
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨e₀, Submodule.subset_span (by simp)⟩, fun h => hne (congrArg Subtype.val h)⟩

/-- Lift a Jordan block from an invariant submodule `S ≤ E` back to `E`. -/
def lift {S : Submodule ℂ E}
    (hS₀ : ∀ x ∈ S, A₀ x ∈ S) (hS₁ : ∀ x ∈ S, A₁ x ∈ S)
    (B : JordanBlock (A₀.restrict hS₀) (A₁.restrict hS₁)) : JordanBlock A₀ A₁ :=
  match B with
  | .dim1 e a₀ a₁ he ha₀ ha₁ hA₀ hA₁ =>
    .dim1 (e : E) a₀ a₁ he ha₀ ha₁
      (congrArg Subtype.val hA₀) (congrArg Subtype.val hA₁)
  | .dim2 e₀ e₁ c s he₀ he₁ horth hcs hA₀_0 hA₀_1 hA₁_0 hA₁_1 =>
    .dim2 (e₀ : E) (e₁ : E) c s he₀ he₁ horth hcs
      (congrArg Subtype.val hA₀_0) (congrArg Subtype.val hA₀_1)
      (congrArg Subtype.val hA₁_0) (congrArg Subtype.val hA₁_1)

lemma lift_proj_mem {S : Submodule ℂ E}
    (hS₀ : ∀ x ∈ S, A₀ x ∈ S) (hS₁ : ∀ x ∈ S, A₁ x ∈ S)
    (B : JordanBlock (A₀.restrict hS₀) (A₁.restrict hS₁)) (x : E) :
    (B.lift hS₀ hS₁).proj x ∈ S := by
  cases B with
  | dim1 e _ _ _ _ _ _ _ => exact S.smul_mem _ e.2
  | dim2 e₀ e₁ _ _ _ _ _ _ _ _ _ _ =>
    exact S.add_mem (S.smul_mem _ e₀.2) (S.smul_mem _ e₁.2)

lemma lift_proj_apply_sub {S : Submodule ℂ E}
    (hS₀ : ∀ x ∈ S, A₀ x ∈ S) (hS₁ : ∀ x ∈ S, A₁ x ∈ S)
    (B : JordanBlock (A₀.restrict hS₀) (A₁.restrict hS₁)) (x : S) :
    (B.lift hS₀ hS₁).proj (x : E) = (B.proj x : E) := by
  cases B with
  | dim1 e _ _ _ _ _ _ _ => rfl
  | dim2 e₀ e₁ _ _ _ _ _ _ _ _ _ _ => rfl

lemma lift_proj_of_mem_orth {S : Submodule ℂ E}
    (hS₀ : ∀ x ∈ S, A₀ x ∈ S) (hS₁ : ∀ x ∈ S, A₁ x ∈ S)
    (B : JordanBlock (A₀.restrict hS₀) (A₁.restrict hS₁))
    {x : E} (hx : ∀ y ∈ S, inner ℂ y x = 0) :
    (B.lift hS₀ hS₁).proj x = 0 := by
  cases B with
  | dim1 e _ _ _ _ _ _ _ =>
    simp only [lift, proj, hx e.1 e.2, zero_smul]
  | dim2 e₀ e₁ _ _ _ _ _ _ _ _ _ _ =>
    simp only [lift, proj, hx e₀.1 e₀.2, hx e₁.1 e₁.2, zero_smul, add_zero]

end JordanBlock

/-- A complete orthogonal Jordan decomposition of a pair of Hermitian involutions `(A₀, A₁)` on `E`. -/
structure JordanDecomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A₀ A₁ : E →ₗ[ℂ] E) where
  blocks : List (JordanBlock A₀ A₁)
  complete : ∀ x : E, ∑ i : Fin blocks.length, (blocks[i]).proj x = x
  orth : ∀ i j : Fin blocks.length, i ≠ j → ∀ x y : E,
    inner ℂ ((blocks[i]).proj x) ((blocks[j]).proj y) = 0

/-- Parseval's identity for any `JordanDecomp`: `‖x‖² = ∑_α ‖P_α x‖²`. -/
theorem JordanDecomp.parseval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A₀ A₁ : E →ₗ[ℂ] E} (D : JordanDecomp A₀ A₁) (x : E) :
    ‖x‖ ^ 2 = ∑ i : Fin D.blocks.length, ‖(D.blocks[i]).proj x‖ ^ 2 := by
  have h1 : inner ℂ x x = ∑ i : Fin D.blocks.length, inner ℂ ((D.blocks[i]).proj x) ((D.blocks[i]).proj x) := by
    conv_lhs => rw [← D.complete x]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · intro j _ hji
      exact D.orth i j hji.symm x x
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hre := congrArg Complex.re h1
  rw [Complex.re_sum] at hre
  have hnorm : ∀ y : E, (inner ℂ y y).re = ‖y‖ ^ 2 := fun y => inner_self_eq_norm_sq (𝕜 := ℂ) y
  simpa only [hnorm] using hre

/-- Extract a single 1D or 2D Jordan block whenever `0 < Module.finrank ℂ E`. -/
private theorem exists_jordan_block {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (hpos : 0 < Module.finrank ℂ E)
    (A₀ A₁ : E →ₗ[ℂ] E)
    (hA₀_sym : A₀.IsSymmetric) (hA₁_sym : A₁.IsSymmetric)
    (hA₀_sq : A₀ ∘ₗ A₀ = LinearMap.id) (hA₁_sq : A₁ ∘ₗ A₁ = LinearMap.id) :
    Nonempty (JordanBlock A₀ A₁) := by
  have hA₀2 : ∀ x, A₀ (A₀ x) = x := fun x => congrFun (congrArg DFunLike.coe hA₀_sq) x
  have hA₁2 : ∀ x, A₁ (A₁ x) = x := fun x => congrFun (congrArg DFunLike.coe hA₁_sq) x
  set H : E →ₗ[ℂ] E := A₀ + A₁
  set K : E →ₗ[ℂ] E := A₀ - A₁
  have hH_sym : H.IsSymmetric := hA₀_sym.add hA₁_sym
  have hK_sym : K.IsSymmetric := hA₀_sym.sub hA₁_sym
  have hHK : ∀ x, H (K x) = -(K (H x)) := by
    intro x
    simp only [H, K, LinearMap.add_apply, LinearMap.sub_apply, map_sub, map_add, hA₀2, hA₁2]
    abel
  have hH2K2 : ∀ x, H (H x) + K (K x) = (4 : ℂ) • x := by
    intro x
    simp only [H, K, LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub, hA₀2, hA₁2]
    rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]
    simp only [add_smul, one_smul]
    abel
  -- Grab one unit eigenvector v of H with real eigenvalue lam.
  let b := hH_sym.eigenvectorBasis (rfl : Module.finrank ℂ E = Module.finrank ℂ E)
  let i₀ : Fin (Module.finrank ℂ E) := ⟨0, hpos⟩
  let v : E := b i₀
  let lam : ℝ := hH_sym.eigenvalues rfl i₀
  have hv_norm : ‖v‖ = 1 := b.orthonormal.1 i₀
  have hHv : H v = (lam : ℂ) • v := hH_sym.apply_eigenvectorBasis rfl i₀
  have hKKv : K (K v) = ((4 - lam ^ 2 : ℝ) : ℂ) • v := by
    have h1 := hH2K2 v
    have hHHv : H (H v) = ((lam ^ 2 : ℝ) : ℂ) • v := by
      rw [hHv, map_smul, hHv, smul_smul]; push_cast; rw [sq]
    rw [hHHv] at h1
    have h2 : K (K v) = (4 : ℂ) • v - ((lam ^ 2 : ℝ) : ℂ) • v := eq_sub_of_add_eq' h1
    rw [h2, ← sub_smul]; push_cast; rfl
  have hKv_norm_sq : ‖K v‖ ^ 2 = 4 - lam ^ 2 := by
    have h1 : inner ℂ (K v) (K v) = inner ℂ v (K (K v)) := hK_sym v (K v)
    rw [hKKv, inner_smul_right] at h1
    have hv1 : inner ℂ v v = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hv_norm]; norm_num
    rw [hv1, mul_one] at h1
    have hre := congrArg Complex.re h1
    rw [show (inner ℂ (K v) (K v)).re = ‖K v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) (K v)] at hre
    simpa only [Complex.ofReal_re] using hre
  by_cases hKv0 : K v = 0
  · -- Case 1: K v = 0 => A₀ v = A₁ v = (lam / 2) v with lam / 2 ∈ {1, -1}.
    have hlam2 : lam ^ 2 = 4 := by
      rw [hKv0, norm_zero, zero_pow (by norm_num)] at hKv_norm_sq; linarith
    set a : ℝ := lam / 2
    have ha : a = 1 ∨ a = -1 := by
      have ha2 : (a - 1) * (a + 1) = 0 := by dsimp [a]; linarith
      rcases mul_eq_zero.mp ha2 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hA₀v : A₀ v = (a : ℂ) • v := by
      have hsum : H v + K v = (2 : ℂ) • A₀ v := by
        simp only [H, K, LinearMap.add_apply, LinearMap.sub_apply]
        rw [two_smul]; abel
      rw [hHv, hKv0, add_zero] at hsum
      have hinv := congrArg (fun z : E => ((2 : ℂ)⁻¹) • z) hsum
      simp only [smul_smul] at hinv
      have h2inv : (2 : ℂ)⁻¹ * 2 = 1 := by norm_num
      rw [h2inv, one_smul] at hinv
      rw [← hinv]; congr 1; dsimp [a]; push_cast; ring
    have hA₁v : A₁ v = (a : ℂ) • v := by
      have hsub : A₀ v - A₁ v = 0 := hKv0
      rw [← sub_eq_zero.mp hsub, hA₀v]
    exact ⟨.dim1 v a a hv_norm ha ha hA₀v hA₁v⟩
  · by_cases hlam0 : lam = 0
    · -- Case 2: H v = 0 => A₁ v = -A₀ v and H (A₀ v) = 0; take nonzero u₊ = v + A₀ v or u₋ = v - A₀ v.
      have hHv0 : H v = 0 := by rw [hHv, hlam0]; simp
      have hA₁v : A₁ v = -A₀ v := eq_neg_of_add_eq_zero_right hHv0
      have hHA₀v : H (A₀ v) = 0 := by
        have hKv2 : K v = (2 : ℂ) • A₀ v := by
          simp only [K, LinearMap.sub_apply, hA₁v, sub_neg_eq_add, two_smul]
        have h1 : (2 : ℂ) • H (A₀ v) = 0 := by
          rw [← map_smul, ← hKv2, hHK, hHv0, map_zero, neg_zero]
        exact (smul_eq_zero.mp h1).resolve_left (by norm_num)
      have hA₁A₀v : A₁ (A₀ v) = -v := by
        have h1 : A₀ (A₀ v) + A₁ (A₀ v) = 0 := hHA₀v
        rw [hA₀2] at h1
        exact eq_neg_of_add_eq_zero_right h1
      set uPos := v + A₀ v
      set uNeg := v - A₀ v
      by_cases huPos : uPos ≠ 0
      · have hn_pos : 0 < ‖uPos‖ := norm_pos_iff.mpr huPos
        set e := ((‖uPos‖ : ℂ)⁻¹) • uPos
        have he : ‖e‖ = 1 := by
          dsimp [e]; rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hn_pos)]
          exact inv_mul_cancel₀ (ne_of_gt hn_pos)
        have hA₀e : A₀ e = ((1 : ℝ) : ℂ) • e := by
          dsimp [e, uPos]; rw [map_smul, map_add, hA₀2, add_comm]; simp
        have hA₁e : A₁ e = ((-1 : ℝ) : ℂ) • e := by
          dsimp [e, uPos]; rw [map_smul, map_add, hA₁v, hA₁A₀v]; simp [add_comm]
        exact ⟨.dim1 e 1 (-1) he (Or.inl rfl) (Or.inr rfl) hA₀e hA₁e⟩
      · push Not at huPos
        have huNeg : uNeg ≠ 0 := by
          intro h
          have h2v : uPos + uNeg = (2 : ℂ) • v := by dsimp [uPos, uNeg]; rw [two_smul]; abel
          rw [huPos, h, add_zero] at h2v
          have hv0 : v = 0 := (smul_eq_zero.mp h2v.symm).resolve_left (by norm_num)
          rw [hv0, norm_zero] at hv_norm; norm_num at hv_norm
        have hn_pos : 0 < ‖uNeg‖ := norm_pos_iff.mpr huNeg
        set e := ((‖uNeg‖ : ℂ)⁻¹) • uNeg
        have he : ‖e‖ = 1 := by
          dsimp [e]; rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hn_pos)]
          exact inv_mul_cancel₀ (ne_of_gt hn_pos)
        have hA₀e : A₀ e = ((-1 : ℝ) : ℂ) • e := by
          dsimp [e, uNeg]; rw [map_smul, map_sub, hA₀2]; simp [sub_eq_add_neg, add_comm]
        have hA₁e : A₁ e = ((1 : ℝ) : ℂ) • e := by
          dsimp [e, uNeg]; rw [map_smul, map_sub, hA₁v, hA₁A₀v]; simp [sub_eq_add_neg, add_comm]
        exact ⟨.dim1 e (-1) 1 he (Or.inr rfl) (Or.inl rfl) hA₀e hA₁e⟩
    · -- Case 3: K v ≠ 0 and lam ≠ 0 => 2D invariant block (v, w) with w = ‖K v‖⁻¹ • K v.
      set r : ℝ := ‖K v‖
      have hr_pos : 0 < r := norm_pos_iff.mpr hKv0
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
      set w : E := ((r : ℂ)⁻¹) • K v
      have hw_norm : ‖w‖ = 1 := by
        dsimp [w]; rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
        exact inv_mul_cancel₀ (ne_of_gt hr_pos)
      have hHw : H w = (-(lam : ℂ)) • w := by
        dsimp [w]
        rw [map_smul, hHK, hHv, map_smul, smul_neg, smul_smul, ← neg_smul, smul_smul]
        congr 1; ring
      have horth : inner ℂ v w = 0 := by
        have h1 : inner ℂ (H v) w = inner ℂ v (H w) := hH_sym v w
        have hL : inner ℂ (H v) w = (lam : ℂ) * inner ℂ v w := by
          rw [hHv, inner_smul_left, Complex.conj_ofReal]
        have hR : inner ℂ v (H w) = -(lam : ℂ) * inner ℂ v w := by
          rw [hHw, inner_smul_right]
        rw [hL, hR] at h1
        have h2 : ((2 * lam : ℝ) : ℂ) * inner ℂ v w = 0 := by
          push_cast; linear_combination h1
        have h2lam : ((2 * lam : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by intro h; apply hlam0; linarith)
        exact (mul_eq_zero.mp h2).resolve_left h2lam
      have hKv_eq : K v = (r : ℂ) • w := by
        change K v = (r : ℂ) • ((r : ℂ)⁻¹ • K v)
        rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
      have hKw_eq : K w = (r : ℂ) • v := by
        dsimp [w]; rw [map_smul, hKKv, smul_smul]
        have hr2C : ((4 - lam ^ 2 : ℝ) : ℂ) = (r : ℂ) ^ 2 := by exact_mod_cast hKv_norm_sq.symm
        rw [hr2C]
        have : (r : ℂ)⁻¹ * (r : ℂ) ^ 2 = (r : ℂ) := by field_simp [hr_ne]
        rw [this]
        rfl
      set c : ℝ := lam / 2
      set s : ℝ := r / 2
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        dsimp [c, s]; linarith [hKv_norm_sq]
      have hA₀_def : ∀ x, A₀ x = ((2 : ℂ)⁻¹) • (H x + K x) := fun x => by
        simp only [H, K, LinearMap.add_apply, LinearMap.sub_apply]
        have hsum : (A₀ x + A₁ x) + (A₀ x - A₁ x) = (2 : ℂ) • A₀ x := by rw [two_smul]; abel
        rw [hsum, smul_smul]; norm_num
      have hA₁_def : ∀ x, A₁ x = ((2 : ℂ)⁻¹) • (H x - K x) := fun x => by
        simp only [H, K, LinearMap.add_apply, LinearMap.sub_apply]
        have hsub : (A₀ x + A₁ x) - (A₀ x - A₁ x) = (2 : ℂ) • A₁ x := by rw [two_smul]; abel
        rw [hsub, smul_smul]; norm_num
      have hc_eq : (2 : ℂ)⁻¹ * (lam : ℂ) = (c : ℂ) := by dsimp [c]; push_cast; ring
      have hmc_eq : (2 : ℂ)⁻¹ * (-(lam : ℂ)) = -(c : ℂ) := by dsimp [c]; push_cast; ring
      have hs_eq : (2 : ℂ)⁻¹ * (r : ℂ) = (s : ℂ) := by dsimp [s]; push_cast; ring
      have hA₀_0 : A₀ v = (c : ℂ) • v + (s : ℂ) • w := by
        rw [hA₀_def, hHv, hKv_eq, smul_add, smul_smul, smul_smul, hc_eq, hs_eq]
      have hA₀_1 : A₀ w = (s : ℂ) • v - (c : ℂ) • w := by
        rw [hA₀_def, hHw, hKw_eq, smul_add]
        have t1 : (2 : ℂ)⁻¹ • (-(lam : ℂ)) • w = -((c : ℂ) • w) := by rw [smul_smul, hmc_eq, neg_smul]
        have t2 : (2 : ℂ)⁻¹ • (r : ℂ) • v = (s : ℂ) • v := by rw [smul_smul, hs_eq]
        rw [t1, t2]; abel
      have hA₁_0 : A₁ v = (c : ℂ) • v - (s : ℂ) • w := by
        rw [hA₁_def, hHv, hKv_eq, smul_sub, smul_smul, smul_smul, hc_eq, hs_eq]
      have hA₁_1 : A₁ w = -(s : ℂ) • v - (c : ℂ) • w := by
        rw [hA₁_def, hHw, hKw_eq, smul_sub]
        have t1 : (2 : ℂ)⁻¹ • (-(lam : ℂ)) • w = -((c : ℂ) • w) := by rw [smul_smul, hmc_eq, neg_smul]
        have t2 : (2 : ℂ)⁻¹ • (r : ℂ) • v = (s : ℂ) • v := by rw [smul_smul, hs_eq]
        rw [t1, t2, neg_smul]; abel
      exact ⟨.dim2 v w c s hv_norm hw_norm horth hcs hA₀_0 hA₀_1 hA₁_0 hA₁_1⟩

/-- **Jordan's Lemma for Pairs of Hermitian Involutions:**
Every pair of self-adjoint involutions `A₀, A₁` on a finite-dimensional complex inner product space
`E` admits a complete orthogonal decomposition into 1D and 2D invariant Jordan blocks. -/
theorem jordan_lemma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (A₀ A₁ : E →ₗ[ℂ] E)
    (hA₀_sym : A₀.IsSymmetric) (hA₁_sym : A₁.IsSymmetric)
    (hA₀_sq : A₀ ∘ₗ A₀ = LinearMap.id) (hA₁_sq : A₁ ∘ₗ A₁ = LinearMap.id) :
    Nonempty (JordanDecomp A₀ A₁) := by
  -- Strong induction on n = Module.finrank ℂ E.
  suffices ∀ n : ℕ, ∀ (F : Type _) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [FiniteDimensional ℂ F], Module.finrank ℂ F = n →
      ∀ (B₀ B₁ : F →ₗ[ℂ] F), B₀.IsSymmetric → B₁.IsSymmetric →
      B₀ ∘ₗ B₀ = LinearMap.id → B₁ ∘ₗ B₁ = LinearMap.id →
      Nonempty (JordanDecomp B₀ B₁) by
    exact this (Module.finrank ℂ E) E rfl A₀ A₁ hA₀_sym hA₁_sym hA₀_sq hA₁_sq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F _ _ _ hfin B₀ B₁ hB₀_sym hB₁_sym hB₀_sq hB₁_sq
    by_cases hn0 : n = 0
    · -- Zero-dimensional space: empty block list.
      have hsub : Subsingleton F := Module.finrank_zero_iff.mp (hfin.trans hn0)
      exact ⟨⟨[], fun x => Subsingleton.elim _ _, fun i => Fin.elim0 i⟩⟩
    · have hpos : 0 < Module.finrank ℂ F := by omega
      obtain ⟨blk⟩ := exists_jordan_block hpos B₀ B₁ hB₀_sym hB₁_sym hB₀_sq hB₁_sq
      set S : Submodule ℂ F := blk.subspaceᗮ
      -- S is invariant under B₀ and B₁ because blk.subspace is invariant and B₀, B₁ are symmetric.
      have hS₀ : ∀ x ∈ S, B₀ x ∈ S := by
        intro x hx
        rw [Submodule.mem_orthogonal] at hx ⊢
        intro u hu
        rw [← hB₀_sym u x]
        exact hx (B₀ u) (blk.subspace_invariant_A₀ u hu)
      have hS₁ : ∀ x ∈ S, B₁ x ∈ S := by
        intro x hx
        rw [Submodule.mem_orthogonal] at hx ⊢
        intro u hu
        rw [← hB₁_sym u x]
        exact hx (B₁ u) (blk.subspace_invariant_A₁ u hu)
      have hS₀_sym : (B₀.restrict hS₀).IsSymmetric := fun x y => hB₀_sym x.1 y.1
      have hS₁_sym : (B₁.restrict hS₁).IsSymmetric := fun x y => hB₁_sym x.1 y.1
      have hS₀_sq : (B₀.restrict hS₀) ∘ₗ (B₀.restrict hS₀) = LinearMap.id := by
        ext x; exact congrFun (congrArg DFunLike.coe hB₀_sq) x.1
      have hS₁_sq : (B₁.restrict hS₁) ∘ₗ (B₁.restrict hS₁) = LinearMap.id := by
        ext x; exact congrFun (congrArg DFunLike.coe hB₁_sq) x.1
      have hdim_lt : Module.finrank ℂ S < n := by
        have hadd := Submodule.finrank_add_finrank_orthogonal blk.subspace
        have hblk_pos := blk.finrank_subspace_pos
        dsimp [S]; omega
      obtain ⟨D_sub⟩ := ih (Module.finrank ℂ S) hdim_lt S rfl
        (B₀.restrict hS₀) (B₁.restrict hS₁) hS₀_sym hS₁_sym hS₀_sq hS₁_sq
      let lifted : List (JordanBlock B₀ B₁) := D_sub.blocks.map (JordanBlock.lift hS₀ hS₁)
      refine ⟨⟨blk :: lifted, ?_, ?_⟩⟩
      · intro x
        change ∑ i : Fin (lifted.length + 1), ((blk :: lifted)[i.val]).proj x = x
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
        set y : F := x - blk.proj x
        have hyS : y ∈ S := blk.sub_proj_mem_orthogonal x
        have hx_split : x = blk.proj x + y := by dsimp [y]; abel
        have htail : ∑ i : Fin lifted.length, (lifted[i.val]).proj x = y := by
          have hlen : lifted.length = D_sub.blocks.length := List.length_map _
          have hterm : ∀ i : Fin lifted.length,
              (lifted[i.val]).proj x =
                ((D_sub.blocks[i.val]'(by omega)).proj ⟨y, hyS⟩ : F) := by
            intro i
            have hget : lifted[i.val] = (D_sub.blocks[i.val]'(by omega)).lift hS₀ hS₁ :=
              List.getElem_map _
            rw [hget, hx_split, JordanBlock.proj_add]
            have h0 : ((D_sub.blocks[i.val]'(by omega)).lift hS₀ hS₁).proj (blk.proj x) = 0 := by
              refine JordanBlock.lift_proj_of_mem_orth hS₀ hS₁ _ fun z hz => ?_
              rw [Submodule.mem_orthogonal] at hz
              have hsym := hz (blk.proj x) (blk.proj_mem_subspace x)
              rw [← inner_conj_symm, hsym]; simp
            rw [h0, zero_add]
            exact JordanBlock.lift_proj_apply_sub hS₀ hS₁ _ ⟨y, hyS⟩
          simp_rw [hterm]
          have heq := congrArg S.subtype (D_sub.complete ⟨y, hyS⟩)
          rw [map_sum] at heq
          refine Eq.trans ?_ heq
          exact Finset.sum_equiv (finCongr hlen) (fun _ => by simp) (fun _ _ => rfl)
        rw [htail]
        dsimp [y]; abel
      · intro i j hij x y
        change inner ℂ (((blk :: lifted)[i.val]).proj x) (((blk :: lifted)[j.val]).proj y) = 0
        have hi_lt : i.val < lifted.length + 1 := i.isLt
        have hj_lt : j.val < lifted.length + 1 := j.isLt
        rcases i with ⟨iv, hiv⟩
        rcases j with ⟨jv, hjv⟩
        have hne_val : iv ≠ jv := fun h => hij (Fin.ext h)
        rcases iv with _ | iv'
        · rcases jv with _ | jv'
          · exact absurd rfl hne_val
          · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have hget : lifted[jv'] = (D_sub.blocks[jv']'(by simp [lifted] at hjv; omega)).lift hS₀ hS₁ :=
              List.getElem_map _
            rw [hget]
            have hmemS : ((D_sub.blocks[jv']'(by simp [lifted] at hjv; omega)).lift hS₀ hS₁).proj y ∈ S :=
              JordanBlock.lift_proj_mem hS₀ hS₁ _ y
            rw [Submodule.mem_orthogonal] at hmemS
            exact hmemS (blk.proj x) (blk.proj_mem_subspace x)
        · rcases jv with _ | jv'
          · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have hget : lifted[iv'] = (D_sub.blocks[iv']'(by simp [lifted] at hiv; omega)).lift hS₀ hS₁ :=
              List.getElem_map _
            rw [hget]
            have hmemS : ((D_sub.blocks[iv']'(by simp [lifted] at hiv; omega)).lift hS₀ hS₁).proj x ∈ S :=
              JordanBlock.lift_proj_mem hS₀ hS₁ _ x
            rw [Submodule.mem_orthogonal] at hmemS
            rw [← inner_conj_symm, hmemS (blk.proj y) (blk.proj_mem_subspace y)]; simp
          · simp only [List.getElem_cons_succ]
            have hi' : iv' < D_sub.blocks.length := by simp [lifted] at hiv; omega
            have hj' : jv' < D_sub.blocks.length := by simp [lifted] at hjv; omega
            have hi_get : lifted[iv'] = (D_sub.blocks[iv']'hi').lift hS₀ hS₁ := List.getElem_map _
            have hj_get : lifted[jv'] = (D_sub.blocks[jv']'hj').lift hS₀ hS₁ := List.getElem_map _
            rw [hi_get, hj_get]
            set xS : F := x - blk.proj x
            set yS : F := y - blk.proj y
            have hxS : xS ∈ S := blk.sub_proj_mem_orthogonal x
            have hyS : yS ∈ S := blk.sub_proj_mem_orthogonal y
            have hx_eq : ((D_sub.blocks[iv']'hi').lift hS₀ hS₁).proj x =
                ((D_sub.blocks[iv']'hi').proj ⟨xS, hxS⟩ : F) := by
              rw [show x = blk.proj x + xS by dsimp [xS]; abel, JordanBlock.proj_add]
              have h0 : ((D_sub.blocks[iv']'hi').lift hS₀ hS₁).proj (blk.proj x) = 0 := by
                refine JordanBlock.lift_proj_of_mem_orth hS₀ hS₁ _ fun z hz => ?_
                rw [Submodule.mem_orthogonal] at hz
                rw [← inner_conj_symm, hz (blk.proj x) (blk.proj_mem_subspace x)]; simp
              rw [h0, zero_add]
              exact JordanBlock.lift_proj_apply_sub hS₀ hS₁ _ ⟨xS, hxS⟩
            have hy_eq : ((D_sub.blocks[jv']'hj').lift hS₀ hS₁).proj y =
                ((D_sub.blocks[jv']'hj').proj ⟨yS, hyS⟩ : F) := by
              rw [show y = blk.proj y + yS by dsimp [yS]; abel, JordanBlock.proj_add]
              have h0 : ((D_sub.blocks[jv']'hj').lift hS₀ hS₁).proj (blk.proj y) = 0 := by
                refine JordanBlock.lift_proj_of_mem_orth hS₀ hS₁ _ fun z hz => ?_
                rw [Submodule.mem_orthogonal] at hz
                rw [← inner_conj_symm, hz (blk.proj y) (blk.proj_mem_subspace y)]; simp
              rw [h0, zero_add]
              exact JordanBlock.lift_proj_apply_sub hS₀ hS₁ _ ⟨yS, hyS⟩
            rw [hx_eq, hy_eq]
            have hidx_ne : (⟨iv', hi'⟩ : Fin D_sub.blocks.length) ≠ ⟨jv', hj'⟩ := by
              intro h; apply hne_val; exact congrArg (· + 1) (congrArg Fin.val h)
            exact D_sub.orth ⟨iv', hi'⟩ ⟨jv', hj'⟩ hidx_ne ⟨xS, hxS⟩ ⟨yS, hyS⟩

end BellCeilings.Jordan
