module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.block_restriction
public import Mathlib.Data.Matrix.Basic

@[expose] public section

namespace HodgeAtoms

/-- The Hodge block of an equivariant Jacobian is invertible: let `F = (A, (B_j)_j)` be a bijective
`L`-linear map `L^J → L^(J_X) × (L^(J_Z))^m` that intertwines every triple `(M, M_X, M_Z)` of a family
`G` (`A M = M_X A`, `B_j M = M_Z B_j`); assume each selected column of `M`, `M_X`, `M_Z` at `S`, `S_X`,
`S_Z` equals the standard basis vector at that column's own index, and that the vectors fixed by all
`M` (by all `(M_X, M_Z)`) are supported on `S`
(on `S_X`, `S_Z`). Then the block of `F` on `S → (S_X, S_Z)` is bijective. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.jacobian_block"]
theorem hodge_jacobian_block {L : Type*} [CommRing L] [Algebra ℂ L] {J JX JZ : Type}
    [Fintype J] [Fintype JX] [Fintype JZ] [DecidableEq J] [DecidableEq JX] [DecidableEq JZ]
    {m : ℕ} (A : JX → J → L) (B : Fin m → JZ → J → L)
    (S : Finset J) (SX : Finset JX) (SZ : Finset JZ)
    (G : Set (Matrix J J ℂ × Matrix JX JX ℂ × Matrix JZ JZ ℂ))
    (hbij : Function.Bijective (fun v : J → L =>
      ((fun i => ∑ α, A i α * v α, fun j l => ∑ α, B j l α * v α) :
        (JX → L) × (Fin m → JZ → L))))
    (hintX : ∀ g ∈ G, ∀ i α, ∑ β, g.1 β α • A i β = ∑ k, g.2.1 i k • A k α)
    (hintZ : ∀ g ∈ G, ∀ j l α, ∑ β, g.1 β α • B j l β = ∑ k, g.2.2 l k • B j k α)
    (hcol : ∀ g ∈ G, (∀ α ∈ S, ∀ β, g.1 β α = if β = α then 1 else 0) ∧
      (∀ i ∈ SX, ∀ k, g.2.1 k i = if k = i then 1 else 0) ∧
      ∀ l ∈ SZ, ∀ k, g.2.2 k l = if k = l then 1 else 0)
    (hfixed : ∀ (v : JX → L) (w : Fin m → JZ → L),
      (∀ g ∈ G, (∀ i, ∑ k, g.2.1 i k • v k = v i) ∧ ∀ j l, ∑ k, g.2.2 l k • w j k = w j l) →
      (∀ i ∉ SX, v i = 0) ∧ ∀ j, ∀ l ∉ SZ, w j l = 0)
    (hsrc : ∀ v : J → L, (∀ g ∈ G, ∀ β, ∑ α, g.1 β α • v α = v β) → ∀ β ∉ S, v β = 0) :
    Function.Bijective (fun v : S → L =>
      ((fun i : SX => ∑ α : S, A i α * v α, fun j (l : SZ) => ∑ α : S, B j l α * v α) :
        (SX → L) × (Fin m → SZ → L))) := by
  classical
  -- a matrix whose selected columns at a support set equal the standard basis vectors at their own indices fixes vectors supported there
  have hunit : ∀ {I : Type} [Fintype I] [DecidableEq I] (N : Matrix I I ℂ) (T : Finset I)
      (u : I → L), (∀ α ∈ T, ∀ β, N β α = if β = α then 1 else 0) → (∀ α ∉ T, u α = 0) →
      ∀ β, ∑ α, N β α • u α = u β := by
    intro I _ _ N T u hN hu β
    rw [Finset.sum_eq_single β]
    · by_cases hβ : β ∈ T
      · rw [hN β hβ β, if_pos rfl, one_smul]
      · rw [hu β hβ, smul_zero]
    · intro α _ hαβ
      by_cases hα : α ∈ T
      · rw [hN α hα β, if_neg (Ne.symm hαβ), zero_smul]
      · rw [hu α hα, smul_zero]
    · simp
  -- `F (M v) = (M_X, M_Z) (F v)`
  have hF : ∀ (N : Matrix J J ℂ) {I : Type} [Fintype I] (N' : Matrix I I ℂ) (C : I → J → L),
      (∀ i α, ∑ β, N β α • C i β = ∑ k, N' i k • C k α) → ∀ (v : J → L) i,
      ∑ β, C i β * ∑ α, N β α • v α = ∑ k, N' i k • ∑ α, C k α * v α := by
    intro N I _ N' C hC v i
    calc ∑ β, C i β * ∑ α, N β α • v α = ∑ α, (∑ β, N β α • C i β) * v α := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          rw [mul_smul_comm, smul_mul_assoc]
      _ = ∑ α, (∑ k, N' i k • C k α) * v α := by simp only [hC]
      _ = ∑ k, N' i k • ∑ α, C k α * v α := by
          simp only [Finset.smul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun α _ => ?_
          rw [smul_mul_assoc]
  have hFX : ∀ g ∈ G, ∀ (v : J → L) i,
      ∑ β, A i β * ∑ α, g.1 β α • v α = ∑ k, g.2.1 i k • ∑ α, A k α * v α :=
    fun g hg => hF g.1 g.2.1 A (hintX g hg)
  have hFZ : ∀ g ∈ G, ∀ (v : J → L) j l,
      ∑ β, B j l β * ∑ α, g.1 β α • v α = ∑ k, g.2.2 l k • ∑ α, B j k α * v α :=
    fun g hg v j => hF g.1 g.2.2 (B j) (hintZ g hg j) v
  refine block_restriction_bijective A B S SX SZ hbij ?_ ?_
  · intro v hv
    refine hfixed _ _ fun g hg => ⟨fun i => ?_, fun j l => ?_⟩
    · rw [← hFX g hg v i]
      exact Finset.sum_congr rfl fun β _ => by rw [hunit g.1 S v (hcol g hg).1 hv β]
    · rw [← hFZ g hg v j l]
      exact Finset.sum_congr rfl fun β _ => by rw [hunit g.1 S v (hcol g hg).1 hv β]
  · intro v hX hZ
    refine hsrc v fun g hg => ?_
    have hMv : (fun β => ∑ α, g.1 β α • v α) = v := by
      apply hbij.1
      simp only [Prod.mk.injEq]
      refine ⟨funext fun i => ?_, funext fun j => funext fun l => ?_⟩
      · rw [hFX g hg v i]
        exact hunit g.2.1 SX (fun k => ∑ α, A k α * v α) (hcol g hg).2.1 hX i
      · rw [hFZ g hg v j l]
        exact hunit g.2.2 SZ (fun k => ∑ α, B j k α * v α) (hcol g hg).2.2 (hZ j) l
    exact fun β => congrFun hMv β

end HodgeAtoms
