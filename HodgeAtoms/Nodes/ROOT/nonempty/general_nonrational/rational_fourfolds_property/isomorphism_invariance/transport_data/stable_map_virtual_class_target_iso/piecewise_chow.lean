module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.chow_equiv_square

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- The sum of the proper images in each degree is preserved by pullback
along an equivalence whenever the individual classes are preserved. -/
theorem piecewiseChowPullback
    {K : Type u} [Field K] {M M' : StackOver (Spec (CommRingCat.of K))}
    (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
    (g : StackOver.Hom M' M) (hg : g.left.IsFiberwiseEquiv)
    (fg : IsFlatMorphismDMStacks g.left) (dg : IsPureRelativeDimensionDMStacks g.left 0)
    {ι : Type v} [Fintype ι] (X X' : ι → StackOver (Spec (CommRingCat.of K)))
    (hX : ∀ i, IsSeparatedDMFiniteType (X i)) (hX' : ∀ i, IsSeparatedDMFiniteType (X' i))
    (j : ∀ i, StackOver.Hom (X i) M) (j' : ∀ i, StackOver.Hom (X' i) M')
    (hj : ∀ i, IsProperMorphismDMStacks (hX i) hM (j i))
    (hj' : ∀ i, IsProperMorphismDMStacks (hX' i) hM' (j' i))
    (r : ∀ i, StackOver.Hom (X' i) (X i))
    (hr : ∀ i, (r i).left.IsFiberwiseEquiv)
    (fr : ∀ i, IsFlatMorphismDMStacks (r i).left)
    (dr : ∀ i, IsPureRelativeDimensionDMStacks (r i).left 0)
    (e : ∀ i, Nonempty (((r i).left ≫ (j i).left :
      (X' i).X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor) ≅ (j' i).left ≫ g.left))
    (d : ι → ℤ) (α : ∀ i, rationalChowGroup (X i).X (d i))
    (β : ∀ i, rationalChowGroup (X' i).X (d i))
    (heq : ∀ i, rationalChowReindex (X := (X' i).X) (Int.add_zero (d i))
      (rationalChowFlatPullback (hX' i) (hX i) (r i) (fr i) 0 (dr i) (d i) (α i)) = β i)
    (k : ℤ) :
    rationalChowReindex (X := M'.X) (Int.add_zero k)
      (rationalChowFlatPullback hM' hM g fg 0 dg k
        (∑ i, chowProperPushforward K k (hX i) hM (j i) (hj i)
          (if hk : d i = k then cast (congrArg (rationalChowGroup (X i).X) hk) (α i) else 0))) =
      ∑ i, chowProperPushforward K k (hX' i) hM' (j' i) (hj' i)
        (if hk : d i = k then cast (congrArg (rationalChowGroup (X' i).X) hk) (β i) else 0) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hk : d i = k
  · subst k
    obtain ⟨t⟩ := e i
    simp only [↓reduceDIte, cast_eq]
    exact (chowPullback_pushforward_equiv_square (hX i) hM (hX' i) hM' (j i) (j' i)
      (r i) g t (hj i) (hj' i) (hr i) hg (fr i) (dr i) fg dg (d i) (α i)).trans
        (congrArg (chowProperPushforward K (d i) (hX' i) hM' (j' i) (hj' i)) (heq i))
  · simp only [hk, ↓reduceDIte, map_zero]

end HodgeAtoms.Stack
