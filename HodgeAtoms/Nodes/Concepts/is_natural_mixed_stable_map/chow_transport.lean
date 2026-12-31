module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transfer a flat map with bijective Chow pullback along an equivalence
of its source over the target. -/
theorem rationalChowFlatPullback_bijective_transport
    {K : Type u} [Field K] {U W X : StackOver (Spec (CommRingCat.of K))}
    (hU : IsSeparatedDMFiniteType U) (hX : IsSeparatedDMFiniteType X)
    (p : StackOver.Hom U X) (q : StackOver.Hom W X)
    (r : ℕ) (hp : IsFlatMorphismDMStacks p.left)
    (dp : IsPureRelativeDimensionDMStacks p.left r)
    (bij : ∀ k, Function.Bijective (rationalChowFlatPullback hU hX p hp r dp k))
    (e : StackOver.Hom U W) (he : e.left.IsFiberwiseEquiv)
    (i : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := U.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (e.left.vcomp q.left) p.left) :
    ∃ (hW : IsSeparatedDMFiniteType W) (hq : IsFlatMorphismDMStacks q.left)
      (dq : IsPureRelativeDimensionDMStacks q.left r),
      ∀ k, Function.Bijective (rationalChowFlatPullback hW hX q hq r dq k) := by
  let j : StackOver.Hom X X := Over.homMk (𝟙 X.X) (Category.id_comp _)
  have hj : j.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T =>
      (show (𝟭 (X.X.toSchPseudofunctor.obj ⟨Opposite.op T⟩)).IsEquivalence from inferInstance)
  let w := i ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) p.left).symm
  obtain ⟨hW, -, transfer⟩ := flat_pure_of_equiv q p e.left he j hj w.hom.as
    (fun T => ⟨w.inv.as.app T, congrArg (fun x => x.as.app T) w.hom_inv_id,
      congrArg (fun x => x.as.app T) w.inv_hom_id⟩) hU hX
  obtain ⟨hq, dq⟩ := transfer r hp dp
  refine ⟨hW, hq, dq, fun k => ?_⟩
  have proper := (equiv_isProper_flat_pureDimensionZero hU hW e he).1
  have eq : ⇑(rationalChowFlatPullback hW hX q hq r dq k) =
      (chowProperPushforward K (k + (r : ℤ)) hU hW e proper) ∘
        (rationalChowFlatPullback hU hX p hp r dp k) :=
    funext (rationalChowFlatPullback_eq_pushforward_of_equiv hU hW hX e he proper
      q p ⟨i⟩ hq hp r dq dp k)
  rw [eq]
  exact (chowProperPushforward_bijective_of_fiberwiseEquiv hU hW e he _).comp (bij k)

end HodgeAtoms.Stack
