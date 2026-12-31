module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_public.stackActionQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_descent
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_cocone
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction

/-! # Change-of-group maps of action quotients

For an action of `G` on a stack `X`, the slice presentation of the quotient `[X/G]` is a stack,
and a cocone from the action to the trivial action on this stack descends to a map from the
quotient by any homomorphism `ρ : H ⟶ G` to `[X/G]`. -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The map `[X/H] ⟶ [X/G]` induced by a cocone from the action of `G` on `X` to the
trivial action on the slice presentation of `[X/G]`. -/
@[blueprint "stack_action_quotient_change_group_map"]
noncomputable def stackActionQuotientChangeGroupMap {H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶
      (trivialCoherentAction (yonedaGrp.obj G) (stackActionQuotientSliceStack G X A).val).action) :
    StackOver.Hom (stackActionQuotient H X (A.restrictGroup (yonedaGrp.map ρ)))
      (stackActionQuotient G X A) := by
  let Q : FppfSliceStack S := stackActionQuotientSliceStack G X A
  let Pρ := stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))
  let hPρ := stackActionQuotient_isStack H X (A.restrictGroup (yonedaGrp.map ρ))
    Pρ.1 Pρ.2.val Pρ.2.property
  let d : Pρ.1 ⟶ Q.val := torsorQuotientCoconeDescentMap ρ X Q A c
  exact StackOver.ofSliceMap hPρ.1 Q.property.1 hPρ.2 Q.property.2 d

/-- The change-of-group map evaluates the given cocone. -/
@[blueprint "stack_action_quotient_change_group_map_evaluation"]
theorem stackActionQuotientChangeGroupMap_isEvaluation {H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶
      (trivialCoherentAction (yonedaGrp.obj G) (stackActionQuotientSliceStack G X A).val).action) :
    IsTorsorQuotientCoconeEvaluation ρ X (stackActionQuotientSliceStack G X A) A c
      (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack G X A) A c) :=
  torsorQuotientCoconeDescentMap_isEvaluation ρ X (stackActionQuotientSliceStack G X A) A c

end HodgeAtoms.Stack
