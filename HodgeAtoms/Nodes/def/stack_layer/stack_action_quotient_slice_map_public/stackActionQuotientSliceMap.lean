module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_descent
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap_comp_projection
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import TauCeti.GroupTheory.Finiteness

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))


variable [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The map on the slice presentation of action quotients induced by equivariant
postcomposition on the torsor groupoids. -/
@[blueprint "stack_action_quotient_slice_map"]
def stackActionQuotientSliceMap (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (α : A.action ⟶ B.action) :
    (stackActionQuotientSlicePresentation G X A).1 ⟶
      (stackActionQuotientSlicePresentation G Y B).1 := by
  let P := stackActionQuotientSlicePresentation G X A
  let Q := stackActionQuotientSlicePresentation G Y B
  let q := stackActionQuotientProjection G B
  let m := stackActionQuotientTotalMap G α
  let f := (P.2.val.functor ⋙ m) ⋙ Q.2.val.inverse
  have groupoid := (stackActionQuotient_isStack G Y B Q.1 Q.2.val Q.2.property).1
  have inverseOver : Q.2.val.inverse ⋙ Pseudofunctor.CoGrothendieck.forget Q.1 ≅ q :=
    isoWhiskerLeft Q.2.val.inverse (eqToIso Q.2.property.symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight Q.2.val.counitIso q ≪≫
      Functor.leftUnitor q
  have overMap : f ⋙ Pseudofunctor.CoGrothendieck.forget Q.1 ≅
      Pseudofunctor.CoGrothendieck.forget P.1 :=
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft (P.2.val.functor ⋙ m) inverseOver ≪≫
      eqToIso ((Functor.assoc _ _ _).trans
        ((congrArg (P.2.val.functor ⋙ ·) (stackActionQuotientTotalMap_comp_projection G α)).trans
          P.2.property))
  exact Classical.choose (strongTrans_of_fibredFunctor groupoid f overMap)



end HodgeAtoms.Stack
