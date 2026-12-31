module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Restriction along a group homomorphism leaves the underlying stack map unchanged. -/
theorem coherentActionUnderlyingMap_restrictGroupHom
    {S : Scheme.{u}} {G H : Grp (Over S)} (ρ : H ⟶ G)
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    coherentActionUnderlyingMap H X (A.restrictGroup (yonedaGrp.map ρ))
      Y (D.restrictGroup (yonedaGrp.map ρ))
      (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A) (A' := D) f) =
      coherentActionUnderlyingMap G X A Y D f := by
  have transport {P R P' R' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      (hP : P = P') (hR : R = R') (t : P ⟶ R) :
      HEq (show P' ⟶ R' from hP ▸ hR ▸ t) t := by
    subst P' R'
    rfl
  let A' := A.restrictGroup (yonedaGrp.map ρ)
  let D' := D.restrictGroup (yonedaGrp.map ρ)
  let f' : A'.action ⟶ D'.action :=
    CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A) (A' := D) f
  have he := CoherentGroupPresheafAction.restrictGroupHom_singleObjSection_heq_of_heq
    (yonedaGrp.map ρ) (A := A) (A' := D) f (e := f') rfl HEq.rfl
  rw [coherentActionUnderlyingMap_eq, coherentActionUnderlyingMap_eq]
  apply congrArg (StackOver.ofSliceMap X.property.1 Y.property.1 X.property.2 Y.property.2)
  exact eq_of_heq ((transport A'.restrict D'.restrict
    ((yonedaGrp.obj H).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f')).trans
      (he.trans (transport A.restrict D.restrict
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f)).symm))

end HodgeAtoms.Stack
