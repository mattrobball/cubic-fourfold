module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

universe vc uc v u

variable {C : Type uc} [Category.{vc, uc} C]
  {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  (α : P ⟶ Q)

@[blueprint "total_stack_morphism_restriction_identity_naturality_transport"]
theorem totalStackMorphism_restriction_id_naturality_transport
    {T : C} (e : (totalStack P).obj ⟨op T⟩) :
    (α.naturality (Pseudofunctor.CoGrothendieck.cartesianLift e.base (𝟙 T)).op.toLoc).hom =
      P.map₂ (eqToIso (congrArg (fun k => k.op.toLoc)
        (cart_id T e.base)).symm).inv ▷
          α.app ⟨op ((ι X T).obj ((X.map (𝟙 T).op.toLoc).toFunctor.obj e.base))⟩ ≫
        (α.naturality ((ι X T).map
          ((Cat.Hom.toNatIso (X.mapId ⟨op T⟩)).hom.app e.base)).op.toLoc).hom ≫
          α.app ⟨op ((ι X T).obj e.base)⟩ ◁
            Q.map₂ (eqToIso (congrArg (fun k => k.op.toLoc)
              (cart_id T e.base)).symm).hom := by
  exact Pseudofunctor.StrongTrans.naturality_naturality_hom α
    (eqToIso (congrArg (fun k => k.op.toLoc) (cart_id T e.base)).symm)

end HodgeAtoms.Stack
