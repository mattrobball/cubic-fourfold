module

public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom

public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})

set_option hygiene false in
local notation "Fibre(" T ")" => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)

theorem totalStackMapCompHom_eq {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁) (e : Fibre(S₀)) :
    totalStackMapCompHom P g h e =
      { base := (Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e.base
        fiber := pbEq (cart_comp g h e.base) e.fiber ≫
          (pbComp ((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e.base))
            (cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h ≫
              cartesianLift (F := X) e.base g) e.fiber).hom ≫
          (P.map (((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e.base)).op.toLoc)).toFunctor.map
            (pbComp (cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h)
              (cartesianLift (F := X) e.base g) e.fiber).hom } := by
  rfl

end HodgeAtoms.Stack
