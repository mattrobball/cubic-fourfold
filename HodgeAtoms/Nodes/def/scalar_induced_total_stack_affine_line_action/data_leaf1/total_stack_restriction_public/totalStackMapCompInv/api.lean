module

public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompInv
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompInv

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

theorem totalStackMapCompInv_base {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁) (e : Fibre(S₀)) :
    (totalStackMapCompInv P g h e).base =
      (Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).inv.app e.base := by
  rfl

theorem totalStackMapCompInv_eq {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁) (e : Fibre(S₀))
    (hcart :
      (ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).inv.app e.base) ≫
        cartesianLift (F := X) e.base (h ≫ g) =
      cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h ≫
        cartesianLift (F := X) e.base g) :
    totalStackMapCompInv P g h e =
      { base := (Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).inv.app e.base
        fiber :=
          (pbComp (cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h)
              (cartesianLift (F := X) e.base g) e.fiber).inv ≫
            pbEq hcart.symm e.fiber ≫
            (pbComp ((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).inv.app e.base))
              (cartesianLift (F := X) e.base (h ≫ g)) e.fiber).hom } := by
  rfl

end HodgeAtoms.Stack
