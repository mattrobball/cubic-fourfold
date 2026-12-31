module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom.api

public section

open CategoryTheory Opposite Bicategory
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})

set_option hygiene false in
local notation "Fibre(" T ")" => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)

@[blueprint "total_stack_comp_hom_is_iso_components"]
theorem totalStack_comp_hom_isIso_components :
    ∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁) (e : Fibre(S₀)),
      IsIso (totalStackMapCompHom P g h e).base ∧ IsIso (totalStackMapCompHom P g h e).fiber := by
  intro S₂ S₁ S₀ g h e
  rw [totalStackMapCompHom_eq]
  constructor
  · dsimp
    exact NatIso.hom_app_isIso _ _
  · dsimp
    have hpbEq : IsIso (pbEq (cart_comp g h e.base) e.fiber) := by
      dsimp [pbEq]
      infer_instance
    let i₁ := @asIso _ _ _ _ (pbEq (cart_comp g h e.base) e.fiber) hpbEq
    let i₂ := pbComp ((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e.base))
      (cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h ≫
        cartesianLift (F := X) e.base g) e.fiber
    let i₃ := (P.map (((ι X S₂).map
      ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e.base)).op.toLoc)).toFunctor.mapIso
      (pbComp (cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h)
        (cartesianLift (F := X) e.base g) e.fiber)
    change IsIso (i₁.hom ≫ i₂.hom ≫ i₃.hom)
    exact (i₁.trans (i₂.trans i₃)).isIso_hom

end HodgeAtoms.Stack
