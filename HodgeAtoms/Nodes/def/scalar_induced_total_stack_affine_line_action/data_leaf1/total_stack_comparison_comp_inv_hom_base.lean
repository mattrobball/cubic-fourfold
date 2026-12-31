module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom.api
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompInv
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompInv.api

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

/-- The inverse and forward comparison arrows have base components given by the inverse and
forward components of the composition comparison for `X`; these base components compose to the
identity. -/
@[blueprint "total_stack_comparison_comp_inv_hom_base"]
theorem totalStack_comparison_comp_inv_hom_base :
    ∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
    (e : Fibre(S₀)),
      (totalStackMapCompInv P g h e).base =
          (Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).inv.app e.base ∧
        (totalStackMapCompHom P g h e).base =
          (Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e.base ∧
        (totalStackMapCompInv P g h e).base ≫ (totalStackMapCompHom P g h e).base = 𝟙 _ := by
  intro S₂ S₁ S₀ g h e
  rw [totalStackMapCompHom_eq, totalStackMapCompInv_base]
  constructor
  · rfl
  constructor
  · rfl
  · exact CategoryTheory.Iso.inv_hom_id_app _ e.base

end HodgeAtoms.Stack
