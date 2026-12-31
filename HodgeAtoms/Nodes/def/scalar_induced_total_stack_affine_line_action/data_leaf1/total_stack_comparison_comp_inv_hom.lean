module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comparison_comp_inv_hom_base
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comparison_comp_inv_hom_fiber
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompInv

@[expose] public section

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

set_option backward.isDefEq.respectTransparency false in
/-- The inverse composition comparison followed by the forward one is the identity. -/
@[blueprint "total_stack_comparison_comp_inv_hom"]
theorem totalStack_comparison_comp_inv_hom :
    ∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
    (e : Fibre(S₀)), totalStackMapCompInv P g h e ≫ totalStackMapCompHom P g h e = 𝟙 _ := by
  intro S₂ S₁ S₀ g h e
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _
    (totalStack_comparison_comp_inv_hom_base P g h e).2.2 ?_
  exact totalStack_comparison_comp_inv_hom_fiber P g h e
    (totalStack_comparison_comp_inv_hom_base P g h e).2.2

end HodgeAtoms.Stack
