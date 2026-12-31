module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comparison_comp_natural_base
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comparison_comp_natural_fiber
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom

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

/-- The forward composition comparison is natural in total-fibre arrows. -/
@[blueprint "total_stack_comparison_comp_natural"]
theorem totalStack_comparison_comp_natural :
    ∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
    {e e' : Fibre(S₀)} (k : e ⟶ e'), (totalStackMap P (h ≫ g)).map k ≫ totalStackMapCompHom P g h e' =
      totalStackMapCompHom P g h e ≫ (totalStackMap P h).map ((totalStackMap P g).map k) := by
  intro S₂ S₁ S₀ g h e e' k
  apply Pseudofunctor.CoGrothendieck.Hom.ext
  · exact totalStack_comparison_comp_natural_fiber P g h k
      (totalStack_comparison_comp_natural_base P g h k)
  · exact totalStack_comparison_comp_natural_base P g h k

end HodgeAtoms.Stack
