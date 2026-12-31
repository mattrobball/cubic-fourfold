module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fibre
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_map_comp_base
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_map_comp_fiber

@[expose] public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u vP uP

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{vP, uP})

set_option hygiene false in
local notation "Fibre(" T ")" => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "total_stack_map_comp"]
theorem totalStack_map_comp :
    (∀ {S' S : C} (g : S' ⟶ S) {e e' e'' : Fibre(S)}
    (k : e ⟶ e') (l : e' ⟶ e''), totalStackMapHom P g (k ≫ l) = totalStackMapHom P g k ≫ totalStackMapHom P g l) := by
  intro S' S g e e' e'' k l
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _
    (totalStack_map_comp_base P g k l) ?_
  exact totalStack_map_comp_fiber P g k l (totalStack_map_comp_base P g k l)

end HodgeAtoms.Stack
