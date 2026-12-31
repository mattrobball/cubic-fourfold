module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fibre.api.total_stack_map_hom_base
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fibre

public section

open CategoryTheory Opposite Bicategory
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u vP uP

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{vP, uP})

set_option hygiene false in
local notation "Fibre(" T ")" => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)

@[blueprint "total_stack_map_comp_base"]
theorem totalStack_map_comp_base :
    (∀ {S' S : C} (g : S' ⟶ S) {e e' e'' : Fibre(S)}
      (k : e ⟶ e') (l : e' ⟶ e''),
      (totalStackMapHom P g (k ≫ l)).base =
        (totalStackMapHom P g k ≫ totalStackMapHom P g l).base) := by
  intro S' S g e e' e'' k l
  simp only [totalStackMapHom_base, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
  exact (X.map g.op.toLoc).toFunctor.map_comp k.base l.base

end HodgeAtoms.Stack
