module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison_data
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison_identity
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison_composition

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

universe v u w w'

variable {B : Type u} [Category.{v} B]
variable (F : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{w, w'}) (q : B)

set_option quotPrecheck false

local notation "res" q => (Over.forget q).op.toPseudofunctor

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_slice_total_comparison_laws"]
theorem sliceTotalComparison_laws :
    (∀ e, sliceTotalHom F q (𝟙 e) = 𝟙 (sliceTotalObj F q e)) ∧
    (∀ {a b c : ((res q).comp F).CoGrothendieck} (f : a ⟶ b) (g : b ⟶ c),
      sliceTotalHom F q (f ≫ g) = sliceTotalHom F q f ≫ sliceTotalHom F q g) := by
  exact ⟨sliceTotalComparison_identity F q, sliceTotalComparison_composition F q⟩

end HodgeAtoms.Stack
