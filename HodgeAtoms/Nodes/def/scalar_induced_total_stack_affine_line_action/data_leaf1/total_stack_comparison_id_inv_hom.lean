module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comparison_id_inv_hom_base
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comparison_id_inv_hom_fiber
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapIdHom
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapIdInv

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

/-- The inverse identity comparison followed by the forward one is the identity. -/
@[blueprint "total_stack_comparison_id_inv_hom"]
theorem totalStack_comparison_id_inv_hom :
    ∀ (S : C) (e : Fibre(S)), totalStackMapIdInv P S e ≫ totalStackMapIdHom P S e = 𝟙 _ := by
  intro S e
  refine Pseudofunctor.CoGrothendieck.Hom.ext
    (totalStackMapIdInv P S e ≫ totalStackMapIdHom P S e) (𝟙 e) ?_ ?_
  · exact totalStack_comparison_id_inv_hom_base P S e
  · exact totalStack_comparison_id_inv_hom_fiber P e
      (totalStack_comparison_id_inv_hom_base P S e)

end HodgeAtoms.Stack
