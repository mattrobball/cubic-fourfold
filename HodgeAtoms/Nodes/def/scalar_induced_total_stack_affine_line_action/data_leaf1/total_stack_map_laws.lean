module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fibre
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_map_id
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_map_comp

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

@[blueprint "total_stack_map_laws"]
theorem totalStack_map_laws :
    (∀ {S' S : C} (g : S' ⟶ S) (e : Fibre(S)), totalStackMapHom P g (𝟙 e) = 𝟙 (totalStackMapObj P g e)) ∧
    (∀ {S' S : C} (g : S' ⟶ S) {e e' e'' : Fibre(S)}
    (k : e ⟶ e') (l : e' ⟶ e''), totalStackMapHom P g (k ≫ l) = totalStackMapHom P g k ≫ totalStackMapHom P g l) :=
  ⟨totalStack_map_id P, totalStack_map_comp P⟩

end HodgeAtoms.Stack
