module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapIdHom
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapIdInv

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

/-- For the specified identity comparison in the total fibre, the base arrow of its reverse
component followed by its forward component is the identity. These components use the inverse
and forward components of `X.mapId`. -/
@[blueprint "total_stack_comparison_id_inv_hom_base"]
theorem totalStack_comparison_id_inv_hom_base :
    ∀ (S : C) (e : Fibre(S)),
      (totalStackMapIdInv P S e ≫ totalStackMapIdHom P S e).base =
        (𝟙 e : e ⟶ e).base := by
  intro S e
  change (Cat.Hom.toNatIso (X.mapId ⟨op S⟩)).inv.app e.base ≫
      (Cat.Hom.toNatIso (X.mapId ⟨op S⟩)).hom.app e.base = 𝟙 e.base
  exact CategoryTheory.Iso.inv_hom_id_app (Cat.Hom.toNatIso (X.mapId ⟨op S⟩)) e.base

end HodgeAtoms.Stack
