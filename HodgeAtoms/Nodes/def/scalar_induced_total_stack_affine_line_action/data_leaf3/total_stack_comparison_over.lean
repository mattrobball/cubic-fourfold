module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

universe vc uc v u

variable {C : Type uc} [Category.{vc} C]
  {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}}
  (P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{v, u})

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_total_stack_comparison_over"]
theorem totalStackComparison_over :
    totalStackComparison P ⋙ forget P = Pseudofunctor.CoGrothendieck.map (totalStackProj P) := by
  refine CategoryTheory.Functor.ext (h_obj := fun e => rfl) ?_
  intro e e' f
  let u : e.fiber.base ⟶ (X.map f.base.op.toLoc).toFunctor.obj e'.fiber.base := f.fiber.base
  have hcart :
      (ι X e.base).map u ≫ cartesianLift (F := X) e'.fiber.base f.base =
        Pseudofunctor.CoGrothendieck.Hom.mk (X := ⟨e.base, e.fiber.base⟩)
          (Y := ⟨e'.base, e'.fiber.base⟩) f.base u := by
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · exact Category.id_comp f.base
    · change (u ≫ (X.mapId _).inv.toNatTrans.app _) ≫
        (X.map (𝟙 e.base).op.toLoc).toFunctor.map (𝟙 _) ≫
        (X.mapComp f.base.op.toLoc (𝟙 e.base).op.toLoc).inv.toNatTrans.app e'.fiber.base = _
      simp [X.mapComp_id_right_inv_app, Bicategory.Strict.rightUnitor_eqToIso,
        PrelaxFunctor.map₂_eqToHom]
  simp only [CategoryTheory.eqToHom_refl, Category.id_comp, Category.comp_id]
  simp only [Functor.comp_map, totalStackComparison, totalStackComparisonHom,
    Pseudofunctor.CoGrothendieck.forget_map]
  rw [hcart]
  simp [u, totalStackProj, Pseudofunctor.CoGrothendieck.map]

end HodgeAtoms.Stack
