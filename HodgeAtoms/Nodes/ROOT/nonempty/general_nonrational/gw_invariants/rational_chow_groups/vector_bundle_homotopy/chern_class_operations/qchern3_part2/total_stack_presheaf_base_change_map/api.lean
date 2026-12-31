module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The base component of the image of a test point under the total-stack base-change map
is the fiber component of its image under the induced map on underlying points. -/
theorem totalStackPresheafBaseChangeMap_app_obj_base
    {Y X : SchPseudofunctor.{u}} (p : Y ⟶ X)
    (G : Y.CoGrothendieckᵒᵖ ⥤ Type u) (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (α : G ⟶ (Pseudofunctor.CoGrothendieck.map p).op ⋙ F)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (y : (totalStack (Pseudofunctor.ofPresheaf.{u + 1} G)).obj b) :
    (((totalStackPresheafBaseChangeMap p G F α).app b).toFunctor.obj y).base =
      ((Pseudofunctor.CoGrothendieck.map p).obj ⟨b.as.unop, y.base⟩).fiber := by
  rfl

end HodgeAtoms.Stack
