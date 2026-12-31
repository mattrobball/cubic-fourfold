module

public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification

public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

variable {B : Type*} [Category* B] (q : B)

variable {T : Type*} [Category* T]
  {F G : LocallyDiscrete Tᵒᵖ ⥤ᵖ Cat} {α β : F ⟶ G}
  (σ : α ≅ β)

variable {r : F.CoGrothendieck ⥤ B} {s : G.CoGrothendieck ⥤ B}
  (hα : map α ⋙ s = r) (hβ : map β ⋙ s = r)

local notation "αq" => CostructuredArrow.map₂ (F := map α) (G := 𝟭 _)
  (eqToHom (Eq.trans hα (Eq.symm (Functor.comp_id _)))) (𝟙 q)
local notation "βq" => CostructuredArrow.map₂ (F := map β) (G := 𝟭 _)
  (eqToHom (Eq.trans hβ (Eq.symm (Functor.comp_id _)))) (𝟙 q)

/-- Forgetting the marking recovers the original component of the modification. -/
theorem scalarSliceModification_hom_app_left
    (h : ∀ a : CostructuredArrow r q, s.map (totalModificationComponent σ a.left).hom ≫
      ((βq).obj a).hom = ((αq).obj a).hom)
    (x : CostructuredArrow r q) :
    ((scalarSliceModification q σ hα hβ h).hom.app x).left =
      (totalModificationComponent σ x.left).hom := by
  rfl

end HodgeAtoms.Stack
