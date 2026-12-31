module

public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber

public section

open CategoryTheory Opposite

namespace HodgeAtoms

universe u v r

variable {C : Type u} [Category.{v} C]

/-- Unfolding equation for `fixedLabelsToAction`. -/
theorem fixedLabelsToAction_def {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G) (U : C) :
    fixedLabelsToAction ρ U =
      Grothendieck.pre (deloopedPresheaf H) (Over.forget U).op ⋙
        Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat)) := by
  rfl

/-- Unfolding equation for `fixedLabelIdentity`. -/
theorem fixedLabelIdentity_def (H : Cᵒᵖ ⥤ GrpCat.{r}) (U : C) :
    fixedLabelIdentity H U = ⟨op (Over.mk (𝟙 U)), SingleObj.star (H.obj (op U))⟩ := by
  rfl

end HodgeAtoms
