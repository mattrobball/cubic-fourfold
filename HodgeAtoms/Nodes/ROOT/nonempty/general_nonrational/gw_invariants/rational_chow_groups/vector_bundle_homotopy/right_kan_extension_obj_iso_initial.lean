module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

public section

open CategoryTheory Limits

namespace HodgeAtoms

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- A pointwise right Kan extension, evaluated at an object whose structured-arrow
category has an initial object, is isomorphic to the value of the original functor
at the initial object's right component, compatibly with evaluation at every
structured arrow. -/
@[blueprint "right_kan_extension_obj_iso_initial"]
theorem rightKanExtension_obj_iso_initial {C : Type u₁} {D : Type u₂} {H : Type u₃}
    [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} H]
    {L : C ⥤ D} {F : C ⥤ H} {F' : D ⥤ H} {α : L ⋙ F' ⟶ F} {Y : D}
    (h : (Functor.RightExtension.mk F' α).IsPointwiseRightKanExtensionAt Y)
    {i₀ : StructuredArrow Y L} (hi₀ : IsInitial i₀) :
    ∃ e : F'.obj Y ≅ F.obj i₀.right,
      ∀ g : StructuredArrow Y L,
        e.hom ≫ F.map (hi₀.to g).right = F'.map g.hom ≫ α.app g.right := by
  refine ⟨h.conePointUniqueUpToIso (limitOfDiagramInitial hi₀ _), fun g ↦ ?_⟩
  have hc := IsLimit.conePointUniqueUpToIso_hom_comp h
    (limitOfDiagramInitial hi₀ (StructuredArrow.proj Y L ⋙ F)) g
  simpa using hc

end HodgeAtoms
