module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SealedSheafification

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

/-- Naturality of the sheafification unit moves it past a map into the underlying presheaf
of a sheaf of modules, and the counit then cancels the unit: evaluating the sheafification
of the map followed by the counit on the image of a section under the unit recovers the
image of the section under the map. -/
theorem sheafification_counit_unit_apply {C : Type u} [Category.{v, u} C]
    {J : GrothendieckTopology C} {R₀ : Cᵒᵖ ⥤ RingCat.{w}} {R : Sheaf J RingCat.{w}}
    (α : R₀ ⟶ R.obj) [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
    {P : PresheafOfModules.{w} R₀} {Y : SheafOfModules.{w} R}
    (f : P ⟶ (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars α).obj Y)
    (X : Cᵒᵖ) (x : P.obj X) :
    PresheafOfModules.Hom.app ((PresheafOfModules.sheafificationAdjunction α).counit.app Y).val X
        (PresheafOfModules.Hom.app ((PresheafOfModules.sheafification α).map f).val X
          (PresheafOfModules.Hom.app ((PresheafOfModules.sheafificationAdjunction α).unit.app P) X x)) =
      PresheafOfModules.Hom.app f X x := by
  rw [Stacks.PresheafOfModules.unit_naturality_apply f X x]
  have htri := (PresheafOfModules.sheafificationAdjunction α).right_triangle_components Y
  have h := congrArg (fun g => PresheafOfModules.Hom.app g X (PresheafOfModules.Hom.app f X x)) htri
  rw [Stacks.PresheafOfModules.comp_app_apply] at h
  have hval : ∀ (g : (PresheafOfModules.sheafification α).obj
        ((SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars α).obj Y) ⟶ Y)
      (z : ((PresheafOfModules.sheafification α).obj
        ((SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars α).obj Y)).val.obj X),
      PresheafOfModules.Hom.app
          ((SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars α).map g) X z =
        PresheafOfModules.Hom.app g.val X z := by
    intro g z
    simp only [Functor.comp_map, SheafOfModules.forget_map]
    rfl
  exact (hval _ _).symm.trans h

end HodgeAtoms.Stack
