module
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public section
open CategoryTheory Bicategory
open scoped Bicategory
namespace HodgeAtoms.Stack

/-- A unit comparison of source atlases respects any chart cell. -/
theorem bigJFixed_refine_unit {B : Type*} [Bicategory B] {U W X S : B}
    (v : U ⟶ U) (p : U ⟶ W) (a : U ⟶ X) (r : W ⟶ S) (f : X ⟶ S)
    (A : p ≫ r ≅ a ≫ f) (e : v ≅ 𝟙 U) :
    (α_ v p r) ≪≫ whiskerLeftIso v A ≪≫ (α_ v a f).symm ≪≫
      whiskerRightIso (whiskerRightIso e a ≪≫ (λ_ a)) f =
    whiskerRightIso (whiskerRightIso e p ≪≫ (λ_ p)) r ≪≫ A := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = (α_ v p r).hom ≫ v ◁ A.hom ≫ e.hom ▷ (a ≫ f) ≫ (λ_ (a ≫ f)).hom := by bicategory
    _ = _ := by
      rw [reassoc_of% (whisker_exchange e.hom A.hom), leftUnitor_naturality]
      bicategory

end HodgeAtoms.Stack
