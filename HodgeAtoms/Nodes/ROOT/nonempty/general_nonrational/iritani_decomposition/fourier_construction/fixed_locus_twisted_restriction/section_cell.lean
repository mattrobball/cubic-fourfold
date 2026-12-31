module
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public section
open CategoryTheory Bicategory
open scoped Bicategory
namespace HodgeAtoms.Stack

/-- The restriction of a pulled chart along a section is the original
chart, with the two unit comparisons on the source and base. -/
theorem bigJFixed_section_cell {B : Type*} [Bicategory B] {U V W X S : B}
    (v : V ⟶ U) (w : U ⟶ V) (m : V ⟶ W) (p : U ⟶ W)
    (a : U ⟶ X) (r : W ⟶ S) (f : X ⟶ S) (A : p ≫ r ≅ a ≫ f)
    (d : m ≅ v ≫ p) (e : w ≫ v ≅ 𝟙 U) :
    let t := (α_ w v a).symm ≪≫ whiskerRightIso e a ≪≫ (λ_ a)
    let D := whiskerLeftIso w d ≪≫ (α_ w v p).symm ≪≫ whiskerRightIso e p ≪≫ (λ_ p)
    let C := whiskerRightIso d r ≪≫ (α_ v p r) ≪≫ whiskerLeftIso v A ≪≫ (α_ v a f).symm
    (α_ w m r) ≪≫ whiskerLeftIso w C ≪≫ (α_ w (v ≫ a) f).symm ≪≫ whiskerRightIso t f =
      whiskerRightIso D r ≪≫ A := by
  intro t D C
  apply Iso.ext
  simp only [t,D,C,Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = (α_ w m r).hom ≫ w ◁ (d.hom ▷ r) ≫ w ◁ (α_ v p r).hom ≫
        (α_ w v (p ≫ r)).inv ≫ (w ≫ v) ◁ A.hom ≫ e.hom ▷ (a ≫ f) ≫
          (λ_ (a ≫ f)).hom := by bicategory
    _ = _ := by
      rw [reassoc_of% (whisker_exchange e.hom A.hom), leftUnitor_naturality]
      bicategory

end HodgeAtoms.Stack
