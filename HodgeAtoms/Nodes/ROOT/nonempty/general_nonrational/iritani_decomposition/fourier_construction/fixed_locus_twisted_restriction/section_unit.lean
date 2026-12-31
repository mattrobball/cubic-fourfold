module
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public section
open CategoryTheory Bicategory
open scoped Bicategory
namespace HodgeAtoms.Stack

/-- For the fold followed contravariantly by a section, the transported
source square is the canonical unit square. -/
theorem bigJFixed_section_unit {B : Type*} [Bicategory B] {U V X : B}
    (v : V ⟶ U) (w : U ⟶ V) (a : U ⟶ X) (k : U ⟶ U)
    (e : w ≫ v ≅ 𝟙 U) (u : k ≅ 𝟙 U) :
    let t := (α_ w v a).symm ≪≫ whiskerRightIso e a ≪≫ (λ_ a)
    (α_ w v a) ≪≫ whiskerLeftIso w (ρ_ (v ≫ a)).symm ≪≫
      (α_ w (v ≫ a) (𝟙 X)).symm ≪≫ whiskerRightIso t (𝟙 X) =
      whiskerRightIso (e ≪≫ u.symm) a ≪≫
        (whiskerRightIso u a ≪≫ (λ_ a)) ≪≫ (ρ_ a).symm := by
  intro t
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc u.inv, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  unfold t
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  bicategory

end HodgeAtoms.Stack
