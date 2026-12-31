module
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public section
open CategoryTheory Bicategory
open scoped Bicategory
namespace HodgeAtoms.Stack

/-- Coherence for a refinement over identity stack maps follows from
the single comparison of the chart triangles. -/
theorem bigJFixed_refine_cell {B : Type*} [Bicategory B] {U V W X S : B}
    (k : V ⟶ U) (l : W ⟶ W) (p : U ⟶ W) (q : V ⟶ W)
    (a : U ⟶ X) (b : V ⟶ X) (r : W ⟶ S) (f : X ⟶ S)
    (t : k ≫ a ≅ b) (u : l ≅ 𝟙 W) (A : p ≫ r ≅ a ≫ f) (C : q ≫ r ≅ b ≫ f)
    (D : k ≫ p ≅ q) (d : q ≫ l ≅ k ≫ p)
    (hd : d = whiskerLeftIso q u ≪≫ (ρ_ q) ≪≫ D.symm)
    (hc : (α_ k p r) ≪≫ whiskerLeftIso k A ≪≫ (α_ k a f).symm ≪≫ whiskerRightIso t f =
      whiskerRightIso D r ≪≫ C) :
    let s := t ≪≫ (ρ_ b).symm
    let z := whiskerRightIso u r ≪≫ (λ_ r) ≪≫ (ρ_ r).symm
    let e := (λ_ f) ≪≫ (ρ_ f).symm
    let x := (α_ b (𝟙 X) f) ≪≫ whiskerLeftIso b e ≪≫ (α_ b f (𝟙 S)).symm
    let y := (α_ q r (𝟙 S)) ≪≫ (whiskerLeftIso q z).symm ≪≫ (α_ q l r).symm
    (((whiskerRightIso s f ≪≫ x) ≪≫ whiskerRightIso C.symm (𝟙 S)) ≪≫ y) ≪≫
      whiskerRightIso d r =
    ((α_ k a f) ≪≫ (whiskerLeftIso k A).symm) ≪≫ (α_ k p r).symm := by
  intro s z e x y
  subst d
  have H : whiskerRightIso t f ≪≫ (whiskerRightIso D r ≪≫ C).symm =
      (α_ k a f) ≪≫ (whiskerLeftIso k A).symm ≪≫ (α_ k p r).symm := by
    rw [← hc]
    ext
    simp
  rw [Iso.trans_assoc (α_ k a f), ← H]
  apply Iso.ext
  simp only [s,z,e,x,y,Iso.trans_hom,Iso.trans_inv,Iso.symm_inv,Iso.symm_hom,
    whiskerLeftIso_hom,whiskerRightIso_hom,whiskerRightIso_inv,whiskerLeftIso_inv]
  bicategory_nf
  simp

end HodgeAtoms.Stack
