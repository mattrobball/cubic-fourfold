module
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public section
open CategoryTheory Bicategory
open scoped Bicategory
namespace HodgeAtoms.Stack

/-- Express the coherence equation of a presentation map on
right-associated composites, starting with the chart cell. -/
theorem bigJFixed_chart_walk_eq {B : Type*} [Bicategory B] {U V W W' Y X S T : B}
    (k : V ⟶ U) (l : W' ⟶ W) (p : U ⟶ W) (q : V ⟶ W')
    (a : U ⟶ X) (b : V ⟶ Y) (r : W ⟶ S) (t : W' ⟶ T)
    (g : Y ⟶ X) (h : T ⟶ S) (f : X ⟶ S) (j : Y ⟶ T)
    (e : g ≫ f ≅ j ≫ h) (A : p ≫ r ≅ a ≫ f) (C : q ≫ t ≅ b ≫ j)
    (s : k ≫ a ≅ b ≫ g) (z : l ≫ r ≅ t ≫ h) (d : q ≫ l ≅ k ≫ p) :
    let x := ((α_ b g f) ≪≫ whiskerLeftIso b e) ≪≫ (α_ b j h).symm
    let y := ((α_ q t h) ≪≫ (whiskerLeftIso q z).symm) ≪≫ (α_ q l r).symm
    ((((whiskerRightIso s f ≪≫ x) ≪≫ whiskerRightIso C.symm h) ≪≫ y) ≪≫
      whiskerRightIso d r =
    ((α_ k a f) ≪≫ (whiskerLeftIso k A).symm) ≪≫ (α_ k p r).symm) ↔
    k ◁ A.hom ≫ ((α_ k a f).inv ≫ s.hom ▷ f ≫ (α_ b g f).hom) ≫
      b ◁ e.hom ≫ ((α_ b j h).inv ≫ C.inv ▷ h ≫ (α_ q t h).hom) ≫ q ◁ z.inv =
      (α_ k p r).inv ≫ d.inv ▷ r ≫ (α_ q l r).hom := by
  intro x y
  rw [Iso.ext_iff]
  simp only [x,y,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerLeftIso_inv,
    whiskerRightIso_hom, Category.assoc]
  let u := (whiskerLeftIso k A) ≪≫ (α_ k a f).symm
  let v := (α_ q l r).symm ≪≫ whiskerRightIso d r
  rw [← cancel_epi u.hom, ← cancel_mono v.inv]
  simp only [u,v,Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,Iso.symm_inv,
    whiskerLeftIso_hom,Iso.inv_hom_id,Category.comp_id,whiskerRightIso_inv,Category.assoc,
    Iso.inv_hom_id_assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
    Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]

end HodgeAtoms.Stack
