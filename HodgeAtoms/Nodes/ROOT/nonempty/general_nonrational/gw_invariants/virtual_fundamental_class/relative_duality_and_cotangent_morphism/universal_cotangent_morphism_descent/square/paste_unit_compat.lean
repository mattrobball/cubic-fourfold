module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section

open CategoryTheory Bicategory
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Unit compatibility for the pasted cotangent descent square: two composites of
associators, unitors and the comparison 2-isomorphisms `b` and `e` agree. -/
theorem cotangent_paste_unit_compat
    {𝓑 : Type (u + 2)} [Bicategory 𝓑]
    {V U T M C B : 𝓑}
    (k : V ⟶ U) (u : U ⟶ M) (d : V ⟶ T) (g : T ⟶ M) (p : M ⟶ B)
    (s : U ⟶ C) (q : C ⟶ B)
    (b : k ≫ u ≅ d ≫ g) (e : u ≫ p ≅ s ≫ q) :
    whiskerRightIso b p ≪≫
      (associator d g p ≪≫
        whiskerLeftIso d (rightUnitor (g ≫ p)).symm ≪≫
        (associator d (g ≫ p) (𝟙 B)).symm ≪≫
        whiskerRightIso
          ((associator d g p).symm ≪≫
            whiskerRightIso b.symm p ≪≫
            associator k u p ≪≫
            whiskerLeftIso k e ≪≫
            (associator k s q).symm)
          (𝟙 B) ≪≫
        associator (k ≫ s) q (𝟙 B)) =
    (associator k u p ≪≫
      whiskerLeftIso k e ≪≫
      (associator k s q).symm ≪≫
      whiskerRightIso (rightUnitor (k ≫ s)).symm q ≪≫
      associator (k ≫ s) (𝟙 C) q) ≪≫
      whiskerLeftIso (k ≫ s) (leftUnitor q ≪≫ (rightUnitor q).symm) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, Bicategory.comp_whiskerRight]
  have hS :
      (associator d g p).hom ≫
        d ◁ (rightUnitor (g ≫ p)).inv ≫
        (associator d (g ≫ p) (𝟙 B)).inv ≫
        ((associator d g p).inv ▷ 𝟙 B) =
      (rightUnitor ((d ≫ g) ≫ p)).inv := by
    have h34 :
        d ◁ (rightUnitor (g ≫ p)).inv ≫
          (associator d (g ≫ p) (𝟙 B)).inv =
        (rightUnitor (d ≫ (g ≫ p))).inv := by
      rw [Bicategory.whiskerLeft_rightUnitor_inv, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [reassoc_of% h34]
    have hnat := Bicategory.rightUnitor_inv_naturality (η := (associator d g p).hom)
    rw [reassoc_of% hnat]
    rw [Bicategory.hom_inv_whiskerRight (associator d g p) (𝟙 B), Category.comp_id]
  have hnatB0 :
      (associator k u p).hom ▷ 𝟙 B ≫
        (k ◁ e.hom) ▷ 𝟙 B ≫
        (associator k s q).inv ▷ 𝟙 B ≫
        (rightUnitor ((k ≫ s) ≫ q)).hom =
      (rightUnitor ((k ≫ u) ≫ p)).hom ≫
        (associator k u p).hom ≫
        (k ◁ e.hom) ≫
        (associator k s q).inv := by
    have h := Bicategory.rightUnitor_naturality (η :=
      (associator k u p).hom ≫ (k ◁ e.hom) ≫ (associator k s q).inv)
    simpa only [Bicategory.comp_whiskerRight, Category.assoc] using h
  have hmid :
      (rightUnitor ((k ≫ u) ≫ p)).inv ≫
        (associator k u p).hom ▷ 𝟙 B ≫
        (k ◁ e.hom) ▷ 𝟙 B ≫
        (associator k s q).inv ▷ 𝟙 B =
      (associator k u p).hom ≫
        (k ◁ e.hom) ≫
        (associator k s q).inv ≫
        (rightUnitor ((k ≫ s) ≫ q)).inv := by
    apply (cancel_mono (rightUnitor ((k ≫ s) ≫ q)).hom).mp
    simp only [Category.assoc]
    rw [hnatB0]
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [Iso.inv_hom_id, Category.comp_id]
  have hρ :
      (rightUnitor ((k ≫ s) ≫ q)).inv ≫
        (associator (k ≫ s) q (𝟙 B)).hom =
      (k ≫ s) ◁ (rightUnitor q).inv := by
    rw [Bicategory.rightUnitor_comp_inv (k ≫ s) q, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have htri :
      ((rightUnitor (k ≫ s)).inv ▷ q) ≫
        (associator (k ≫ s) (𝟙 C) q).hom ≫
        (k ≫ s) ◁ (leftUnitor q).hom =
      𝟙 ((k ≫ s) ≫ q) := by
    calc
      ((rightUnitor (k ≫ s)).inv ▷ q) ≫
          (associator (k ≫ s) (𝟙 C) q).hom ≫
          (k ≫ s) ◁ (leftUnitor q).hom
          = ((rightUnitor (k ≫ s)).inv ▷ q) ≫
              ((rightUnitor (k ≫ s)).hom ▷ q) := by
            rw [Bicategory.triangle]
      _ = ((rightUnitor (k ≫ s)).inv ≫ (rightUnitor (k ≫ s)).hom) ▷ q := by
            rw [Bicategory.comp_whiskerRight]
      _ = 𝟙 ((k ≫ s) ≫ q) := by
            rw [Iso.inv_hom_id, Bicategory.id_whiskerRight]
  have hrem :
      ((rightUnitor (k ≫ s)).inv ▷ q) ≫
        (associator (k ≫ s) (𝟙 C) q).hom ≫
        (k ≫ s) ◁ ((leftUnitor q).hom ≫ (rightUnitor q).inv) =
      (k ≫ s) ◁ (rightUnitor q).inv := by
    rw [Bicategory.whiskerLeft_comp, reassoc_of% htri]
  rw [reassoc_of% hS]
  have hrn := Bicategory.rightUnitor_inv_naturality (η := b.hom ▷ p)
  rw [reassoc_of% hrn]
  rw [reassoc_of% Bicategory.hom_inv_whiskerRight_whiskerRight b p (𝟙 B)]
  rw [reassoc_of% hmid]
  rw [hρ]
  rw [hrem]

end HodgeAtoms.Stack
