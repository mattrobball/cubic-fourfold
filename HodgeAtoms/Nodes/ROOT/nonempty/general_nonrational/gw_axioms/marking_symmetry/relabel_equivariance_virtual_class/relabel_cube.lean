module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Bicategory TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Coherence of the two projection comparisons for the induced relabelling of a fibre product. -/
theorem relabelTwoFiberProductCube {D : Type*} [Category* D]
    {M C B : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (p : M ⟶ B) (q : C ⟶ B) (r : M ⟶ M) (c : C ⟶ C) (b : B ⟶ B)
    (e : r ≫ p ≅ p ≫ b) (d : c ≫ q ≅ q ≫ b) :
    let π := twoFiberProduct.fst p q
    let ρ := twoFiberProduct.snd p q
    let w := twoFiberProduct.iso p q
    let L := (α_ π r p) ≪≫ whiskerLeftIso π e ≪≫ (α_ π p b).symm ≪≫ whiskerRightIso w b
    let R := (α_ ρ c q) ≪≫ whiskerLeftIso ρ d ≪≫ (α_ ρ q b).symm
    let a := L ≪≫ R.symm
    let u := twoFiberProduct.lift p q (π ≫ r) (ρ ≫ c) a
    let s := twoFiberProduct.liftCompFst p q (π ≫ r) (ρ ≫ c) a
    let t := twoFiberProduct.liftCompSnd p q (π ≫ r) (ρ ≫ c) a
    (α_ u π p) ≪≫ whiskerLeftIso u w ≪≫ (α_ u ρ q).symm ≪≫ whiskerRightIso t q ≪≫ R =
      whiskerRightIso s p ≪≫ L := by
  intro π ρ w L R a u s t
  have paste {x y z v m n o : twoFiberProduct p q ⟶ B}
      (i : x ≅ y) (j : v ≅ z) (f : x ≅ m) (g : v ≅ n) (l : m ≅ o) (k : n ≅ o)
      (h : y ≅ z) (hh : h.hom = i.inv ≫ f.hom ≫ (l ≪≫ k.symm).hom ≫ g.inv ≫ j.hom) :
      i ≪≫ h ≪≫ j.symm ≪≫ g ≪≫ k = f ≪≫ l := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, hh, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact paste (α_ u π p) (α_ u ρ q) (whiskerRightIso s p) (whiskerRightIso t q) L R
    (whiskerLeftIso u w) (twoFiberProduct.whiskerLeft_lift_iso_hom p q (π ≫ r) (ρ ≫ c) a)

end HodgeAtoms.Stack
