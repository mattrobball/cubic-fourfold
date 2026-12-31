module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w z

open TauCeti.Stack.twoFiberProduct in
/-- Two compatible cones into a nested 2-pullback identify the outer map with the iterated lift. -/
@[blueprint "nested_comparison_cone_iso"]
theorem nestedComparisonConeIso
    {C : Type u} [Category.{v} C]
    {K W X H Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}
    (i : W ⟶ X) (p : X ⟶ Y) (q : H ⟶ Y) (a : K ⟶ W) (b : K ⟶ H)
    (c : (a ≫ i) ≫ p ≅ b ≫ q)
    (G : K ⟶ TauCeti.Stack.twoFiberProduct.{z, w} p q)
    (E : K ⟶ TauCeti.Stack.twoFiberProduct.{z, w} i (fst.{z, w} p q))
    (gA : G ≫ fst.{z, w} p q ≅ a ≫ i) (gB : G ≫ snd.{z, w} p q ≅ b)
    (eA : E ≫ fst.{z, w} i (fst.{z, w} p q) ≅ a)
    (eB : E ≫ snd.{z, w} i (fst.{z, w} p q) ≅ G)
    (hG : (gA.hom ▷ p) ≫ c.hom =
      (α_ G (fst.{z, w} p q) p).hom ≫
        G ◁ (iso.{z, w} p q).hom ≫ (α_ G (snd.{z, w} p q) q).inv ≫ gB.hom ▷ q)
    (hE : (eA.hom ▷ i) ≫ gA.inv =
      (α_ E (fst.{z, w} i (fst.{z, w} p q)) i).hom ≫
        E ◁ (iso.{z, w} i (fst.{z, w} p q)).hom ≫
          (α_ E (snd.{z, w} i (fst.{z, w} p q)) (fst.{z, w} p q)).inv ≫
            eB.hom ▷ fst.{z, w} p q) :
    Nonempty (E ≅ lift.{z, w, v, u} i (fst.{z, w} p q) a
      (lift.{z, w, v, u} p q (a ≫ i) b c)
      (liftCompFst.{z, w, v, u} p q (a ≫ i) b c).symm) := by
  let fstB := fst.{z, w} p q
  let G0 := lift.{z, w, v, u} p q (a ≫ i) b c
  let gA0 := liftCompFst.{z, w, v, u} p q (a ≫ i) b c
  let E0 := lift.{z, w, v, u} i fstB a G0 gA0.symm
  let gB0 := liftCompSnd.{z, w, v, u}
    p q (a ≫ i) b c
  let isoGG0 : G ≅ G0 :=
    isoMk p q (gA ≪≫ gA0.symm) (gB ≪≫ gB0.symm) (by
      have hLift := whiskerLeft_lift_iso_hom.{z, w, v, u}
        p q (a ≫ i) b c
      dsimp only [G0, gA0, gB0] at hLift ⊢
      simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.comp_whiskerRight, Category.assoc] at hLift ⊢
      rw [hLift]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
        Bicategory.inv_hom_whiskerRight_assoc, Category.comp_id]
      rw [← Category.assoc (gA.hom ▷ p), hG]
      simp only [Category.assoc])
  let eA0 := liftCompFst.{z, w, v, u}
    i fstB a G0 gA0.symm
  let eB0 := liftCompSnd.{z, w, v, u}
    i fstB a G0 gA0.symm
  have isoEE0 : E ≅ E0 :=
    isoMk i fstB
      (eA ≪≫ eA0.symm) (eB ≪≫ isoGG0 ≪≫ eB0.symm) (by
      have hLift := whiskerLeft_lift_iso_hom.{z, w, v, u}
        i fstB a G0 gA0.symm
      have hfst : isoGG0.hom ▷ fstB = gA.hom ≫ gA0.inv := by
        dsimp only [isoGG0, fstB]
        simp only [isoMk_hom, Iso.trans_hom, Iso.symm_hom]
        rw [homMk_whiskerRight_fst]
      dsimp only [E0, eA0, eB0, G0, gA0] at hLift ⊢
      simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.comp_whiskerRight, Category.assoc]
        at hLift ⊢
      rw [hLift]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
        Bicategory.inv_hom_whiskerRight_assoc, Category.comp_id]
      have hreplace : gA0.inv = gA.inv ≫ (isoGG0.hom ▷ fstB) := by
        rw [← Category.id_comp gA0.inv, ← Iso.inv_hom_id gA, Category.assoc, ← hfst]
      rw [hreplace]
      simp only [Category.assoc]
      rw [← Category.assoc (eA.hom ▷ i), hE]
      simp only [fstB, Category.assoc])
  exact ⟨isoEE0⟩

end HodgeAtoms.Stack
