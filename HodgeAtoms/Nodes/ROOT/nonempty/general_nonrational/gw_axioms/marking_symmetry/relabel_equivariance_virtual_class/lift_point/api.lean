module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

import all TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public section

open CategoryTheory Bicategory TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The lifted relabeling acts on a pullback object by applying the two functors
and conjugating its gluing isomorphism by the two comparison cells. -/
theorem relabelLiftPoint_eq {D : Type*} [Category* D]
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
    ∀ (T : LocallyDiscrete Dᵒᵖ) (x : (twoFiberProduct p q).obj T),
      (u.app T).toFunctor.obj x =
        (⟨(r.app T).toFunctor.obj x.fst, (c.app T).toFunctor.obj x.snd,
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e T)).app x.fst ≪≫
            (b.app T).toFunctor.mapIso x.iso ≪≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d T)).app x.snd).symm⟩ :
          (twoFiberProduct p q).obj T) := by
  intro π ρ w L R a u T x
  apply congrArg (fun i => (⟨(r.app T).toFunctor.obj x.fst, (c.app T).toFunctor.obj x.snd, i⟩ :
    CategoryTheory.Limits.CategoricalPullback (p.app T).toFunctor (q.app T).toFunctor))
  apply Iso.ext
  let h := (e.hom.as.app T).toNatTrans.app x.fst
  let k := (d.inv.as.app T).toNatTrans.app x.snd
  let m := (b.app T).toFunctor.map x.iso.hom
  change (𝟙 _ ≫ h ≫ 𝟙 _ ≫ m) ≫ (𝟙 _ ≫ k) ≫ 𝟙 _ = h ≫ m ≫ k
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  erw [Category.id_comp m, Category.id_comp k]

end HodgeAtoms.Stack
