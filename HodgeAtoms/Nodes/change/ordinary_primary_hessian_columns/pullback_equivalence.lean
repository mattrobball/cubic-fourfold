module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import StacksFrontier.CategoryTheory.TwoFibreProduct.InducedFunctor

public noncomputable section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans
open TauCeti.Stack

namespace HodgeAtoms.Stack

/-- Changing both legs by equivalences and the common base by a fully
faithful functor gives a fibrewise equivalence on the two-fibre product. -/
theorem twoFiberProduct_reindex_isEquivalence
    {C : Type 1} [Category.{0} C]
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (q : F ⟶ H) (p : G ⟶ H)
    (r : F ⟶ F) (s : G ⟶ G) (t : H ⟶ H)
    (hq : r ≫ q ≅ q ≫ t) (hp : s ≫ p ≅ p ≫ t)
    (a : LocallyDiscrete Cᵒᵖ)
    (hr : (r.app a).toFunctor.IsEquivalence)
    (hs : (s.app a).toFunctor.IsEquivalence)
    (ht : (t.app a).toFunctor.FullyFaithful) :
    let f := twoFiberProduct.fst.{0,1,0,1} q p
    let g := twoFiberProduct.snd.{0,1,0,1} q p
    let e := (α_ f r q) ≪≫ whiskerLeftIso f hq ≪≫ (α_ f q t).symm ≪≫
      whiskerRightIso (twoFiberProduct.iso.{0,1,0,1} q p) t ≪≫
      (α_ g p t) ≪≫ whiskerLeftIso g hp.symm ≪≫ (α_ g s p).symm
    ((twoFiberProduct.lift.{0,1,0,1} q p (f ≫ r) (g ≫ s) e).app a).toFunctor.IsEquivalence := by
  intro f g e
  let Q := (q.app a).toFunctor
  let P := (p.app a).toFunctor
  let L := (r.app a).toFunctor
  let K := (s.app a).toFunctor
  let M := (t.app a).toFunctor
  let u : K ⋙ P ≅ P ⋙ M := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hp a)
  let v : Q ⋙ M ≅ L ⋙ Q := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hq a)).symm
  let A := Stacks.CategoryTheory.Limits.CategoricalPullback.map Q P L K M Q P u v
  haveI : M.Full := ht.full
  haveI : M.Faithful := ht.faithful
  have he : A.IsEquivalence :=
    Stacks.CategoryTheory.induced_isEquivalence_of_isEquivalence L K M u v
  let B := ((twoFiberProduct.lift.{0,1,0,1} q p (f ≫ r) (g ≫ s) e).app a).toFunctor
  have h (x : CategoricalPullback Q P) : (B.obj x).iso.hom = (A.obj x).iso.hom := by
    change (𝟙 _ ≫ (hq.hom.as.app a).toNatTrans.app x.fst ≫ 𝟙 _ ≫ M.map x.iso.hom ≫ 𝟙 _ ≫
      (hp.inv.as.app a).toNatTrans.app x.snd ≫ 𝟙 _) =
        v.inv.app x.fst ≫ M.map x.iso.hom ≫ u.inv.app x.snd
    simp only [Category.id_comp]
    change _ = (Pseudofunctor.StrongTrans.isoApp hq a).hom.toNatTrans.app x.fst ≫
      M.map x.iso.hom ≫ (Pseudofunctor.StrongTrans.isoApp hp a).inv.toNatTrans.app x.snd
    rw [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv]
    exact congrArg (fun z => (hq.hom.as.app a).toNatTrans.app x.fst ≫ M.map x.iso.hom ≫ z)
      (Category.comp_id ((hp.inv.as.app a).toNatTrans.app x.snd))
  have c : A ≅ B := by
    refine NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
    · simp only [Iso.refl_hom]
      have hsq {C D E : Type 1} [Category.{1} C] [Category.{1} D] [Category.{1} E]
          (f : C ⥤ E) (g : D ⥤ E) (z : C) (w : D) {i j : f.obj z ⟶ g.obj w}
          (e : i = j) : f.map (𝟙 z) ≫ i = j ≫ g.map (𝟙 w) := by
        rw [f.map_id, g.map_id, Category.id_comp, Category.comp_id, e]
      exact hsq Q P (A.obj x).fst (A.obj x).snd (h x)
    · intro x y k
      apply CategoricalPullback.hom_ext
      · exact (Category.comp_id (L.map k.fst)).trans (Category.id_comp _).symm
      · exact (Category.comp_id (K.map k.snd)).trans (Category.id_comp _).symm
  exact @Functor.isEquivalence_of_iso _ _ _ _ A B c he

end HodgeAtoms.Stack
