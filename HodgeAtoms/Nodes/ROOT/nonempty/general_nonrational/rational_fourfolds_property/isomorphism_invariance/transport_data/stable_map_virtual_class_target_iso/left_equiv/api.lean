module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv

import all TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import all TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Bicategory TauCeti.Stack TauCeti.Stack.twoFiberProduct
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe t w v u

/-- Change the first factor by an equivalence, keeping track of the gluing isomorphism. -/
theorem twoFiberProduct_leftMap_equiv
    {C : Type u} [Category.{v} C]
    {F F' G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max t w}}
    {p : F ⟶ H} {p' : F' ⟶ H} (q : G ⟶ H) (g : F' ⟶ F) (e : g ≫ p ≅ p')
    (hg : ∀ T, (g.app T).toFunctor.IsEquivalence) :
    ∃ m : twoFiberProduct.{t,w} p' q ⟶ twoFiberProduct.{t,w} p q,
      (∀ T, (m.app T).toFunctor.IsEquivalence) ∧
      Nonempty (m ≫ fst.{t,w} p q ≅ fst.{t,w} p' q ≫ g) ∧
      Nonempty (m ≫ snd.{t,w} p q ≅ snd.{t,w} p' q) ∧
      ∀ T (x : (twoFiberProduct.{t,w} p' q).obj T),
        (m.app T).toFunctor.obj x =
          ⟨(g.app T).toFunctor.obj x.fst, x.snd,
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e T)).app x.fst ≪≫ x.iso⟩ := by
  let a := swap.{t,w} p' q
  let b := mapRight.{t,w} q g e.symm
  let c := swap.{t,w} q p
  refine ⟨a ≫ b ≫ c, ?_, ⟨?_⟩, ⟨?_⟩, ?_⟩
  · intro T
    have := hg T
    have : (a.app T).toFunctor.IsEquivalence := isEquivalence_swap_app.{t,w} p' q T
    have : (b.app T).toFunctor.IsEquivalence := isEquivalence_mapRight_app.{t,w} q g e.symm T
    have : (c.app T).toFunctor.IsEquivalence := isEquivalence_swap_app.{t,w} q p T
    rw [Pseudofunctor.StrongTrans.comp_app, Pseudofunctor.StrongTrans.comp_app,
      Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
    infer_instance
  · exact associator a (b ≫ c) _ ≪≫ whiskerLeftIso a
      (associator b c _ ≪≫ whiskerLeftIso b (swapCompFst.{t,w} q p) ≪≫ mapRightCompSnd.{t,w} q g e.symm) ≪≫
      (associator a _ g).symm ≪≫ whiskerRightIso (swapCompSnd.{t,w} p' q) g
  · exact associator a (b ≫ c) _ ≪≫ whiskerLeftIso a
      (associator b c _ ≪≫ whiskerLeftIso b (swapCompSnd.{t,w} q p) ≪≫ mapRightCompFst.{t,w} q g e.symm) ≪≫
      swapCompFst.{t,w} p' q
  · intro T x
    let E := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e T)
    let y := (a.app T).toFunctor.obj x
    let z := (b.app T).toFunctor.obj y
    have h : z.iso = x.iso.symm ≪≫ (E.app x.fst).symm := by
      apply Iso.ext
      have he : (E.app x.fst).inv = (e.symm.hom.as.app T).toNatTrans.app x.fst :=
        congrArg (fun m => m.toNatTrans.app x.fst)
          (Pseudofunctor.StrongTrans.isoApp_inv e T)
      exact (mapRightSquareIso_hom_app.{t,w} q g e.symm T y).trans
        (congrArg (x.iso.inv ≫ ·) he.symm)
    exact congrArg (fun (i : (q.app T).toFunctor.obj x.snd ≅ ((g ≫ p).app T).toFunctor.obj x.fst) => (⟨(g.app T).toFunctor.obj x.fst, x.snd, i.symm⟩ :
      (twoFiberProduct.{t,w} p q).obj T)) h

end HodgeAtoms.Stack
