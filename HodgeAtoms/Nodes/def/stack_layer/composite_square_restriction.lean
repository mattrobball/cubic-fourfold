module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Compatibility with restriction of a comparison between two composite transformations -/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ v u

namespace HodgeAtoms.Stack

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G H K : Pseudofunctor B Cat.{v, u}}

/-- Let `s` be a modification between the composites `η ≫ θ` and `η' ≫ θ'`, and `e` a comparison
of `θ'` with a family of functors `i` with restriction maps `iN`, natural and compatible with
restriction.
Then the composite `s` followed by `e` is compatible with restriction. -/
@[blueprint "composite_square_restriction"]
theorem compositeSquare_restriction (η : F ⟶ G) (θ : G ⟶ K) (η' : F ⟶ H) (θ' : H ⟶ K)
    (i : ∀ a : B, H.obj a ⥤ K.obj a)
    (iN : ∀ {a b : B} (f : a ⟶ b) (y : H.obj a),
      (i b).obj ((H.map f).toFunctor.obj y) ⟶ (K.map f).toFunctor.obj ((i a).obj y))
    (s : η ≫ θ ⟶ η' ≫ θ')
    (e : ∀ (a : B) (y : H.obj a), (θ'.app a).toFunctor.obj y ⟶ (i a).obj y)
    (e_nat : ∀ (a : B) (y y' : H.obj a) (g : y ⟶ y'),
      (θ'.app a).toFunctor.map g ≫ e a y' = e a y ≫ (i a).map g)
    (e_comp : ∀ {a b : B} (f : a ⟶ b) (y : H.obj a),
      e b ((H.map f).toFunctor.obj y) ≫ iN f y =
        (θ'.naturality f).hom.toNatTrans.app y ≫ (K.map f).toFunctor.map (e a y))
    {a b : B} (f : a ⟶ b) (x : F.obj a) :
    (θ.app b).toFunctor.map ((η.naturality f).hom.toNatTrans.app x) ≫
        (θ.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj x) ≫
        (K.map f).toFunctor.map
          ((s.as.app a).toNatTrans.app x ≫ e a ((η'.app a).toFunctor.obj x)) =
      ((s.as.app b).toNatTrans.app ((F.map f).toFunctor.obj x) ≫
          e b ((η'.app b).toFunctor.obj ((F.map f).toFunctor.obj x))) ≫
        (i b).map ((η'.naturality f).hom.toNatTrans.app x) ≫
          iN f ((η'.app a).toFunctor.obj x) := by
  have m := congrArg (fun k => k.toNatTrans.app x) (s.as.naturality f)
  have m' : (s.as.app b).toNatTrans.app ((F.map f).toFunctor.obj x) ≫
        ((η' ≫ θ').naturality f).hom.toNatTrans.app x =
      ((η ≫ θ).naturality f).hom.toNatTrans.app x ≫
        (K.map f).toFunctor.map ((s.as.app a).toNatTrans.app x) := m
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app] at m'
  have n := e_nat b _ _ ((η'.naturality f).hom.toNatTrans.app x)
  erw [CategoryTheory.Functor.map_comp, Category.assoc, ← reassoc_of% n, e_comp f]
  have r := congrArg (fun k => k ≫
    (K.map f).toFunctor.map (e a ((η'.app a).toFunctor.obj x))) m'
  exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm.trans
    (r.symm.trans ((Category.assoc _ _ _).trans
      (congrArg _ (Category.assoc _ _ _))))

end HodgeAtoms.Stack
