module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation

/-! # The fibre of a base-changed map is a fibre of the original map -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For `f : Y ⟶ Z`, `a : A ⟶ Z` and `y : T ⟶ Y`, the 2-fibre product of `Y ×_Z A ⟶ Y` with `y`
maps by a fibrewise equivalence to the 2-fibre product of `a` with `y ≫ f`, with the expected
value on objects. -/
theorem exists_fibre_comparison {A Y Z T : SchPseudofunctor.{u}}
    (f : Y ⟶ Z) (a : A ⟶ Z)
    (y : T ⟶ Y) :
    ∃ Φ : TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a) y ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} a (y ≫ f),
      (∀ X, (Φ.app X).toFunctor.IsEquivalence) ∧
      ∀ (X : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (c : CategoricalPullback (f.app X).toFunctor (a.app X).toFunctor) (t : T.obj X)
        (j : c.fst ≅ (y.app X).toFunctor.obj t),
        Nonempty (((Φ.app X).toFunctor.obj
            (show CategoricalPullback ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a).app
              X).toFunctor (y.app X).toFunctor from ⟨c, t, j⟩) :
              CategoricalPullback (a.app X).toFunctor ((y ≫ f).app X).toFunctor) ≅
          ⟨c.snd, t, c.iso.symm ≪≫ (f.app X).toFunctor.mapIso j⟩) := by
  let Φ₁ := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u}
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a) y
  let Φ₂ := TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} f a y
  let Φ₃ := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} (y ≫ f) a
  refine ⟨Φ₁ ≫ Φ₂ ≫ Φ₃, fun X => ?_, fun X c t j => ?_⟩
  · have h1 : (Φ₁.app X).toFunctor.IsEquivalence := inferInstance
    have h2 : (Φ₂.app X).toFunctor.IsEquivalence := inferInstance
    have h3 : (Φ₃.app X).toFunctor.IsEquivalence := inferInstance
    have h4 : ((Φ₂.app X).toFunctor ⋙ (Φ₃.app X).toFunctor).IsEquivalence :=
      Functor.isEquivalence_trans _ _
    exact Functor.isEquivalence_trans (Φ₁.app X).toFunctor
      ((Φ₂.app X).toFunctor ⋙ (Φ₃.app X).toFunctor)
  · let k : CategoricalPullback (y.app X).toFunctor
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a).app X).toFunctor := ⟨t, c, j.symm⟩
    let m : CategoricalPullback ((y ≫ f).app X).toFunctor (a.app X).toFunctor :=
      (Φ₂.app X).toFunctor.obj k
    have hm : m.iso.hom = (f.app X).toFunctor.map j.inv ≫ c.iso.hom :=
      TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFstSquareIso_hom_as_app_toNatTrans_app.{u +
        1, u} f a y X k
    have hinv : m.iso.inv = c.iso.inv ≫ (f.app X).toFunctor.map j.hom := by
      have h0 : ((f.app X).toFunctor.map j.inv ≫ c.iso.hom) ≫
          c.iso.inv ≫ (f.app X).toFunctor.map j.hom = 𝟙 _ := by
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      apply Iso.inv_ext
      exact (congrArg (· ≫ c.iso.inv ≫ (f.app X).toFunctor.map j.hom) hm).trans h0
    refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
    change (a.app X).toFunctor.map (𝟙 _) ≫ c.iso.inv ≫ (f.app X).toFunctor.map j.hom =
      m.iso.inv ≫ ((y ≫ f).app X).toFunctor.map (𝟙 _)
    rw [hinv, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end HodgeAtoms.Stack
