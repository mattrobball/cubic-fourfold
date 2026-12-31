module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Strong transformations between shrunk pseudofunctors
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

universe w v u w₁ v₁ u₁

namespace HodgeAtoms.Stack

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G : B ⥤ᵖ Cat.{v, u}}
  [∀ b, LocallySmall.{w} (F.obj b)] [∀ b, LocallySmall.{w} (G.obj b)]

/-- Identity maps inside a threefold composite may be left out. -/
private theorem comp_id_comp_id {C : Type*} [Category* C] {x y z t : C} (a : x ⟶ y) (b : y ⟶ z)
    (c : z ⟶ t) : a ≫ 𝟙 y ≫ b ≫ 𝟙 z ≫ c ≫ 𝟙 t = a ≫ b ≫ c := by
  simp only [Category.id_comp, Category.comp_id]

/-- Identity maps after a map may be left out. -/
private theorem comp_id_id {C : Type*} [Category* C] {x y : C} (a : x ⟶ y) :
    a ≫ 𝟙 y ≫ 𝟙 y = a := by
  simp only [Category.comp_id]

/-- A strong transformation between pseudofunctors with locally small values induces one between
the pseudofunctors with shrunk morphism sets. -/
noncomputable def Pseudofunctor.shrinkHomsMap (α : F ⟶ G) :
    Pseudofunctor.shrinkHoms.{w} F ⟶ Pseudofunctor.shrinkHoms.{w} G where
  app b := (ShrinkHoms.inverse (F.obj b) ⋙ (α.app b).toFunctor ⋙
    ShrinkHoms.functor (G.obj b)).toCatHom
  naturality {b c} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => (ShrinkHoms.functor (G.obj c)).mapIso
      ((Cat.Hom.toNatIso (α.naturality f)).app ((ShrinkHoms.inverse (F.obj b)).obj x))) (by
      intro x y k
      apply (ShrinkHoms.inverse (G.obj c)).map_injective
      refine ((ShrinkHoms.inverse (G.obj c)).map_comp _ _).trans (Eq.trans ?_
        ((ShrinkHoms.inverse (G.obj c)).map_comp _ _).symm)
      refine (congrArg₂ (· ≫ ·) ((shrinkHoms_inverse_map_functor_map _).trans
        (congrArg (α.app c).toFunctor.map (shrinkHoms_inverse_map_functor_map _)))
        (shrinkHoms_inverse_map_functor_map _)).trans
          (((α.naturality f).hom.toNatTrans.naturality ((ShrinkHoms.inverse (F.obj b)).map k)).trans
            ?_)
      refine (congrArg₂ (· ≫ ·) (shrinkHoms_inverse_map_functor_map _) ?_).symm
      refine (shrinkHoms_inverse_map_functor_map _).trans ?_
      exact congrArg (G.map f).toFunctor.map (shrinkHoms_inverse_map_functor_map _)))
  naturality_naturality {b c f g} η := by
    apply Cat.Hom₂.ext
    ext x
    have h := congrArg (fun m => (ShrinkHoms.functor.{w} (G.obj c)).map
      (m.toNatTrans.app ((ShrinkHoms.inverse (F.obj b)).obj x))) (α.naturality_naturality η)
    refine Eq.trans (congrArg (· ≫ _) ?_) (((Functor.map_comp _ _ _).symm.trans h).trans
      (Functor.map_comp _ _ _))
    exact congrArg (fun k => (ShrinkHoms.functor.{w} (G.obj c)).map ((α.app c).toFunctor.map k))
      (shrinkHoms_inverse_map_functor_map _)
  naturality_id b := by
    apply Cat.Hom₂.ext
    ext x
    have h := congrArg (fun m => (ShrinkHoms.functor.{w} (G.obj b)).map
      (m.toNatTrans.app ((ShrinkHoms.inverse (F.obj b)).obj x))) (α.naturality_id b)
    refine ((Functor.map_comp _ _ _).symm.trans (h.trans ((congrArg
      (ShrinkHoms.functor.{w} (G.obj b)).map (comp_id_id _)).trans ?_))).trans (comp_id_id _).symm
    exact congrArg (fun k => (ShrinkHoms.functor.{w} (G.obj b)).map ((α.app b).toFunctor.map k))
      (shrinkHoms_inverse_map_functor_map _).symm
  naturality_comp {b c d} f g := by
    apply Cat.Hom₂.ext
    ext x
    have h := congrArg (fun m => (ShrinkHoms.functor.{w} (G.obj d)).map
      (m.toNatTrans.app ((ShrinkHoms.inverse (F.obj b)).obj x))) (α.naturality_comp f g)
    refine ((Functor.map_comp _ _ _).symm.trans (h.trans ((congrArg
      (ShrinkHoms.functor.{w} (G.obj d)).map (comp_id_comp_id _ _ _)).trans ?_))).trans
        (comp_id_comp_id _ _ _).symm
    refine (Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) ?_
      ((Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) ?_)))
    · exact congrArg (fun k => (ShrinkHoms.functor.{w} (G.obj d)).map ((α.app d).toFunctor.map k))
        (shrinkHoms_inverse_map_functor_map _).symm
    · exact congrArg (fun k => (ShrinkHoms.functor.{w} (G.obj d)).map ((G.map g).toFunctor.map k))
        (shrinkHoms_inverse_map_functor_map _).symm

end HodgeAtoms.Stack
