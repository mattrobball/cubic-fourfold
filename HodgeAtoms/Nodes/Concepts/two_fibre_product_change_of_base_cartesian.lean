module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonTransfer

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

section Functors

open Stacks.CategoryTheory.Limits.CategoricalPullback
open scoped CategoryTheory.Limits.CategoricalPullback

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

/-- Let the right-hand square and the outer square (with bottom `k`) of categories be
2-cartesian, where the bottom `k` of the outer square is isomorphic to the composite of the two
bottoms, compatibly with the 2-cells. Then the left-hand square is 2-cartesian. -/
private lemma squareComparison_left_isEquivalence
    {A : Type u₁} {B : Type u₂} {F : Type u₃} {C : Type u₄} {E : Type u₅} {G : Type u₆}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} F]
    [Category.{v₄} C] [Category.{v₅} E] [Category.{v₆} G]
    (a : A ⥤ B) (l : A ⥤ C) (m : B ⥤ E) (c : C ⥤ E) (α : a ⋙ m ≅ l ⋙ c)
    (d : B ⥤ F) (f : F ⥤ G) (g : E ⥤ G) (β : d ⋙ f ≅ m ⋙ g)
    (k : C ⥤ G) (κ : k ≅ c ⋙ g) (γ : (a ⋙ d) ⋙ f ≅ l ⋙ k)
    (hcell : ∀ x, γ.hom.app x ≫ κ.hom.app (l.obj x) = β.hom.app (a.obj x) ≫ g.map (α.hom.app x))
    (hβ : (squareComparison d m f g β).IsEquivalence)
    (hγ : (squareComparison (a ⋙ d) l f k γ).IsEquivalence) :
    (squareComparison a l m c α).IsEquivalence := by
  have := hβ
  refine (isEquivalence_squareComparison_paste_iff a l m c α d f g β).1 ?_
  refine (isEquivalence_squareComparison_iff_of_transfer (a ⋙ d) l f k γ l f (c ⋙ g)
    (pasteFiller a l m c α d f g β) (𝟭 C) (𝟭 G) l.rightUnitor f.rightUnitor
    ((c ⋙ g).leftUnitor ≪≫ κ.symm ≪≫ k.rightUnitor.symm) ?_).1 hγ
  intro x
  rw [pasteFiller_hom_app, ← hcell x]
  simp

end Functors

/-- The components of the isomorphism of functors on fibres induced by an invertible 2-cell. -/
lemma toNatIso_isoApp_hom_app {F G : SchPseudofunctor.{u}} {φ ψ : F ⟶ G} (e : φ ≅ ψ)
    (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : F.obj t) :
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e t)).hom.app y =
      (e.hom.as.app t).toNatTrans.app y := by
  rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]

set_option backward.isDefEq.respectTransparency false in
/-- Let `f : X → S`, `v : V₀ → S`, `s : S₀ → S` and `p : V₀ → S₀` be morphisms of stacks with an
invertible 2-cell from `v` to `p ≫ s`. The induced morphism `X ×_S V₀ → X ×_S S₀` and the second
projections form a 2-Cartesian square over `p`. -/
@[blueprint "two_fibre_product_change_of_base_cartesian"]
theorem twoFibreProduct_changeOfBase_isTwoCartesian {X S V₀ S₀ : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (v : StackInGroupoids.Hom V₀ S)
    (s : StackInGroupoids.Hom S₀ S) (p : StackInGroupoids.Hom V₀ S₀)
    (η : Iso (C := (V₀.toSchPseudofunctor ⟶ S.toSchPseudofunctor)) v (p ≫ s)) :
    @IsTwoCartesian (twoFibreProductStack f v) (twoFibreProductStack f s) V₀ S₀
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f s
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≫ p)
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f v ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v) η ≪≫
          (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v) p s).symm))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s) p := by
  let θ := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f v ≪≫
    Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v) η ≪≫
    (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v) p s).symm
  let top := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f s
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≫ p) θ
  let cell := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f s
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≫ p) θ
  refine ⟨{
    isGroupoidValued_source := fun T => StackInGroupoids.isGroupoid _ T
    isGroupoidValued_target := fun T => StackInGroupoids.isGroupoid _ T
    isGroupoidValued_base := fun T => StackInGroupoids.isGroupoid _ T
    apex := (twoFibreProductStack f v).toSchPseudofunctor
    fst := top
    snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v
    comm := cell
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  let t := LocallyDiscrete.mk b
  let βt := Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f s) t)
  let γt := Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f v) t)
  let κt := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η t)
  let αt := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell t)
  change (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
    (top.app t).toFunctor
    ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v).app t).toFunctor
    ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s).app t).toFunctor
    (p.app t).toFunctor αt).IsEquivalence
  refine squareComparison_left_isEquivalence _ _ _ _ αt
    ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f s).app t).toFunctor (f.app t).toFunctor
    (s.app t).toFunctor βt (v.app t).toFunctor κt γt ?_ ?_ ?_
  · intro x
    have hγ : γt.hom.app x = x.iso.hom :=
      (toNatIso_isoApp_hom_app _ t x).trans
        (TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app _ _ t x)
    have hκ : κt.hom.app x.snd = (η.hom.as.app t).toNatTrans.app x.snd :=
      toNatIso_isoApp_hom_app η t x.snd
    have hβ : βt.hom.app ((top.app t).toFunctor.obj x) =
        ((top.app t).toFunctor.obj x).iso.hom :=
      (toNatIso_isoApp_hom_app _ t _).trans
        (TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app _ _ t _)
    have hα : αt.hom.app x = 𝟙 _ := (toNatIso_isoApp_hom_app cell t x).trans rfl
    have htop : ((top.app t).toFunctor.obj x).iso.hom =
        x.iso.hom ≫ (η.hom.as.app t).toNatTrans.app x.snd ≫ 𝟙 _ := rfl
    refine (congrArg₂ (· ≫ ·) hγ hκ).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) hβ
      (congrArg ((s.app t).toFunctor.map) hα)).symm
    rw [htop]
    simp only [Category.comp_id]
    exact ((congrArg (fun k => (x.iso.hom ≫ (η.hom.as.app t).toNatTrans.app x.snd) ≫ k)
      (CategoryTheory.Functor.map_id (s.app t).toFunctor
        ((p.app t).toFunctor.obj x.snd))).trans (Category.comp_id _)).symm
  · exact (stackTwoFibreProductCartesianSquare f s).isEquivalence b
  · exact (stackTwoFibreProductCartesianSquare f v).isEquivalence b

end HodgeAtoms.Stack
