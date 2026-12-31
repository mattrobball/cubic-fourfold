module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import TauCeti.AlgebraicGeometry.Stack.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The functor at a test scheme of the lift of a cone `(A, B, θ)` to the
2-fibre product is the comparison functor of the square `(A, B, f, g, θ)` to
the categorical pullback. -/
theorem twoFibreProductLift_app_eq_squareComparison
    {F G H K : SchPseudofunctor.{u}} {f : F ⟶ G} {g : H ⟶ G}
    {A : K ⟶ F} {B : K ⟶ H} (θ : A ≫ f ≅ B ≫ g)
    (t : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((twoFibreProductLift.{u, u + 1, u, u + 1} f g A B θ).app t).toFunctor =
      Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (A.app t).toFunctor
        (B.app t).toFunctor (f.app t).toFunctor (g.app t).toFunctor
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ t)) := by
  set L := ((twoFibreProductLift.{u, u + 1, u, u + 1} f g A B θ).app
    t).toFunctor with hL
  set Φ := Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (A.app t).toFunctor
    (B.app t).toFunctor (f.app t).toFunctor (g.app t).toFunctor
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ t)) with hΦ
  have hobj : ∀ x, (L.obj x : Limits.CategoricalPullback
      (f.app t).toFunctor (g.app t).toFunctor) = Φ.obj x := by
    intro x
    have hiso : Limits.CategoricalPullback.iso (L.obj x) =
        Limits.CategoricalPullback.iso (Φ.obj x) := by
      apply Iso.ext
      show (Limits.CategoricalPullback.iso
        (((twoFibreProductLift.{u, u + 1, u, u + 1} f g A B θ).app
          t).toFunctor.obj x)).hom =
        (Limits.CategoricalPullback.iso (Φ.obj x)).hom
      rw [twoFibreProductLift_app_obj_iso_hom]
      have e1 : congrArg (f.app t).toFunctor.obj
          (twoFibreProductLift_app_obj_fst.{u, u + 1, u, u + 1} f g A B θ
            t x) = rfl := rfl
      have e2 : (congrArg (g.app t).toFunctor.obj
          (twoFibreProductLift_app_obj_snd.{u, u + 1, u, u + 1} f g A B θ
            t x)).symm = rfl := rfl
      rw [e1, e2]
      show eqToHom rfl ≫ (θ.hom.as.app t).toNatTrans.app x ≫ eqToHom rfl =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ t)).hom.app x
      simp only [CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp,
        CategoryTheory.Category.comp_id, Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_hom]
    have h1 : Limits.CategoricalPullback.fst (L.obj x) =
        Limits.CategoricalPullback.fst (Φ.obj x) := by
      simp only [hL, hΦ]
      simp [twoFibreProductLift_app_obj_fst]
    have h2 : Limits.CategoricalPullback.snd (L.obj x) =
        Limits.CategoricalPullback.snd (Φ.obj x) := by
      simp only [hL, hΦ]
      simp [twoFibreProductLift_app_obj_snd]
    show (⟨Limits.CategoricalPullback.fst (L.obj x),
        Limits.CategoricalPullback.snd (L.obj x),
        Limits.CategoricalPullback.iso (L.obj x)⟩ :
        Limits.CategoricalPullback (f.app t).toFunctor (g.app t).toFunctor) =
      ⟨Limits.CategoricalPullback.fst (Φ.obj x),
        Limits.CategoricalPullback.snd (Φ.obj x),
        Limits.CategoricalPullback.iso (Φ.obj x)⟩
    congr
  have efst : ∀ {X Y : Limits.CategoricalPullback (f.app t).toFunctor
      (g.app t).toFunctor} (h : X = Y),
      (eqToHom h).fst = eqToHom (congrArg Limits.CategoricalPullback.fst h) :=
    fun h => by cases h; rfl
  have esnd : ∀ {X Y : Limits.CategoricalPullback (f.app t).toFunctor
      (g.app t).toFunctor} (h : X = Y),
      (eqToHom h).snd = eqToHom (congrArg Limits.CategoricalPullback.snd h) :=
    fun h => by cases h; rfl
  have hfun : L = Φ := by
    refine CategoryTheory.Functor.ext hobj ?_
    intro X Y φ
    apply Limits.CategoricalPullback.hom_ext
    · erw [Limits.CategoricalPullback.comp_fst, Limits.CategoricalPullback.comp_fst,
        efst, efst]
      rw [show eqToHom (congrArg Limits.CategoricalPullback.fst (hobj X)) =
          𝟙 (Limits.CategoricalPullback.fst (L.obj X)) from rfl,
        show eqToHom (congrArg Limits.CategoricalPullback.fst (hobj Y)).symm =
          𝟙 (Limits.CategoricalPullback.fst (L.obj Y)) from rfl]
      erw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
      exact rfl
    · erw [Limits.CategoricalPullback.comp_snd, Limits.CategoricalPullback.comp_snd,
        esnd, esnd]
      rw [show eqToHom (congrArg Limits.CategoricalPullback.snd (hobj X)) =
          𝟙 (Limits.CategoricalPullback.snd (L.obj X)) from rfl,
        show eqToHom (congrArg Limits.CategoricalPullback.snd (hobj Y)).symm =
          𝟙 (Limits.CategoricalPullback.snd (L.obj Y)) from rfl]
      erw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
      exact rfl
  exact hfun

end HodgeAtoms.Stack
