module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategorySingleFunctorShift

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace HodgeAtoms.Stack

universe w w' t t'

/-- Read the image of an Ext class under an exact functor on single
complexes, including changes of the two coefficients. -/
@[blueprint "HodgeAtoms.Stack.mapExactFunctor_single_component"]
theorem mapExactFunctor_single_component
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasExt.{w} A] [HasExt.{w'} B]
    [HasDerivedCategory.{t} A] [HasDerivedCategory.{t'} B]
    (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {X Y : A} {Z N : B} (k : Z ⟶ G.obj X) (b : G.obj Y ⟶ N) (n : ℕ)
    (z : (DerivedCategory.singleFunctor A 0).obj X ⟶
      (DerivedCategory.singleFunctor A (-(n : ℤ))).obj Y) :
    let e : Ext.{w} X Y n := Ext.homEquiv.symm (z ≫
      ((DerivedCategory.singleFunctors A).shiftIso (n : ℤ) (-(n : ℤ)) 0 (by simp)).inv.app Y)
    let e' : Ext.{w'} Z N n :=
      ((Ext.mk₀ k).comp (e.mapExactFunctor G) (zero_add n)).comp (Ext.mk₀ b) (add_zero n)
    e'.hom =
      (DerivedCategory.singleFunctor B 0).map k ≫
        (G.mapDerivedCategorySingleFunctor 0).inv.app X ≫
        G.mapDerivedCategory.map z ≫
        (G.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app Y ≫
        (DerivedCategory.singleFunctor B (-(n : ℤ))).map b ≫
        ((DerivedCategory.singleFunctors B).shiftIso (n : ℤ) (-(n : ℤ)) 0 (by simp)).inv.app N := by
  intro e e'
  have shift (q s : ℤ) (hs : -q = s) :
      G.mapDerivedCategory.map
          (((DerivedCategory.singleFunctors A).shiftIso s q 0 (by omega)).inv.app Y) ≫
        (G.mapDerivedCategory.commShiftIso s).hom.app ((DerivedCategory.singleFunctor A 0).obj Y) ≫
        ((G.mapDerivedCategorySingleFunctor 0).hom.app Y)⟦s⟧' =
      (G.mapDerivedCategorySingleFunctor q).hom.app Y ≫
        ((DerivedCategory.singleFunctors B).shiftIso s q 0 (by omega)).inv.app (G.obj Y) := by
    subst s
    exact Stacks.MapDerivedCategorySingleShift.map_singleFunctors_shiftIso_inv_comp_commShiftIso_hom
      G q Y
  have hs := shift (-(n : ℤ)) (n : ℤ) (neg_neg _)
  have hn := ((DerivedCategory.singleFunctors B).shiftIso (n : ℤ) (-(n : ℤ)) 0
    (by simp)).inv.naturality b
  have he : e.hom = z ≫
      ((DerivedCategory.singleFunctors A).shiftIso (n : ℤ) (-(n : ℤ)) 0 (by simp)).inv.app Y :=
    Equiv.apply_symm_apply _ _
  dsimp only [e']
  rw [Ext.comp_hom, Ext.comp_hom, Ext.mk₀_hom, Ext.mk₀_hom,
    ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Ext.mapExactFunctor_hom, he]
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]
  have hs' := congrArg (fun f => f ≫ ((DerivedCategory.singleFunctor B 0).map b)⟦(n : ℤ)⟧') hs
  simp only [Category.assoc] at hs'
  erw [hs']
  exact congrArg (fun f => (DerivedCategory.singleFunctor B 0).map k ≫
    (G.mapDerivedCategorySingleFunctor 0).inv.app X ≫ G.mapDerivedCategory.map z ≫
    (G.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app Y ≫ f) hn.symm

end HodgeAtoms.Stack
