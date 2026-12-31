module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.SingleShiftTransfer
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategorySingleFunctorShift

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms
universe u v w u' v' w' t t'

/-- Exact transport of an Ext class represented by a map to a single complex. -/
theorem mapExactFunctor_singleRepresentative
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{t} C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] [HasDerivedCategory.{t'} D]
    (pb : C ⥤ D) [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
    {ZP TP : C} {Z' TP' : D} (c0 : Z' ⟶ pb.obj ZP) (compθ : pb.obj TP ⟶ TP')
    {n : ℕ} (c : Abelian.Ext.{w} ZP TP n)
    (y : (DerivedCategory.singleFunctor C 0).obj ZP ⟶
      (DerivedCategory.singleFunctor C (-(n : ℤ))).obj TP)
    (hy : y ≫ ((DerivedCategory.singleFunctors C).shiftIso (n : ℤ) (-(n : ℤ)) 0
      (add_neg_cancel _)).inv.app TP = c.hom) :
    (((Abelian.Ext.mk₀ c0).comp (Abelian.Ext.mapExactFunctor pb c) (zero_add n)).comp
        (Abelian.Ext.mk₀ compθ) (add_zero n)).hom =
      (DerivedCategory.singleFunctor D 0).map c0 ≫ (pb.mapDerivedCategorySingleFunctor 0).inv.app ZP ≫
        pb.mapDerivedCategory.map y ≫ (pb.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app TP ≫
        (DerivedCategory.singleFunctor D (-(n : ℤ))).map compθ ≫
        ((DerivedCategory.singleFunctors D).shiftIso (n : ℤ) (-(n : ℤ)) 0
          (add_neg_cancel _)).inv.app TP' := by
  let F := pb.mapDerivedCategory
  let SP0 := DerivedCategory.singleFunctor C 0
  let SP'0 := DerivedCategory.singleFunctor D 0
  let SP'm := DerivedCategory.singleFunctor D (-(n : ℤ))
  let shP := ((DerivedCategory.singleFunctors C).shiftIso
    (n : ℤ) (-(n : ℤ)) 0 (add_neg_cancel _))
  let shP' := ((DerivedCategory.singleFunctors D).shiftIso
    (n : ℤ) (-(n : ℤ)) 0 (add_neg_cancel _))
  have hExt : (((Abelian.Ext.mk₀ c0).comp (Abelian.Ext.mapExactFunctor pb c) (zero_add n)).comp
        (Abelian.Ext.mk₀ compθ) (add_zero n)).hom =
      SP'0.map c0 ≫ (pb.mapDerivedCategorySingleFunctor 0).inv.app ZP ≫
        F.map (Abelian.Ext.hom c) ≫
        (F.commShiftIso (n : ℤ)).hom.app (SP0.obj TP) ≫
        ((pb.mapDerivedCategorySingleFunctor 0).hom.app TP)⟦(n : ℤ)⟧' ≫
        ((SP'0.map compθ)⟦(n : ℤ)⟧') := by
    have post {U V W : D}
        (e : Abelian.Ext.{w'} U V n) (f : V ⟶ W) :
        (e.comp (Abelian.Ext.mk₀ f) (add_zero n)).hom =
          e.hom ≫ ((DerivedCategory.singleFunctor _ 0).map f)⟦(n : ℤ)⟧' := by
      rw [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShiftedHom.comp_mk₀]
    erw [post, Stacks.DerivedCategoryExt.mk₀_comp_hom, Abelian.Ext.mapExactFunctor_hom]
    simp only [ShiftedHom.map, Category.assoc]
    rfl
  have hshift :
      F.map (shP.inv.app TP) ≫ (F.commShiftIso (n : ℤ)).hom.app (SP0.obj TP) ≫
        ((pb.mapDerivedCategorySingleFunctor 0).hom.app TP)⟦(n : ℤ)⟧' =
      (pb.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app TP ≫ shP'.inv.app (pb.obj TP) := by
    have aux (r s : ℤ) (hrs : r + s = 0) :
        F.map (((DerivedCategory.singleFunctors _).shiftIso r s 0 hrs).inv.app TP) ≫
        (F.commShiftIso r).hom.app (SP0.obj TP) ≫
          ((pb.mapDerivedCategorySingleFunctor 0).hom.app TP)⟦r⟧' =
        (pb.mapDerivedCategorySingleFunctor s).hom.app TP ≫
          ((DerivedCategory.singleFunctors _).shiftIso r s 0 hrs).inv.app (pb.obj TP) := by
      have hr : r = -s := by omega
      subst r
      exact Stacks.MapDerivedCategorySingleShift.map_singleFunctors_shiftIso_inv_comp_commShiftIso_hom pb s TP
    exact aux _ _ (add_neg_cancel _)
  have hnat :
      shP'.inv.app (pb.obj TP) ≫ ((SP'0.map compθ)⟦(n : ℤ)⟧') =
      SP'm.map compθ ≫ shP'.inv.app TP' := by
    have h := shP'.inv.naturality compθ
    exact h.symm
  rw [hExt, ← hy, Functor.map_comp]
  rw [Category.assoc]
  have hs := congrArg (fun z => z ≫ ((SP'0.map compθ)⟦(n : ℤ)⟧')) hshift
  simp only [Category.assoc] at hs
  erw [hs, hnat]

end HodgeAtoms
