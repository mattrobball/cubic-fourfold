module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.moduleSheafCohomologyComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.moduleSheafCohomologyComparison
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategorySingleFunctorShift
import TauCeti.Algebra.Category.Grp.ForgetCorepresentable

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf

set_option linter.style.haveILetI false in
/-- The module-sheaf comparison in Ext form: for a derived morphism `x` representing the class
`x'` in `Ext^n(unit R, M)`, it is precomposition with the integer-unit map followed by the
image of `x'` under the exact functor forgetting the `R`-module structure. -/
theorem moduleSheafCohomologyComparison_eq_ext
    {C : Type v} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] (R : Sheaf J RingCat.{v})
    [HasDerivedCategory.{w} (SheafOfModules.{v} R)]
    [HasExt.{w} (SheafOfModules.{v} R)]
    [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
    (M : SheafOfModules.{v} R) (n : ℕ)
    (x : (DerivedCategory.singleFunctor (SheafOfModules.{v} R) 0).obj (SheafOfModules.unit R) ⟶
      (DerivedCategory.singleFunctor (SheafOfModules.{v} R) (-(n : ℤ))).obj M)
    (x' : Abelian.Ext.{w} (SheafOfModules.unit R) M n)
    (hx : x = x'.hom ≫
      ((DerivedCategory.singleFunctors (SheafOfModules.{v} R)).shiftIso (n : ℤ) (-(n : ℤ)) 0
        (by simp)).hom.app M) :
    moduleSheafCohomologyComparison R M n x =
      (Abelian.Ext.mk₀
        (((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
          ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ)))
          ((SheafOfModules.toSheaf.{v} R).obj (SheafOfModules.unit R))).symm
          { app := fun V => (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (1 : R.obj.obj V)
            naturality := by
              intro V W f
              ext z
              change z.down • (1 : R.obj.obj W) = (R.obj.map f) (z.down • (1 : R.obj.obj V))
              rw [map_zsmul, map_one] })).comp
        (x'.mapExactFunctor (SheafOfModules.toSheaf.{v} R)) (zero_add n) := by
  let iota : (constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift.{v} ℤ)) ⟶
      (SheafOfModules.toSheaf.{v} R).obj (SheafOfModules.unit R) :=
    ((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
      ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ)))
      ((SheafOfModules.toSheaf.{v} R).obj (SheafOfModules.unit R))).symm
      { app := fun V => (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (1 : R.obj.obj V)
        naturality := by
          intro V W f
          ext z
          change z.down • (1 : R.obj.obj W) = (R.obj.map f) (z.down • (1 : R.obj.obj V))
          rw [map_zsmul, map_one] }
  change moduleSheafCohomologyComparison R M n x =
    (Abelian.Ext.mk₀ iota).comp
      (x'.mapExactFunctor (SheafOfModules.toSheaf.{v} R)) (zero_add n)
  letI : HasDerivedCategory.{v + 1} (Sheaf J AddCommGrpCat.{v}) :=
    HasDerivedCategory.standard (Sheaf J AddCommGrpCat.{v})
  let hB := (DerivedCategory.singleFunctors (SheafOfModules.{v} R)).shiftIso
    (n : ℤ) (-(n : ℤ)) 0 (by simp)
  let hA := (DerivedCategory.singleFunctors (Sheaf J AddCommGrpCat.{v})).shiftIso
    (n : ℤ) (-(n : ℤ)) 0 (by simp)
  have hshift :
      (SheafOfModules.toSheaf.{v} R).mapDerivedCategory.map (hB.hom.app M) ≫
          ((SheafOfModules.toSheaf.{v} R).mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app M ≫
          hA.inv.app ((SheafOfModules.toSheaf.{v} R).obj M) =
        ((SheafOfModules.toSheaf.{v} R).mapDerivedCategory.commShiftIso (n : ℤ)).hom.app
            ((DerivedCategory.singleFunctor (SheafOfModules.{v} R) 0).obj M) ≫
          (((SheafOfModules.toSheaf.{v} R).mapDerivedCategorySingleFunctor 0).hom.app M)⟦(n : ℤ)⟧' := by
    have hc := congrArg (fun t => NatTrans.app t M)
      ((Stacks.MapDerivedCategorySingleShift.mapDerivedCategorySingleFunctorsIso
        (SheafOfModules.toSheaf.{v} R)).hom.comm (n : ℤ) (-(n : ℤ)) 0 (by simp))
    simp only [NatTrans.comp_app, SingleFunctors.postcomp_shiftIso_hom_app,
      Functor.whiskerRight_app,
      Stacks.MapDerivedCategorySingleShift.precomp_shiftIso_hom_app,
      Stacks.MapDerivedCategorySingleShift.mapDerivedCategorySingleFunctorsIso_hom_hom_app] at hc
    dsimp only [hA, hB] at hc ⊢
    have cancel : ∀ {A₀ B₀ C₀ D₀ E₀ : DerivedCategory (Sheaf J AddCommGrpCat.{v})}
        {h : A₀ ⟶ B₀} {i : B₀ ⟶ A₀} {m : A₀ ⟶ E₀} {p : E₀ ⟶ D₀}
        {q : D₀ ⟶ C₀} {f : B₀ ⟶ C₀} {c : C₀ ⟶ D₀},
        h ≫ i = 𝟙 A₀ → c ≫ q = 𝟙 C₀ → (i ≫ m) ≫ p = f ≫ c →
        m ≫ p ≫ q = h ≫ f := by
      intro A₀ B₀ C₀ D₀ E₀ h i m p q f c hh hcq hcomm
      symm
      calc
        h ≫ f = h ≫ ((f ≫ c) ≫ q) := by rw [Category.assoc, hcq, Category.comp_id]
        _ = h ≫ (((i ≫ m) ≫ p) ≫ q) := by rw [hcomm]
        _ = (((h ≫ (i ≫ m)) ≫ p) ≫ q) := by simp only [← Category.assoc]
        _ = ((m ≫ p) ≫ q) := by
              rw [← Category.assoc, hh, Category.id_comp]
        _ = m ≫ p ≫ q := by rw [Category.assoc]
    exact cancel
      (Iso.hom_inv_id_app
        ((SheafOfModules.toSheaf.{v} R).mapDerivedCategory.commShiftIso (n : ℤ))
        ((DerivedCategory.singleFunctor (SheafOfModules.{v} R) 0).obj M))
      (Iso.hom_inv_id_app
        ((DerivedCategory.singleFunctors (Sheaf J AddCommGrpCat.{v})).shiftIso
          (n : ℤ) (-(n : ℤ)) 0 (by simp))
        ((SheafOfModules.toSheaf.{v} R).obj M))
      hc
  apply Abelian.Ext.ext
  have hL : (moduleSheafCohomologyComparison R M n x).hom =
      ((DerivedCategory.singleFunctor (Sheaf J AddCommGrpCat.{v}) 0).map iota ≫
        ((SheafOfModules.toSheaf.{v} R).mapDerivedCategorySingleFunctor 0).inv.app
            (SheafOfModules.unit R) ≫
        (SheafOfModules.toSheaf.{v} R).mapDerivedCategory.map x ≫
        ((SheafOfModules.toSheaf.{v} R).mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app M ≫
        hA.inv.app ((SheafOfModules.toSheaf.{v} R).obj M)) := by
    dsimp only [moduleSheafCohomologyComparison, Abelian.Ext.hom]
    simp only [Equiv.apply_symm_apply]
    rfl
  have hR : ((Abelian.Ext.mk₀ iota).comp
        (x'.mapExactFunctor (SheafOfModules.toSheaf.{v} R)) (zero_add n)).hom =
      ((DerivedCategory.singleFunctor (Sheaf J AddCommGrpCat.{v}) 0).map iota ≫
        ((SheafOfModules.toSheaf.{v} R).mapDerivedCategorySingleFunctor 0).inv.app
            (SheafOfModules.unit R) ≫
        x'.hom.map (SheafOfModules.toSheaf.{v} R).mapDerivedCategory ≫
        (((SheafOfModules.toSheaf.{v} R).mapDerivedCategorySingleFunctor 0).hom.app M)⟦(n : ℤ)⟧') := by
    rw [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, Abelian.Ext.mapExactFunctor_hom]
    simp only [ShiftedHom.mk₀_comp]
  rw [hL, hR, hx]
  rw [Functor.map_comp]
  simp only [Category.assoc]
  rw [hshift]
  simp only [ShiftedHom.map, Category.assoc]

end HodgeAtoms.Stack
