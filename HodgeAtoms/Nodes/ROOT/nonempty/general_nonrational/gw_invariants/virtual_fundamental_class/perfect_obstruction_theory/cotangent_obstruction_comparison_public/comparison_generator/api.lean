module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.moduleSheafCohomologyComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.moduleSheafCohomologyComparison

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Sheafification
import TauCeti.Algebra.Category.Grp.ForgetCorepresentable

public section

open CategoryTheory CategoryTheory.Abelian

namespace HodgeAtoms.Stack

universe v w

/-- Exhibit the generator in the sheaf comparison, uniformly in the
module and degree, with its value on the integer one. -/
@[blueprint "HodgeAtoms.Stack.moduleSheafCohomologyComparison_generator"]
theorem moduleSheafCohomologyComparison_generator
    {C : Type v} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] (R : Sheaf J RingCat.{v})
    [HasDerivedCategory.{w} (SheafOfModules.{v} R)] :
    letI : HasExt.{v} (Sheaf J AddCommGrpCat.{v}) := hasExt_of_enoughInjectives _
    letI : HasDerivedCategory.{v + 1} (Sheaf J AddCommGrpCat.{v}) := HasDerivedCategory.standard _
    let Z := AddCommGrpCat.of (ULift.{v} ℤ)
    let U := SheafOfModules.toSheaf.{v} R
    ∃ a : (constantSheaf J AddCommGrpCat.{v}).obj Z ⟶ U.obj (SheafOfModules.unit R),
      (∀ W, (((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
        ((Functor.const Cᵒᵖ).obj Z) _ a).app W) (ULift.up 1) = (1 : R.obj.obj W)) ∧
      ∀ (M : SheafOfModules.{v} R) (n : ℕ)
        (x : (DerivedCategory.singleFunctor _ 0).obj (SheafOfModules.unit R) ⟶
          (DerivedCategory.singleFunctor _ (-(n : ℤ))).obj M),
        moduleSheafCohomologyComparison R M n x =
          Ext.homEquiv.symm (((DerivedCategory.singleFunctor _ 0).map a ≫
            (U.mapDerivedCategorySingleFunctor 0).inv.app _ ≫ U.mapDerivedCategory.map x ≫
            (U.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app M) ≫
            ((DerivedCategory.singleFunctors _).shiftIso (n : ℤ) (-(n : ℤ)) 0
              (by simp)).inv.app (U.obj M)) := by
  intro Z U
  letI : HasExt.{v} (Sheaf J AddCommGrpCat.{v}) := hasExt_of_enoughInjectives _
  letI : HasDerivedCategory.{v + 1} (Sheaf J AddCommGrpCat.{v}) := HasDerivedCategory.standard _
  let a : (Functor.const Cᵒᵖ).obj Z ⟶ (U.obj (SheafOfModules.unit R)).obj :=
    { app := fun V => (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (1 : R.obj.obj V)
      naturality := by
        intro V W f
        ext z
        change z.down • (1 : R.obj.obj W) = (R.obj.map f) (z.down • (1 : R.obj.obj V))
        rw [map_zsmul, map_one] }
  refine ⟨((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv _ _).symm a, ?_, ?_⟩
  · intro W
    rw [Equiv.apply_symm_apply]
    exact AddCommGrpCat.uliftZMultiplesAddEquiv_symm_apply_one _
  · intro M n x
    simp only [Category.assoc]
    rfl

end HodgeAtoms.Stack
