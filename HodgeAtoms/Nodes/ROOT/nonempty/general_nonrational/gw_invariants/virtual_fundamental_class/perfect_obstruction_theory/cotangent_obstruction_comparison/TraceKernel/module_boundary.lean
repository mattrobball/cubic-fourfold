module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Chart.moduleSheafCohomologyComparisonExt.api
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.SingleShiftTransfer

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf
universe v w

/-- Forgetting module structure carries the connecting class of a section
to the product of the underlying section with the extension of abelian sheaves. -/
theorem moduleSheafCohomologyComparison_boundary
    {C : Type v} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] (R : Sheaf J RingCat.{v})
    [HasDerivedCategory.{w} (SheafOfModules.{v} R)]
    [HasExt.{w} (SheafOfModules.{v} R)]
    [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
    {E : ShortComplex (SheafOfModules.{v} R)} (hE : E.ShortExact)
    (σ : SheafOfModules.unit R ⟶ E.X₃) :
    let U := SheafOfModules.toSheaf.{v} R
    let S := DerivedCategory.singleFunctor (SheafOfModules.{v} R) 0
    let t := ((DerivedCategory.singleFunctors (SheafOfModules.{v} R)).shiftIso
      (1 : ℤ) (-1) 0 (by decide)).hom.app E.X₁
    moduleSheafCohomologyComparison R E.X₁ 1 ((S.map σ ≫ hE.singleδ) ≫ t) =
      (moduleSheafCohomologyComparison R E.X₃ 0 (S.map σ)).comp
        (hE.map_of_exact U).extClass (zero_add 1) := by
  intro U S t
  have hz := moduleSheafCohomologyComparison_eq_ext R E.X₃ 0 (S.map σ)
    (Abelian.Ext.mk₀ σ) (by
      simp [ShiftedHom.mk₀, S, shiftFunctorZero'_eq_shiftFunctorZero])
  refine (moduleSheafCohomologyComparison_eq_ext R E.X₁ 1 _
    ((Abelian.Ext.mk₀ σ).comp hE.extClass (zero_add 1)) ?_).trans ?_
  · rw [Stacks.DerivedCategoryExt.mk₀_comp_hom, hE.extClass_hom]
    rfl
  rw [hz, Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_extClass]
  exact (Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (by decide)).symm

end HodgeAtoms.Stack
