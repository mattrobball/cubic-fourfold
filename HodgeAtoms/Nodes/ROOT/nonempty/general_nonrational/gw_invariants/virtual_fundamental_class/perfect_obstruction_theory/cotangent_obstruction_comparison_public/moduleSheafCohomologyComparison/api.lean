module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.moduleSheafCohomologyComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.moduleSheafCohomologyComparison

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

/-- `moduleSheafCohomologyComparison` is additive in the derived morphism argument. -/
theorem moduleSheafCohomologyComparison_add
    {C : Type v} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] (R : Sheaf J RingCat.{v})
    [HasDerivedCategory.{w} (SheafOfModules.{v} R)]
    (M : SheafOfModules.{v} R) (n : ℕ)
    (x y : (DerivedCategory.singleFunctor (SheafOfModules.{v} R) 0).obj (SheafOfModules.unit R) ⟶
      (DerivedCategory.singleFunctor (SheafOfModules.{v} R) (-(n : ℤ))).obj M) :
    letI : HasExt.{v} (Sheaf J AddCommGrpCat.{v}) := hasExt_of_enoughInjectives _
    moduleSheafCohomologyComparison R M n (x + y) =
      moduleSheafCohomologyComparison R M n x + moduleSheafCohomologyComparison R M n y := by
  let _ : HasExt.{v} (Sheaf J AddCommGrpCat.{v}) := hasExt_of_enoughInjectives _
  let _ : HasDerivedCategory.{v + 1} (Sheaf J AddCommGrpCat.{v}) := HasDerivedCategory.standard _
  apply Abelian.Ext.homEquiv.injective
  dsimp only [moduleSheafCohomologyComparison]
  change Abelian.Ext.homEquiv (Abelian.Ext.homEquiv.symm _) =
    Abelian.Ext.hom (_ + _)
  rw [Equiv.apply_symm_apply, Abelian.Ext.add_hom]
  change _ = Abelian.Ext.homEquiv (Abelian.Ext.homEquiv.symm _) +
    Abelian.Ext.homEquiv (Abelian.Ext.homEquiv.symm _)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]

/-- `moduleSheafCohomologyComparison` is natural in the module argument: composing the
derived morphism with the single-complex image of a module map `μ` corresponds under the
comparison to applying `H(μ)`. -/
theorem moduleSheafCohomologyComparison_naturality
    {C : Type v} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] (R : Sheaf J RingCat.{v})
    [HasDerivedCategory.{w} (SheafOfModules.{v} R)]
    (M M' : SheafOfModules.{v} R) (μ : M ⟶ M') (n : ℕ)
    (x : (DerivedCategory.singleFunctor (SheafOfModules.{v} R) 0).obj (SheafOfModules.unit R) ⟶
      (DerivedCategory.singleFunctor (SheafOfModules.{v} R) (-(n : ℤ))).obj M) :
    letI : HasExt.{v} (Sheaf J AddCommGrpCat.{v}) := hasExt_of_enoughInjectives _
    moduleSheafCohomologyComparison R M' n
        (x ≫ (DerivedCategory.singleFunctor (SheafOfModules.{v} R) (-(n : ℤ))).map μ) =
      Sheaf.H.map ((SheafOfModules.toSheaf R).map μ) n
        (moduleSheafCohomologyComparison R M n x) := by
  let _ : HasExt.{v} (Sheaf J AddCommGrpCat.{v}) := hasExt_of_enoughInjectives _
  let _ : HasDerivedCategory.{v + 1} (Sheaf J AddCommGrpCat.{v}) := HasDerivedCategory.standard _
  apply Abelian.Ext.homEquiv.injective
  dsimp only [moduleSheafCohomologyComparison]
  rw [Equiv.apply_symm_apply, Sheaf.H.map_apply]
  simp only [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, Equiv.apply_symm_apply,
    ShiftedHom.comp_mk₀]
  rw [Functor.map_comp]
  have h1 := ((SheafOfModules.toSheaf R).mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.naturality μ
  have h2 := ((DerivedCategory.singleFunctors (Sheaf J AddCommGrpCat)).shiftIso (n : ℤ) (-(n : ℤ)) 0
    (by simp)).inv.naturality ((SheafOfModules.toSheaf R).map μ)
  simp only [Functor.comp_map] at h1 h2
  have h2' : (DerivedCategory.singleFunctor (Sheaf J AddCommGrpCat) (-(n : ℤ))).map
        ((SheafOfModules.toSheaf R).map μ) ≫
      ((DerivedCategory.singleFunctors (Sheaf J AddCommGrpCat)).shiftIso (n : ℤ) (-(n : ℤ)) 0
        (by simp)).inv.app ((SheafOfModules.toSheaf R).obj M') =
    ((DerivedCategory.singleFunctors (Sheaf J AddCommGrpCat)).shiftIso (n : ℤ) (-(n : ℤ)) 0
        (by simp)).inv.app ((SheafOfModules.toSheaf R).obj M) ≫
      (DerivedCategory.singleFunctor (Sheaf J AddCommGrpCat) 0).map
        ((SheafOfModules.toSheaf R).map μ)⟦(n : ℤ)⟧' := h2
  have h1n := congrArg (· ≫ ((DerivedCategory.singleFunctors (Sheaf J AddCommGrpCat)).shiftIso
    (n : ℤ) (-(n : ℤ)) 0 (by simp)).inv.app ((SheafOfModules.toSheaf R).obj M')) h1
  simp only [Category.assoc] at h1n ⊢
  rw [h1n, h2']

end HodgeAtoms.Stack
