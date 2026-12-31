module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class

public section

open CategoryTheory TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Applying `singularToConstantSheafCohomology` to the integral first Chern class returns
the exponential Chern class postcomposed with the constant-sheaf map induced by
`AddEquiv.ulift : ULift ℤ ≃+ ℤ`. -/
theorem singularToConstantSheafCohomology_integralFirstChernClass {n : ℕ} (Y : Type)
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (E : Y → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
    [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin n → ℂ)] :
    SheafSingular.singularToConstantSheafCohomology n Y 2 (integralFirstChernClass n Y E) =
      (Abelian.Ext.mk₀ ((TopCat.Sheaf.constantFunctor (TopCat.of Y)).map
        (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom)).postcomp _ (add_zero 2)
        (exponentialChernClass n Y E) := by
  let ι : TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of (ULift ℤ)) ⟶
      TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ) :=
    (TopCat.Sheaf.constantFunctor (TopCat.of Y)).map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
  let e : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of Y) 2 ≃+
      CategoryTheory.Sheaf.H (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) 2 :=
    AddEquiv.ofBijective (SheafSingular.singularToConstantSheafCohomology n Y 2)
      (SheafSingular.singularToConstantSheafCohomology_bijective n Y 2)
  let y : CategoryTheory.Sheaf.H (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) 2 :=
    (Abelian.Ext.mk₀ ι).postcomp _ (add_zero 2) (exponentialChernClass n Y E)
  have hy : integralFirstChernClass n Y E = e.symm y := rfl
  rw [hy]
  exact AddEquiv.apply_symm_apply e y

end HodgeAtoms
