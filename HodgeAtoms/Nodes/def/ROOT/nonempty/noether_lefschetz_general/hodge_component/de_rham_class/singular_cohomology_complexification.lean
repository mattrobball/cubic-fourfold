module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Singular.Coefficients.BaseChange

@[expose] public section

open CategoryTheory
open AlgebraicTopology
open scoped TensorProduct

/-- Extension from real to complex coefficients on singular cohomology. On the duals of
singular homology, a pure tensor sends a real homology class `v` to `c • f v`. -/
@[blueprint "singular_cohomology_complexification"]
noncomputable def HodgeAtoms.singularCohomologyComplexification (X : TopCat) (k : ℕ) :
    ℂ ⊗[ℝ] X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k →ₗ[ℂ]
      X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k := by
  letI : Injective (ModuleCat.of ℝ ℝ) :=
    Module.injective_object_of_injective_module ℝ ℝ
      (inj := Module.injective_of_isSemisimpleRing ℝ ℝ)
  letI : Injective (ModuleCat.of ℂ ℂ) :=
    Module.injective_object_of_injective_module ℂ ℂ
      (inj := Module.injective_of_isSemisimpleRing ℂ ℂ)
  let realKronecker := (X.singularKroneckerEquiv
    (R := ModuleCat.of ℝ ℝ) (M := ModuleCat.of ℝ ℝ) ℝ k).trans ModuleCat.homLinearEquiv
  let complexKronecker := (X.singularKroneckerEquiv
    (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ k).trans ModuleCat.homLinearEquiv
  let homologyBaseChange := X.singularHomologyBaseChangeEquiv ℝ ℂ k
  let extend := ((Algebra.linearMap ℝ ℂ).compRight ℝ (M := ((singularHomologyFunctor (ModuleCat ℝ) k).obj
    (ModuleCat.of ℝ ℝ)).obj X)).liftBaseChange ℂ
  exact complexKronecker.symm.toLinearMap.comp
    ((Module.Dual.congr homologyBaseChange).toLinearMap.comp
      ((LinearMap.liftBaseChangeEquiv ℂ).toLinearMap.comp
        (extend.comp (realKronecker.baseChange ℝ ℂ _ _).toLinearMap)))
