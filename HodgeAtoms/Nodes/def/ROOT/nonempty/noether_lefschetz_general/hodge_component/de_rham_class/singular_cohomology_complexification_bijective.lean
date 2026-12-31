module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.singular_cohomology_complexification
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

open AlgebraicTopology CategoryTheory
open scoped TensorProduct

/-- Finite-dimensional real singular homology implies that complexification commutes with
singular cohomology. -/
@[blueprint "singular_cohomology_complexification_bijective"]
theorem HodgeAtoms.singularCohomologyComplexification_bijective (X : TopCat) (k : ℕ)
    [FiniteDimensional ℝ (((singularHomologyFunctor (ModuleCat ℝ) k).obj
      (ModuleCat.of ℝ ℝ)).obj X)] :
    Function.Bijective (HodgeAtoms.singularCohomologyComplexification X k) := by
  let V := ((singularHomologyFunctor (ModuleCat ℝ) k).obj (ModuleCat.of ℝ ℝ)).obj X
  let equiv := (TensorProduct.isBaseChange ℝ V ℂ).toDualBaseChange
  let extend : ℂ ⊗[ℝ] Module.Dual ℝ V →ₗ[ℂ] (V →ₗ[ℝ] ℂ) :=
    ((Algebra.linearMap ℝ ℂ).compRight ℝ).liftBaseChange ℂ
  have heq : (LinearMap.liftBaseChangeEquiv ℂ).toLinearMap.comp extend = equiv.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c f
    apply (TensorProduct.isBaseChange ℝ V ℂ).algHom_ext
    intro v
    rw [LinearEquiv.coe_toLinearMap, IsBaseChange.toDualBaseChange_tmul]
    change ((extend (c ⊗ₜ[ℝ] f)).liftBaseChange ℂ) (1 ⊗ₜ[ℝ] v) = _
    rw [LinearMap.liftBaseChange_one_tmul]
    rfl
  let _ : Injective (ModuleCat.of ℝ ℝ) :=
    Module.injective_object_of_injective_module ℝ ℝ
      (inj := Module.injective_of_isSemisimpleRing ℝ ℝ)
  let _ : Injective (ModuleCat.of ℂ ℂ) :=
    Module.injective_object_of_injective_module ℂ ℂ
      (inj := Module.injective_of_isSemisimpleRing ℂ ℂ)
  let realKronecker := (X.singularKroneckerEquiv
    (R := ModuleCat.of ℝ ℝ) (M := ModuleCat.of ℝ ℝ) ℝ k).trans ModuleCat.homLinearEquiv
  let complexKronecker := (X.singularKroneckerEquiv
    (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ k).trans ModuleCat.homLinearEquiv
  let dualBaseChange := Module.Dual.congr (X.singularHomologyBaseChangeEquiv ℝ ℂ k)
  change Function.Bijective (complexKronecker.symm.toLinearMap.comp
    (dualBaseChange.toLinearMap.comp
      (((LinearMap.liftBaseChangeEquiv ℂ).toLinearMap.comp extend).comp
        (realKronecker.baseChange ℝ ℂ _ _).toLinearMap)))
  rw [heq]
  exact complexKronecker.symm.bijective.comp
    (dualBaseChange.bijective.comp (equiv.bijective.comp
      (realKronecker.baseChange ℝ ℂ _ _).bijective))
