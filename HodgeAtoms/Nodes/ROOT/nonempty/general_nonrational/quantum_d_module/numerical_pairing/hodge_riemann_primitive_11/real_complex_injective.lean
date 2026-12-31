module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.injective

public section

open CategoryTheory

namespace HodgeAtoms

/-- Complexification of real singular cohomology in degree two is injective. -/
@[blueprint "HodgeAtoms.hodgeRiemannPrimitive11_realComplex_injective"]
theorem hodgeRiemannPrimitive11_realComplex_injective
    (X : TopCat.{0})
    (c : X.singularCohomology
        (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2 →
      X.singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (hc : ∀ v, c v =
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
        (HodgeAtoms.singularCochainULiftIso ℂ X).1).hom
        ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 2
          (((HomologicalComplex.homologyFunctor (ModuleCat ℝ) (ComplexShape.up ℕ) 2).mapIso
            (HodgeAtoms.singularCochainULiftIso ℝ X).1).inv v))) :
    ∀ h : X.singularCohomology
        (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2, c h = 0 → h = 0 := by
  intro h hh
  rw [hc] at hh
  let eR := (HomologicalComplex.homologyFunctor (ModuleCat ℝ) (ComplexShape.up ℕ) 2).mapIso
    (singularCochainULiftIso ℝ X).1
  let eC := (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
    (singularCochainULiftIso ℂ X).1
  apply (ModuleCat.mono_iff_injective eR.inv).mp inferInstance
  rw [map_zero]
  apply singularCoefficientChange_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective X 2
  rw [map_zero]
  apply (ModuleCat.mono_iff_injective eC.hom).mp inferInstance
  exact hh.trans (map_zero eC.hom.hom).symm

end HodgeAtoms
