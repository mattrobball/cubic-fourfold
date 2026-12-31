module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.AlgebraicTopology.Cohomology.Basic

@[expose] public section

open CategoryTheory

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- For a compact Hausdorff space charted on a finite-dimensional real normed space, the rational
and complex singular cohomology have the same dimension in every degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_cohomology.rational_complex_finrank"]
theorem singularCohomology_finrank_rat_eq_complex
    (T : Type) [TopologicalSpace T] [T2Space T] [CompactSpace T]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E T] (n : ℕ) :
    Module.finrank ℚ ((TopCat.of T).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) =
      Module.finrank ℂ
        ((TopCat.of T).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n) := by
  let d := Module.finrank ℝ E
  let eE : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  letI : ChartedSpace (EuclideanSpace ℝ (Fin d)) E :=
    eE.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  letI : ChartedSpace (EuclideanSpace ℝ (Fin d)) T :=
    ChartedSpace.comp (EuclideanSpace ℝ (Fin d)) E T
  obtain ⟨⟨e, -⟩, -, -⟩ := (complexCoefficients T n).2.2.2.2 d
  let eQ := ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
    (singularCochainULiftIso ℚ (TopCat.of T)).1).toLinearEquiv
  let eC := ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
    (singularCochainULiftIso ℂ (TopCat.of T)).1).toLinearEquiv
  exact eQ.finrank_eq.symm.trans (Module.finrank_baseChange.symm.trans (e.finrank_eq.trans eC.finrank_eq))

end HodgeAtoms
