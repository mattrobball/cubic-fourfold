module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients_of_isManifold
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.AlgebraicTopology.Cohomology.Basic

public section

open CategoryTheory
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- For a compact Hausdorff smooth manifold without boundary, modelled on a
finite-dimensional real normed space, the rational and complex singular
cohomology have the same dimension in every degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_cohomology.rational_complex_finrank_of_isManifold"]
theorem singularCohomology_finrank_rat_eq_complex_of_isManifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (T : Type) [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace H T] [IsManifold I ∞ T] (n : ℕ) :
    Module.finrank ℚ ((TopCat.of T).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) =
      Module.finrank ℂ
        ((TopCat.of T).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n) := by
  obtain ⟨⟨e, -⟩, -, -⟩ := (complexCoefficients_of_isManifold I T n).2.2.2.2
  let eQ := ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
    (singularCochainULiftIso ℚ (TopCat.of T)).1).toLinearEquiv
  let eC := ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
    (singularCochainULiftIso ℂ (TopCat.of T)).1).toLinearEquiv
  exact eQ.finrank_eq.symm.trans (Module.finrank_baseChange.symm.trans (e.finrank_eq.trans eC.finrank_eq))

end HodgeAtoms
