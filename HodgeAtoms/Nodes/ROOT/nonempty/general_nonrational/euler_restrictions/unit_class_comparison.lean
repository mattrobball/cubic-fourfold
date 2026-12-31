module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiCompare

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

/-- The degree-zero unit class with lifted coefficients, read through the lifted-coefficient
comparison `singularCochainULiftIso` (def.singular_cohomology_coefficient_change.ulift_comparison)
and its cohomology-level form `actualComplexPointSingularCohomologyULiftIso`, followed by the
Betti cochain comparison `complexBettiCompare` (induced by `bettiHcCochainIso`), is the unit class
of `H⁰(Y(ℂ);ℂ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.unit_class_comparison"]
theorem unitClass_comparison (Y : SmoothProjectiveComplexVariety) :
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ 0).toLinearEquiv.trans
        (complexBettiCompare T 0))
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
          (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
            (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))) =
      Singular.cohomologyUnitZero ℂ T := by
  intro T
  rw [actualComplexPointSingularCohomologyULiftIso_eq_mapIso, complexBettiCompare.eq_def]
  let e := (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
    (singularCochainULiftIso ℂ T).1
  exact (congrArg (cochainModelComparison ℂ T 0).symm.toLinearEquiv
    (e.toLinearEquiv.apply_symm_apply (TopCat.singularCohomologyZeroOne (k := ℂ) T))).trans
      (cochainModelComparison_symm_singularCohomologyZeroOne ℂ T)

end HodgeAtoms
