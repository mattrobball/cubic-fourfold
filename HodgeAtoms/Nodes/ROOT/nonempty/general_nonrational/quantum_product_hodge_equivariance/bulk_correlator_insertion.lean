module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The complex total Betti class of a rational Betti class, through the coefficient extension
used by `bulkCorrelatorCoefficient` for its insertions. -/
@[blueprint "bulk_correlator_insertion"]
noncomputable def bulkCorrelatorInsertion
    (Y : SmoothProjectiveComplexVariety) {J : Type}
    (φ : J → ⨁ r : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r) (t : J) :
    ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) :=
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let HC := fun r => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
  let extend : (⨁ r : ℕ, Singular.Cohomology ℚ T r) →+ (⨁ r : ℕ, HC r) :=
    DirectSum.map fun r =>
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).hom.hom.toAddMonoidHom.comp
        (((rationalToComplexBettiCoefficients T).1.2.1 r).hom.toAddMonoidHom.comp
          ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ r).inv.hom.toAddMonoidHom.comp
            (cochainModelComparison ℚ T r).hom.hom.toAddMonoidHom))
  extend (φ t)

end HodgeAtoms
