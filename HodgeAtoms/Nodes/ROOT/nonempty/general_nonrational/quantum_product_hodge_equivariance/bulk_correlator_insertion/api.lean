module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The bulk correlator insertion is the degree-by-degree rational-to-complex coefficient
extension of the input class. -/
theorem bulkCorrelatorInsertion_eq_def
    (Y : SmoothProjectiveComplexVariety) {J : Type}
    (φ : J → ⨁ r : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r) (t : J) :
    bulkCorrelatorInsertion Y φ t =
      DirectSum.map (fun r =>
        (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).hom.hom.toAddMonoidHom.comp
          (((rationalToComplexBettiCoefficients
              (TopCat.of (ComplexPoint Y.over))).1.2.1 r).hom.toAddMonoidHom.comp
            ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ r).inv.hom.toAddMonoidHom.comp
              (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y.over)) r).hom.hom.toAddMonoidHom)))
        (φ t) := by
  rfl

end HodgeAtoms
