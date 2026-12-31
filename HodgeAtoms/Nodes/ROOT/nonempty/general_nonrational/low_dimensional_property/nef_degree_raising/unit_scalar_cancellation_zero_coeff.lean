module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.zero_bulk_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.unit_scalar_cancellation_zero_integration
import HodgeAtoms.Blueprint.Attr

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- At curve and bulk exponent zero, the restricted coefficient with a unit
first insertion is the canonical Poincare pairing. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.unit_scalar_cancellation_zero_coeff"]
theorem unitScalarCancellation_zero_coeff
    (S : SmoothProjectiveComplexVariety) (s m : ℕ)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces S).1.1)
    (v w : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) :
    restrictedProductCoefficient S s m
      (fun j => complexBettiToTauCeti (TopCat.of (ComplexPoint S.over))
        (restrictedBulkInsertion S s φ j))
      0
      (complexBettiToTauCeti (TopCat.of (ComplexPoint S.over))
        (DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n)
          0 (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint S.over)))))
      (complexBettiToTauCeti (TopCat.of (ComplexPoint S.over)) v)
      (complexBettiToTauCeti (TopCat.of (ComplexPoint S.over)) w) 0 =
        (canonicalPoincarePairing S).1 v w := by
  rw [restrictedProductCoefficient_zero]
  have hnum := degree_zero_primary_correlators S (TopologicalSpace.dim S.over.left)
  rw [hnum.1]
  exact unitScalarCancellation_zero_integration S v w

end HodgeAtoms
