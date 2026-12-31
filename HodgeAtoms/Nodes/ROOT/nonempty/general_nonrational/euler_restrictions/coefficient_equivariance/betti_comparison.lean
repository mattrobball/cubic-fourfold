module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Henselian
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

/-- The comparison from the complexification of total rational singular cohomology of `Y(ℂ)` to
total complex singular cohomology, in three steps. Degreewise rational HodgeConjecture
cohomology is lifted to Tau Ceti cohomology with `ULift ℚ` coefficients via the inverse of
`bettiHcCochainIso` over `ℚ` (`betti_hc_cochain_iso`, identity on cochains) followed by the
inverse of `actualComplexPointSingularCohomologyULiftIso` over `ℚ`; the base change to `ℂ`
is then identified with total lifted complex Tau Ceti cohomology by
`smoothProjectiveTotalBettiCoefficientComparison`; and degreewise lifted complex Tau Ceti
cohomology returns to HodgeConjecture complex cohomology via `complexPointULiftToBetti`.
Its degreewise comparison agrees with the chosen cochain comparison by
`complexBettiCompare_eq_choose`.

Specialisation to `ℂ` is intentional: the map is the `ℚ`-to-`ℂ` base change with the
complex-point total comparison needed by the parent `coefficient_equivariance` node;
`ULift.{0}` keeps coefficients in universe `0` for `TopCat.{0}`, as in the sibling nodes. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison"]
noncomputable def eulerBettiComparison (Y : SmoothProjectiveComplexVariety) :
    (ℂ ⊗[ℚ] (⨁ r : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r : Type))) ≃ₗ[ℂ]
      ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n :=
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let liftRational := DirectSum.congrLinearEquiv fun r : ℕ =>
    let rawToTauCeti :=
      (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) r).mapIso
        (bettiHcCochainIso ℚ T).symm
    rawToTauCeti.toLinearEquiv.trans
      (actualComplexPointSingularCohomologyULiftIso Y.over ℚ r).symm.toLinearEquiv
  ((liftRational.baseChange ℚ ℂ _ _).trans
    (smoothProjectiveTotalBettiCoefficientComparison Y.over).1).trans (complexPointULiftToBetti Y.over)

end HodgeAtoms
