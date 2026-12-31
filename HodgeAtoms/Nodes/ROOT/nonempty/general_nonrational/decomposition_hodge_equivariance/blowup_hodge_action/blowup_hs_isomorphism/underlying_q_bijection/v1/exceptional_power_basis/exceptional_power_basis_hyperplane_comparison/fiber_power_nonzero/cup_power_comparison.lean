module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

public section

open CategoryTheory MonoidalCategory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Under the comparison of the two models of rational singular cohomology, the positive power
`q^(t+1)` defined by repeated right cup product corresponds to the `(t+1)`-st power in the graded
cohomology ring. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.cup_power_comparison"]
theorem rationalCohomologyCupOnHC_pow_comparison (T : TopCat.{0}) (q : Cohomology ℚ T 2) (t : ℕ) :
    let H : ℕ → Type := fun k ↦
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
    DirectSum.of H (2 * (t + 1))
        ((cochainModelComparison ℚ T (2 * (t + 1))).hom
          (localTrivRationalCohomologyPowers T q t)) =
      DirectSum.of H 2 ((cochainModelComparison ℚ T 2).hom q) ^ (t + 1) := by
  intro H
  rw [localTrivRationalCohomologyPowers_apply]
  induction t with
  | zero => exact (pow_one _).symm
  | succ t ih =>
    rw [pow_succ, ← ih, (singularCohomologyCupAlgebra T ℚ).1]
    exact congrArg (DirectSum.of H (2 * (t + 1) + 2))
      (rationalCohomologyTauCetiEquiv_cup T (2 * (t + 1)) 2 _ q)

end HodgeAtoms
