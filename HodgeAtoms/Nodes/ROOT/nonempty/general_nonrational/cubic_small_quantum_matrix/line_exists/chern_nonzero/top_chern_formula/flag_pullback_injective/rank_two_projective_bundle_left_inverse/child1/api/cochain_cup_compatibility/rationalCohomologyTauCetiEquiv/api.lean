module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv

public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The chosen rational comparison applied to a class is the cochain model comparison applied
to it. -/
theorem rationalCohomologyTauCetiEquiv_apply (T : TopCat.{0}) (n : ℕ)
    (x : Cohomology ℚ T n) :
    rationalCohomologyTauCetiEquiv T n x =
      (cochainModelComparison ℚ T n).hom x := by
  rfl

end HodgeAtoms
