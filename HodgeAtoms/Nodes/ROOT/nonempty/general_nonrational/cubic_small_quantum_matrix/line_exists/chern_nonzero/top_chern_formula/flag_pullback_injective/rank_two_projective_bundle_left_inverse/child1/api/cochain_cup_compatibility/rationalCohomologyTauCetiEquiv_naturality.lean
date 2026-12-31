module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
public import Mathlib.RingTheory.SimpleModule.Basic

public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The chosen rational comparison commutes with pullback. -/
@[blueprint "HodgeAtoms.rationalCohomologyTauCetiEquiv_naturality"]
theorem rationalCohomologyTauCetiEquiv_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (a : Cohomology ℚ Y n) :
    rationalCohomologyTauCetiEquiv X n (cohomologyMap ℚ n f a) =
      TopCat.singularCohomologyMap f n (rationalCohomologyTauCetiEquiv Y n a) :=
  rationalCochainModelComparison_naturality n f a

end HodgeAtoms
