module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing

public section

open AlgebraicTopology

namespace HodgeAtoms

/-- Changing a rational singular cohomology class to complex coefficients commutes with evaluation
on a rational singular homology class using the mixed Kronecker pairing. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.pairing_compatibility"]
theorem liebermanRationalStructurePairingCompatibility (T : TopCat.{0}) (n : ℕ)
    (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n)
    (c : Singular.Homology ℚ T n) :
    mixedKroneckerPairing ℂ T n (rationalToComplexCohomology T n x) c =
      (mixedKroneckerPairing ℚ T n x c : ℂ) := by
  rw [ChernPairing.changeQC_mixedKronecker, mixedKroneckerPairing_rat_apply, eq_ratCast]

end HodgeAtoms
