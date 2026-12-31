module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api

public section

open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- An element of the blowup Laurent coefficient ring all of whose Laurent coefficients vanish
is zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.laurent_separation"]
theorem blowupLaurent_separation (R : Type) [CommRing R] (r : ℤ)
    (s : (blowupLaurent R r).1)
    (hs : ∀ (j : ℕ) (t : ℤ), (blowupLaurent R r).2.2.2.2.1.2.2 j t s = 0) : s = 0 :=
  (blowupLaurent R r).presentation.eq_zero_of_coefficient s hs

end HodgeAtoms
