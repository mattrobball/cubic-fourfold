module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion

namespace HodgeAtoms.BlowupCoefficientRings

/-- The homogeneous quotient and product data of the joint cone and bulk completion. -/
@[blueprint "cone_bulk_quotient_data"]
public abbrev ConeBulkCompletionData.quotientData
    {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    {GS : ℤ → Submodule R S} {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {n : ℕ // 0 < n} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) :=
  data.quotData

end HodgeAtoms.BlowupCoefficientRings
