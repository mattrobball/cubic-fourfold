module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkConstantTerm_eq_zero_of_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.degreewiseCompletionLevelZeroLift

@[expose] public section

open scoped TensorProduct DirectSum

universe u v w'

namespace HodgeAtoms



end HodgeAtoms

namespace HodgeAtoms.BlowupCoefficientRings




/-- The restriction `S[[M, b]] → S` of a cone-bulk graded completion to `Q = b = 0`: in each
degree `w` it applies the constant-term map to the level-`0` class of the degree-`w` component
(the constant-term map kills the level-`0` ideal), and sums over `w`. Here the weight
`wt : M →+ ℝ` is the additive real-valued weight of the `ConeBulkCompletionData` (the reals,
not the coefficient ring `R`). -/
@[blueprint "cone_bulk_zero_restriction"]
noncomputable def coneBulkZeroRestriction
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) :
    degreewiseBulkCoordinateCompletion data.quotData →ₗ[R] S :=
  degreewiseCompletionLevelZeroLift data.quotData (coneBulkConstantTerm R S M d)
    (coneBulkConstantTerm_eq_zero_of_mem data 0)

end HodgeAtoms.BlowupCoefficientRings
