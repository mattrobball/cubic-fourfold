module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_diagonal.circle_action_eq_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_diagonal.circle_fixed_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api

@[expose] public section

open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- A rational vector fixed by every complex point of the Hodge group has diagonal Hodge type. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_diagonal"]
theorem hodgeGroupRationalFixed_mem_diagonal
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) (x : H)
    (hx : (1 : ℂ) ⊗ₜ[ℚ] x ∈ Offline.hodgeGroupComplexFixedSubspace H D) :
    (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, D.piece (p, p) := by
  have hfixed := (Offline.mem_hodgeGroupComplexFixedSubspace_iff H D _).1 hx
  simpa using circleWeightActionFixed_mem_diagonal D 0 ((1 : ℂ) ⊗ₜ[ℚ] x) (by
    intro z
    rw [zpow_zero, one_smul, ← hodgeGroupCirclePointActionHom_eq_complexWeightAction H D z]
    exact hfixed (Offline.hodgeGroupComplexCirclePointHom H D z))

end HodgeAtoms
