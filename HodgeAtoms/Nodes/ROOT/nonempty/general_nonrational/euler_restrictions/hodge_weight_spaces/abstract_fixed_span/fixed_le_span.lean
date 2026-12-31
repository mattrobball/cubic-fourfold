module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_diagonal

@[expose] public section

open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- The fixed subspace of the Hodge group is contained in the complex span of the rational
vectors whose complexification lies in the diagonal sum. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span"]
theorem hodgeGroupFixedSubspace_le_diagonalSpan
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) :
    Offline.hodgeGroupComplexFixedSubspace H D ≤
      Submodule.span ℂ (Set.range fun x :
        {x : H // (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, D.piece (p, p)} => (1 : ℂ) ⊗ₜ[ℚ] (x : H)) := by
  classical
  apply (hodgeGroupComplexFixedSubspace_le_rationalFixedSpan H D).trans
  apply Submodule.span_le.2
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨x, hodgeGroupRationalFixed_mem_diagonal H D x hx⟩, rfl⟩

end HodgeAtoms
