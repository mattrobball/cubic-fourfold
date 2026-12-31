module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.span_le_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span

@[expose] public section

open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- For a rational Hodge structure on `H`, the subspace of `ℂ ⊗ H` fixed by every complex point
of the Hodge group is the complex span of the rational vectors whose complexification lies in
the diagonal sum of the pieces `H^{p,p}`, `p ∈ ℤ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span"]
theorem hodgeGroupComplexFixedSubspace_eq_span
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) :
    Offline.hodgeGroupComplexFixedSubspace H D =
      Submodule.span ℂ (Set.range fun x :
        {x : H // (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, D.piece (p, p)} => (1 : ℂ) ⊗ₜ[ℚ] (x : H)) :=
  le_antisymm (hodgeGroupFixedSubspace_le_diagonalSpan H D)
    (hodgeGroupDiagonalSpan_le_fixedSubspace H D)

end HodgeAtoms
