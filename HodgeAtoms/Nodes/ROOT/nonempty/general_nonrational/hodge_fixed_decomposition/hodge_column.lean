module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.span_le_fixed
import Mathlib.AlgebraicTopology.DoldKan.Compatibility
public import Mathlib.Order.CompletePartialOrder

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct
open HodgeAtoms.TwistInvariance

universe u

namespace HodgeAtoms

/-- A complex point of the Hodge group of a finite-dimensional rational Hodge structure `H` fixes
every rational Hodge class: if `φ α` is a Hodge class, the column of index `α` of every matrix in
`smoothProjectiveHodgeGroupMatrices H D φ` is the unit vector at `α`. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_column"]
theorem smoothProjectiveHodgeGroupMatrices_hodge_column
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) {J : Type} [Fintype J] [DecidableEq J]
    (φ : Module.Basis J ℚ H)
    {M : Matrix J J ℂ} (hM : M ∈ smoothProjectiveHodgeGroupMatrices H D φ) {α : J}
    (hα : (1 : ℂ) ⊗ₜ[ℚ] φ α ∈ ⨆ p : ℤ, D.piece (p, p))
    (β : J) : M β α = if β = α then 1 else 0 := by
  obtain ⟨g, hg⟩ := hM
  have hmem : (1 : ℂ) ⊗ₜ[ℚ] φ α ∈ Offline.hodgeGroupComplexFixedSubspace H D :=
    hodgeGroupDiagonalSpan_le_fixedSubspace H D
      (Submodule.subset_span ⟨⟨φ α, hα⟩, rfl⟩)
  have hfixed : hodgeGroupComplexPointActionHom H D g ((1 : ℂ) ⊗ₜ[ℚ] φ α) =
      (1 : ℂ) ⊗ₜ[ℚ] φ α :=
    (Offline.mem_hodgeGroupComplexFixedSubspace_iff H D _).1 hmem g
  rw [← hg, LinearMap.toMatrix_apply, Algebra.TensorProduct.basis_apply,
    LinearEquiv.coe_toLinearMap, hfixed, ← Algebra.TensorProduct.basis_apply,
    Module.Basis.repr_self]
  simp [Finsupp.single_apply, eq_comm]

end HodgeAtoms
