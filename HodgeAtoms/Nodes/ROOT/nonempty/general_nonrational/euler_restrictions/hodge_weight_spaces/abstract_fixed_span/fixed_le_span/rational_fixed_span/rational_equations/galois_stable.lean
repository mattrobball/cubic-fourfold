module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_span.rational_equations.galois_stable.point_twist

public section

open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- The fixed subspace of a rational Hodge group is preserved by automorphisms of the complex
field over the rational field. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_span.rational_equations.galois_stable"]
theorem hodgeGroupComplexFixedSubspace_stableUnderAlgEquiv
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) (σ : ℂ ≃ₐ[ℚ] ℂ) (z : ℂ ⊗[ℚ] H) :
    z ∈ Offline.hodgeGroupComplexFixedSubspace H D ↔
      TensorProduct.map σ.toLinearMap (LinearMap.id : H →ₗ[ℚ] H) z ∈
        Offline.hodgeGroupComplexFixedSubspace H D := by
  have inv : ∀ (τ : ℂ ≃ₐ[ℚ] ℂ) (w : ℂ ⊗[ℚ] H),
      TensorProduct.map τ.symm.toLinearMap (LinearMap.id : H →ₗ[ℚ] H)
        (TensorProduct.map τ.toLinearMap (LinearMap.id : H →ₗ[ℚ] H) w) = w := by
    intro τ w
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have h1 : τ.symm.toLinearMap.comp τ.toLinearMap = LinearMap.id := by
      ext c; simp
    rw [h1, LinearMap.id_comp, TensorProduct.map_id, LinearMap.id_apply]
  have fwd : ∀ (τ : ℂ ≃ₐ[ℚ] ℂ) (w : ℂ ⊗[ℚ] H),
      w ∈ Offline.hodgeGroupComplexFixedSubspace H D →
        TensorProduct.map τ.toLinearMap (LinearMap.id : H →ₗ[ℚ] H) w ∈
          Offline.hodgeGroupComplexFixedSubspace H D := by
    intro τ w hw
    rw [Offline.mem_hodgeGroupComplexFixedSubspace_iff] at hw ⊢
    intro g'
    obtain ⟨g, hg⟩ := hodgeGroupComplexPointActionHom_galois_twist H D τ g'
    rw [hg w, hw g]
  refine ⟨fwd σ z, fun h => ?_⟩
  have := fwd σ.symm _ h
  rwa [inv σ z] at this

end HodgeAtoms
