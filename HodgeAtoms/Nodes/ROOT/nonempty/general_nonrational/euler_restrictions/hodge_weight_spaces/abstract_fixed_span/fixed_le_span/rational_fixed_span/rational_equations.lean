module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_span.kernel_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_span.rational_equations.galois_stable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_span.rational_equations.galois_descent

@[expose] public section

open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- The pointwise complex fixed space of the Hodge group is cut out by a rational linear map.
This isolates the group-scheme invariance argument from the scalar-extension kernel argument. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_span.rational_equations"]
theorem hodgeGroupComplexFixedSubspace_exists_rational_equations
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) :
    ∃ (W : ModuleCat.{u} ℚ) (f : H →ₗ[ℚ] W),
      (∀ z : ℂ ⊗[ℚ] H,
        z ∈ Offline.hodgeGroupComplexFixedSubspace H D ↔ f.baseChange ℂ z = 0) ∧
      (∀ x : H,
        (1 : ℂ) ⊗ₜ[ℚ] x ∈ Offline.hodgeGroupComplexFixedSubspace H D ↔ f x = 0) := by
  let Fix := Offline.hodgeGroupComplexFixedSubspace H D
  have hstable : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (z : ℂ ⊗[ℚ] H),
      z ∈ Fix ↔ TensorProduct.map σ.toLinearMap (LinearMap.id : H →ₗ[ℚ] H) z ∈ Fix := by
    intro σ z
    exact hodgeGroupComplexFixedSubspace_stableUnderAlgEquiv H D σ z
  obtain ⟨S, hFix, hRat⟩ := complexSubmodule_eq_span_of_algEquiv_stable H Fix hstable
  let f : H →ₗ[ℚ] H ⧸ S := S.mkQ
  let K : Submodule ℂ (ℂ ⊗[ℚ] H) :=
    Submodule.span ℂ (Set.range fun x : {x : H // f x = 0} => (1 : ℂ) ⊗ₜ[ℚ] (x : H))
  have hker_le : LinearMap.ker (f.baseChange ℂ) ≤ K :=
    rationalKernel_baseChange_le_span f
  have hK_le_ker : K ≤ LinearMap.ker (f.baseChange ℂ) := by
    apply Submodule.span_le.2
    rintro _ ⟨x, rfl⟩
    change f.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] (x : H)) = 0
    simp [LinearMap.baseChange_tmul, x.property]
  have hFix_le_K : Fix ≤ K := by
    rw [hFix, Submodule.baseChange_eq_span]
    apply Submodule.span_le.2
    rintro _ ⟨x, hx, rfl⟩
    apply Submodule.subset_span
    exact ⟨⟨x, by simpa [f] using hx⟩, rfl⟩
  have hK_le_Fix : K ≤ Fix := by
    apply Submodule.span_le.2
    rintro _ ⟨x, rfl⟩
    exact (hRat x).mpr (by simpa [f] using x.property)
  have hker_eq_Fix : LinearMap.ker (f.baseChange ℂ) = Fix :=
    le_antisymm (hker_le.trans hK_le_Fix) (hFix_le_K.trans hK_le_ker)
  refine ⟨ModuleCat.of ℚ (H ⧸ S), f, ?_, ?_⟩
  · intro z
    rw [← LinearMap.mem_ker, hker_eq_Fix]
  · intro x
    rw [hRat x]
    simp [f]

end HodgeAtoms
