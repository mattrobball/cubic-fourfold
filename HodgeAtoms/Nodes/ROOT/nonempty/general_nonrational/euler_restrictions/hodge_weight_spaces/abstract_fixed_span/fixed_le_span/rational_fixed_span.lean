module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_span.kernel_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_span.rational_equations

@[expose] public section

open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- The complex subspace fixed by every complex point of a rational Hodge group is contained in
the complex span of the complexifications of its rational fixed vectors. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_span"]
theorem hodgeGroupComplexFixedSubspace_le_rationalFixedSpan
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) :
    Offline.hodgeGroupComplexFixedSubspace H D ≤
      Submodule.span ℂ (Set.range fun x :
        {x : H // (1 : ℂ) ⊗ₜ[ℚ] x ∈ Offline.hodgeGroupComplexFixedSubspace H D} =>
          (1 : ℂ) ⊗ₜ[ℚ] (x : H)) := by
  intro x hx
  rcases hodgeGroupComplexFixedSubspace_exists_rational_equations H D with
    ⟨W, f, hcomplex, hrational⟩
  have hxker : f.baseChange ℂ x = 0 := (hcomplex x).mp hx
  have hxspan : x ∈ Submodule.span ℂ (Set.range fun y : {y : H // f y = 0} =>
      (1 : ℂ) ⊗ₜ[ℚ] (y : H)) := by
    apply (rationalKernel_baseChange_le_span f)
    exact LinearMap.mem_ker.mpr hxker
  have hspan : Submodule.span ℂ (Set.range fun y : {y : H // f y = 0} =>
      (1 : ℂ) ⊗ₜ[ℚ] (y : H)) ≤
        Submodule.span ℂ (Set.range fun y :
          {y : H // (1 : ℂ) ⊗ₜ[ℚ] y ∈ Offline.hodgeGroupComplexFixedSubspace H D} =>
            (1 : ℂ) ⊗ₜ[ℚ] (y : H)) := by
    apply Submodule.span_mono
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨y, (hrational y).mpr y.property⟩, rfl⟩
  exact hspan hxspan

end HodgeAtoms
