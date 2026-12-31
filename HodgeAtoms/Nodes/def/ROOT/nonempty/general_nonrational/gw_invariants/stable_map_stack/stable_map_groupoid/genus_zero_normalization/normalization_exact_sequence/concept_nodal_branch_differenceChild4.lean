module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_differenceChild1

@[expose] public section

open AlgebraicGeometry Opposite

noncomputable section

/-- Evaluation on the two branches and subtraction in the node residue field is additive in the
section of the normalization's direct-image structure sheaf. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_difference.child4"]
theorem nodalNormalizationBranchDifferenceValue_add
    (D Dtilde : Scheme) (nu : Dtilde ⟶ D) (q : D)
    (r₀ r₁ : Dtilde) (hr₀ : nu r₀ = q) (hr₁ : nu r₁ = q)
    (e₀ : D.residueField q ≃+* Dtilde.residueField r₀)
    (e₁ : D.residueField q ≃+* Dtilde.residueField r₁)
    {U : D.Opens} (hq : q ∈ U)
    (s t : Γ((Scheme.Modules.pushforward nu).obj
      (SheafOfModules.unit Dtilde.ringCatSheaf), U)) :
    nodalNormalizationBranchDifferenceValue D Dtilde nu q r₀ r₁ hr₀ hr₁ e₀ e₁ hq (s + t) =
      nodalNormalizationBranchDifferenceValue D Dtilde nu q r₀ r₁ hr₀ hr₁ e₀ e₁ hq s +
    nodalNormalizationBranchDifferenceValue D Dtilde nu q r₀ r₁ hr₀ hr₁ e₀ e₁ hq t := by
  have hr₀U : r₀ ∈ nu ⁻¹ᵁ U := by
    change nu r₀ ∈ U
    rw [hr₀]
    exact hq
  have hr₁U : r₁ ∈ nu ⁻¹ᵁ U := by
    change nu r₁ ∈ U
    rw [hr₁]
    exact hq
  have h₀ :
      (Dtilde.evaluation (nu ⁻¹ᵁ U) r₀ hr₀U).hom (s + t) =
        (Dtilde.evaluation (nu ⁻¹ᵁ U) r₀ hr₀U).hom s +
          (Dtilde.evaluation (nu ⁻¹ᵁ U) r₀ hr₀U).hom t := by
    exact (Dtilde.evaluation (nu ⁻¹ᵁ U) r₀ hr₀U).hom.map_add s t
  have h₁ :
      (Dtilde.evaluation (nu ⁻¹ᵁ U) r₁ hr₁U).hom (s + t) =
        (Dtilde.evaluation (nu ⁻¹ᵁ U) r₁ hr₁U).hom s +
          (Dtilde.evaluation (nu ⁻¹ᵁ U) r₁ hr₁U).hom t := by
    exact (Dtilde.evaluation (nu ⁻¹ᵁ U) r₁ hr₁U).hom.map_add s t
  simp only [nodalNormalizationBranchDifferenceValue]
  rw [h₀, h₁]
  rw [map_add, map_add]
  ring

end
