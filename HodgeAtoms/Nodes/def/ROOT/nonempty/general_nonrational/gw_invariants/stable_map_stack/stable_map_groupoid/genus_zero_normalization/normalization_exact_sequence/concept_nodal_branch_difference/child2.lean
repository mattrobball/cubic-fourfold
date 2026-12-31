module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_differenceChild1

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

/-- The branch-difference section value is linear for the structure-sheaf action: evaluation of
 a scalar on the curve acts on each normalized branch through the canonical residue-field map. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_difference.child2"]
theorem nodalNormalizationBranchDifferenceValue_smul
    (D Dtilde : Scheme) (nu : Dtilde ⟶ D) (q : D)
    (r₀ r₁ : Dtilde) (hr₀ : nu r₀ = q) (hr₁ : nu r₁ = q)
    (e₀ : D.residueField q ≃+* Dtilde.residueField r₀)
    (e₁ : D.residueField q ≃+* Dtilde.residueField r₁)
    (h₀ : ∀ x : D.residueField q, e₀ x = CategoryTheory.ConcreteCategory.hom
      ((D.residueFieldCongr hr₀).inv ≫ nu.residueFieldMap r₀) x)
    (h₁ : ∀ x : D.residueField q, e₁ x = CategoryTheory.ConcreteCategory.hom
      ((D.residueFieldCongr hr₁).inv ≫ nu.residueFieldMap r₁) x)
    {U : D.Opens} (hq : q ∈ U)
    (a : Γ(D, U))
    (s : Γ((Scheme.Modules.pushforward nu).obj
      (SheafOfModules.unit Dtilde.ringCatSheaf), U)) :
    nodalNormalizationBranchDifferenceValue D Dtilde nu q r₀ r₁ hr₀ hr₁ e₀ e₁ hq (a • s) =
      D.evaluation U q hq a *
        nodalNormalizationBranchDifferenceValue D Dtilde nu q r₀ r₁ hr₀ hr₁ e₀ e₁ hq s := by
  let s' : Γ(Dtilde, nu ⁻¹ᵁ U) := s
  have hsmul : a • s = nu.app U a * s' := rfl
  have hq₀ : nu r₀ ∈ U := by rw [hr₀]; exact hq
  have hq₁ : nu r₁ ∈ U := by rw [hr₁]; exact hq
  have hr₀U : r₀ ∈ nu ⁻¹ᵁ U := by change nu r₀ ∈ U; rw [hr₀]; exact hq
  have hr₁U : r₁ ∈ nu ⁻¹ᵁ U := by change nu r₁ ∈ U; rw [hr₁]; exact hq
  have heval₀ : e₀ (D.evaluation U q hq a) =
      Dtilde.evaluation (nu ⁻¹ᵁ U) r₀ hr₀U (nu.app U a) := by
    cases hr₀
    rw [h₀]
    simpa [Scheme.residueFieldCongr_refl, CategoryTheory.ConcreteCategory.comp_apply]
      using Scheme.evaluation_naturality_apply nu r₀ hq₀ a
  have heval₁ : e₁ (D.evaluation U q hq a) =
      Dtilde.evaluation (nu ⁻¹ᵁ U) r₁ hr₁U (nu.app U a) := by
    cases hr₁
    rw [h₁]
    simpa [Scheme.residueFieldCongr_refl, CategoryTheory.ConcreteCategory.comp_apply]
      using Scheme.evaluation_naturality_apply nu r₁ hq₁ a
  have hinv₀ : e₀.symm (Dtilde.evaluation (nu ⁻¹ᵁ U) r₀ hr₀U (nu.app U a)) =
      D.evaluation U q hq a := by
    apply e₀.injective
    simp [heval₀]
  have hinv₁ : e₁.symm (Dtilde.evaluation (nu ⁻¹ᵁ U) r₁ hr₁U (nu.app U a)) =
      D.evaluation U q hq a := by
    apply e₁.injective
    simp [heval₁]
  rw [nodalNormalizationBranchDifferenceValue, nodalNormalizationBranchDifferenceValue,
    hsmul]
  simp only [map_mul, e₀.symm.map_mul, e₁.symm.map_mul, hinv₀, hinv₁]
  ring

end
