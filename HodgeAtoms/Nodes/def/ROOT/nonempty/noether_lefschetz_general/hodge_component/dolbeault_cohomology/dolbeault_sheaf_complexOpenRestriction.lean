module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complexRestrictionTypeLaw

@[expose] public section

open Set
open scoped Manifold ContDiff

universe u v

/-- The complex-linear restriction of smooth forms of type `(p,q)` to an open subset.

Its underlying form is exactly `HodgeAtoms.restrictionToOpen` on the underlying real manifold,
transported through the existing identification of `smoothKForms` with
`complexValuedForms`. Its subtype membership is supplied by
`HodgeAtoms.restrictionPreservesTypePQ`. The identity and iterated-open restriction laws are
inherited by evaluation from the corresponding laws of `restrictionToOpen`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.open_restriction"]
noncomputable def HodgeAtoms.openRestrictionTypePQ
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (U : TopologicalSpace.Opens Y) (p q : ℕ) :
    (letI : IsManifold 𝓘(ℝ, E) ∞ Y := (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1; ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms p q).comap (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)).toLinearMap) →ₗ[ℂ]
      (letI : IsManifold 𝓘(ℝ, E) ∞ U := (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl U).2.1; ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E U).typeForms p q).comap (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) U (p + q)).toLinearMap) := by
  letI : IsManifold 𝓘(ℝ, E) ω Y := by
    have hG : contDiffGroupoid ω 𝓘(ℂ, E) ≤ contDiffGroupoid ω 𝓘(ℝ, E) := by
      rw [StructureGroupoid.le_iff]
      intro e he
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at he ⊢
      obtain ⟨h1, h2⟩ := he
      simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        range_id, inter_univ, preimage_id_eq, Function.comp_id, Function.id_comp] at h1 h2 ⊢
      exact ⟨(h1.restrict_scalars ℝ).of_le le_top,
        (h2.restrict_scalars ℝ).of_le le_top⟩
    have : HasGroupoid Y (contDiffGroupoid ω 𝓘(ℝ, E)) :=
      hasGroupoid_of_le (G₁ := contDiffGroupoid ω 𝓘(ℂ, E)) inferInstance hG
    exact IsManifold.mk' _ _ _
  letI : IsManifold 𝓘(ℝ, E) ∞ Y :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).property.1
  let formsY := HodgeAtoms.smoothKForms (E := E) Y
  let formsU := HodgeAtoms.smoothKForms (E := E) U
  let hY : ∀ k : ℕ, formsY.1 k =
    (HodgeAtoms.complexValuedForms 𝓘(ℝ, E) Y).1 k :=
      fun k => congrFun formsY.property.2.2.2.1.2 k
  let hU : ∀ k : ℕ, formsU.1 k =
    (HodgeAtoms.complexValuedForms 𝓘(ℝ, E) U).1 k :=
      fun k => congrFun formsU.property.2.2.2.1.2 k
  let iY : ∀ k : ℕ, formsY.1 k ≃ₗ[ℂ]
    (HodgeAtoms.complexValuedForms 𝓘(ℝ, E) Y).1 k :=
      fun k => LinearEquiv.ofEq _ _ (hY k)
  let iU : ∀ k : ℕ, formsU.1 k ≃ₗ[ℂ]
    (HodgeAtoms.complexValuedForms 𝓘(ℝ, E) U).1 k :=
      fun k => LinearEquiv.ofEq _ _ (hU k)
  let r := (HodgeAtoms.restrictionToOpen 𝓘(ℝ, E)).1.1 Y U (p + q)
  let m : formsY.1 (p + q) →ₗ[ℂ] formsU.1 (p + q) :=
    (iU (p + q)).symm.toLinearMap.comp (r.comp (iY (p + q)).toLinearMap)
  exact
    { toFun := fun η =>
        ⟨m η.1, private_decl% (HodgeAtoms.restrictionPreservesTypePQ Y U p q η)⟩
      map_add' := by
        intro η ξ
        apply Subtype.ext
        exact map_add m η.1 ξ.1
      map_smul' := by
        intro c η
        apply Subtype.ext
        exact map_smul m c η.1 }

end
