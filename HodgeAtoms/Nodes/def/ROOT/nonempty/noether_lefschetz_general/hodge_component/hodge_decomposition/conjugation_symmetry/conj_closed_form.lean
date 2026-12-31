module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.closed_forms
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv

public section

open scoped Manifold ContDiff

/-- The pointwise complex conjugate of a closed smooth complex `k`-form of type `(a,b)` on a
complex manifold is a closed smooth complex `k`-form of type `(b,a)`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry.conj_closed_form"]
theorem HodgeAtoms.conj_closedForm_isOfType
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (k a b : ℕ) (φ : (HodgeAtoms.closedForms E Y).1 k)
    (hφ : (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y k φ.1).IsOfType
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y) a b) :
    ∃ ψ : (HodgeAtoms.closedForms E Y).1 k,
      (∀ (y : Y) (v : Fin k → TangentSpace 𝓘(ℝ, E) y),
        (ψ.1.1 y) v = starRingEnd ℂ ((φ.1.1 y) v)) ∧
      (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y k ψ.1).IsOfType
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y) b a := by
  let e := HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y k
  let L := Complex.conjCLE.toContinuousLinearMap
  let form := e φ.1
  let η := TauCeti.SmoothForm.mapCoeff L form
  let ψ := e.symm η
  have hφd := ((HodgeAtoms.closedForms E Y).2.1 k φ.1).mp φ.2
  have hForm : TauCeti.mextDeriv (form : TauCeti.RoughForm 𝓘(ℝ, E) Y ℂ k) = 0 := by
    let ξ : TauCeti.SmoothForm 𝓘(ℝ, E) Y ℂ k := φ.1
    change TauCeti.mextDeriv (ξ : TauCeti.RoughForm 𝓘(ℝ, E) Y ℂ k) = 0
    have h2 : TauCeti.complexMextDerivₗ 𝓘(ℝ, E) k ξ = 0 := hφd
    have h3 := congrArg Subtype.val h2
    rw [TauCeti.complexMextDerivₗ_apply, TauCeti.mextDerivₗ_apply] at h3
    exact h3
  have hη : TauCeti.mextDeriv (η : TauCeti.RoughForm 𝓘(ℝ, E) Y ℂ k) = 0 := by
    change TauCeti.mextDeriv (TauCeti.SmoothForm.mapCoeff L form).1 = 0
    rw [TauCeti.SmoothForm.coe_mapCoeff,
      TauCeti.mextDeriv_mapCoeff L (form.isSmoothForm.of_le (by simp)), hForm,
      TauCeti.RoughForm.mapCoeff_zero]
  have hψ : ψ ∈ (HodgeAtoms.closedForms E Y).1 k := by
    apply ((HodgeAtoms.closedForms E Y).2.1 k ψ).mpr
    let ψ' : TauCeti.SmoothForm 𝓘(ℝ, E) Y ℂ k := ψ
    change TauCeti.complexMextDerivₗ 𝓘(ℝ, E) k ψ' = 0
    rw [TauCeti.complexMextDerivₗ_apply]
    apply Subtype.ext
    rw [TauCeti.mextDerivₗ_apply]
    exact hη
  have hL (z w : ℂ) : L (z • w) = starRingEnd ℂ z • L w := by
    change starRingEnd ℂ (z * w) = starRingEnd ℂ z * starRingEnd ℂ w
    exact map_mul _ _ _
  refine ⟨⟨ψ, hψ⟩, ?_, ?_⟩
  · intro y v
    change (TauCeti.SmoothForm.mapCoeff L form).1 y v = starRingEnd ℂ (form.1 y v)
    rw [TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply] <;> rfl
  · change (e (e.symm η)).IsOfType _ b a
    rw [e.apply_symm_apply]
    exact hφ.mapCoeff_of_map_smul_conj hL
