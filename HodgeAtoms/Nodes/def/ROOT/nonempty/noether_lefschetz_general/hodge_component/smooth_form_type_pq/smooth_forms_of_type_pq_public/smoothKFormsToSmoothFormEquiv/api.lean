module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv

public section

open scoped Manifold ContDiff

universe u v

/-- Identifying a smooth complex-valued form with a TauCeti form preserves the section. -/
theorem HodgeAtoms.smoothKFormsToSmoothFormEquiv_val
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (k : ℕ) :
    letI : IsManifold 𝓘(ℝ, E) ∞ Y :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1
    ∀ α : (HodgeAtoms.smoothKForms (E := E) Y).1 k,
      (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y k α).val = α.val := by
  intro α
  let _ : IsManifold 𝓘(ℝ, E) ∞ Y :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1
  let e := HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y k
  have hinv (ψ : TauCeti.SmoothForm 𝓘(ℝ, E) Y ℂ k) : (e.symm ψ).val = ψ.val := by
    rfl
  have h := hinv (e α)
  rw [LinearEquiv.symm_apply_apply] at h
  exact h.symm
