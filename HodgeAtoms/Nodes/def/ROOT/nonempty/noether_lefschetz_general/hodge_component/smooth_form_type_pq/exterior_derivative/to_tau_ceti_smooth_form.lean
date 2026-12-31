module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.complex_valued_forms_is_smooth_form
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff

@[expose] public section

open scoped Manifold ContDiff

universe u v w

noncomputable def HodgeAtoms.toTauCetiSmoothForm
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (N : Type w) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] (k : ℕ) :
    (HodgeAtoms.complexValuedForms I N).1 k →ₗ[ℂ]
      TauCeti.SmoothForm I N ℂ k where
  toFun := fun η => by
    let s : ContMDiffSection I (E [⋀^Fin k]→L[ℝ] ℂ) ∞
        (fun x : N => TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) :=
      ⟨η.1, ((HodgeAtoms.mem_complexValuedForms_iff_isSmoothForm I N k η.1).mp
        η.2).contMDiff⟩
    let φ := TauCeti.SmoothForm.ofContMDiffSection s
    have hφ : φ.1 = η.1 := by
      funext x
      change (TauCeti.SmoothForm.ofContMDiffSection s).1 x = η.1 x
      rw [← TauCeti.SmoothForm.toContMDiffSection_apply,
        TauCeti.SmoothForm.toContMDiffSection_ofContMDiffSection]
      rfl
    -- Keep the projection to the original section definitional for callers.
    exact ⟨η.1, hφ ▸ φ.2⟩
  map_add' := fun η ζ => Subtype.ext rfl
  map_smul' := fun c η => Subtype.ext rfl
