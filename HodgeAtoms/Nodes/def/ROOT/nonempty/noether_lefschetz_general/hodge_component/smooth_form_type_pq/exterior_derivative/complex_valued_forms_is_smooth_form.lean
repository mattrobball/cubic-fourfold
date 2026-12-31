module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.complex_valued_forms
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth

@[expose] public section

open Bundle
open scoped Manifold ContDiff Bundle

universe u v w

/-- A pointwise family of complex `k`-covectors `η` on `M` lies in `A^k(M;ℂ)` (the node
`complex_valued_forms`) exactly when, read as a `ℂ`-valued rough form, it is a smooth form in the
sense of Tau Ceti (`TauCeti.IsSmoothForm I ∞`): a smooth section of the bundle of alternating maps
from the tangent spaces to `ℂ`. -/
@[blueprint "complex_valued_forms_is_smooth_form"]
theorem HodgeAtoms.mem_complexValuedForms_iff_isSmoothForm
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (k : ℕ)
    (η : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) :
    η ∈ (HodgeAtoms.complexValuedForms I M).1 k ↔
      TauCeti.IsSmoothForm I ∞ (η : TauCeti.RoughForm I M ℂ k) := by
  rw [(HodgeAtoms.complexValuedForms I M).2.1 k η, TauCeti.isSmoothForm_def]
  constructor
  · intro h x
    have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt' x
    have h1 := (h (trivializationAt E (TangentSpace I) x)).contMDiffAt
      ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds hx)
    rw [contMDiffAt_section_iff]
    simpa only [FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd] using h1
  · intro h e he
    have : MemTrivializationAtlas (Bundle.Trivial.trivialization M ℂ) := ⟨Set.mem_singleton _⟩
    have h1 := (Bundle.Trivialization.contMDiffOn_section_baseSet_iff
      (e.continuousAlternatingMap ℝ (Fin k) (Bundle.Trivial.trivialization M ℂ))).1
      h.contMDiffOn
    have hb : (e.continuousAlternatingMap ℝ (Fin k)
        (Bundle.Trivial.trivialization M ℂ)).baseSet = e.baseSet := by
      change e.baseSet ∩ Set.univ = e.baseSet
      exact Set.inter_univ _
    rw [hb] at h1
    refine h1.congr fun x hx => ?_
    simp [Bundle.Trivialization.continuousAlternatingMap_apply]
