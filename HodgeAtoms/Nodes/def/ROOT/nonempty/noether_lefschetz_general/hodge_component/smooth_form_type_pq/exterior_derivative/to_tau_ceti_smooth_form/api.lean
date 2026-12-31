module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.to_tau_ceti_smooth_form
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.to_tau_ceti_smooth_form

public section

open scoped Manifold ContDiff

universe u v w

/-- Reading a complex-valued smooth form as a TauCeti smooth form preserves
the underlying section. -/
theorem HodgeAtoms.toTauCetiSmoothForm_val
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (N : Type w) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] (k : ℕ)
    (η : (HodgeAtoms.complexValuedForms I N).1 k) :
    (HodgeAtoms.toTauCetiSmoothForm I N k η).val = η.val := by
  rfl
