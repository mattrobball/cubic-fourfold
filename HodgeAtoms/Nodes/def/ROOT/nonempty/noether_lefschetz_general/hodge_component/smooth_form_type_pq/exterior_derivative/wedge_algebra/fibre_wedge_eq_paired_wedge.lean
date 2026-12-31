module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic
public import TauCeti.LinearAlgebra.Alternating.Alternatization
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.wedge_algebra_public.fibreWedge

@[expose] public section

universe u

/-- The shuffle-sum wedge of complex-valued covectors (the node `fibre_wedge`) is Tau Ceti's paired
wedge `ContinuousAlternatingMap.pairedWedge` for the pairing given by complex multiplication
`ℂ × ℂ → ℂ` (as a real bilinear map): for `a : V^k → ℂ` and `b : V^l → ℂ` continuous alternating
real-multilinear, `a ∧ b = pairedWedge (·*·) a b`. -/
@[blueprint "fibre_wedge_eq_paired_wedge"]
theorem HodgeAtoms.fibreWedge_eq_pairedWedge (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {k l : ℕ} (a : V [⋀^Fin k]→L[ℝ] ℂ) (b : V [⋀^Fin l]→L[ℝ] ℂ) :
    (HodgeAtoms.fibreWedge V).1 a b =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
        (ContinuousLinearMap.mul ℝ ℂ).continuous₂ a b := by
  change a.wedgeMul b = _
  rw [ContinuousAlternatingMap.wedgeMul_def]
