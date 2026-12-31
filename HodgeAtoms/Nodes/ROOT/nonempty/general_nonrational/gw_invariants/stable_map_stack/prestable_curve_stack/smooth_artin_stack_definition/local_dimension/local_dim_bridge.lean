module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.KrullDimension.Local

@[expose] public noncomputable section

namespace HodgeAtoms.SmoothArtin

/-- The infimum of Krull dimensions of open neighbourhoods equals Tau Ceti's local Krull dimension. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.local_dimension.local_dim_bridge"]
theorem openNeighbourhoodKrullDimension_eq_TauCeti {X : Type*} [TopologicalSpace X] (x : X) :
    (⨅ V : TopologicalSpace.Opens X, ⨅ (_ : x ∈ V), topologicalKrullDim V) =
      TauCeti.topologicalKrullDimAt X x := by
  rw [TauCeti.topologicalKrullDimAt_eq_iInf]
  change (⨅ V : TopologicalSpace.Opens X, ⨅ (_ : x ∈ V), topologicalKrullDim V) =
    ⨅ U : {U : Set X // IsOpen U ∧ x ∈ U}, topologicalKrullDim U.1
  apply le_antisymm
  · refine le_iInf fun U => ?_
    rcases U with ⟨U, hU, hx⟩
    exact (iInf_le _ (⟨U, hU⟩ : TopologicalSpace.Opens X)).trans (iInf_le _ hx)
  · refine le_iInf fun V => ?_
    refine le_iInf fun hx => ?_
    let U : {U : Set X // IsOpen U ∧ x ∈ U} := ⟨(V : Set X), V.isOpen, hx⟩
    exact iInf_le _ U

end HodgeAtoms.SmoothArtin
