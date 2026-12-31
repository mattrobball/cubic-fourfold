module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.KrullDimension.Local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.local_dimension.local_dim_bridge

public section

namespace HodgeAtoms.SmoothArtin

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.open_local_dimension_transport"]
theorem open_local_dimension_transport {T : Type u} [TopologicalSpace T]
    (V : TopologicalSpace.Opens T) (x : V) :
    TauCeti.topologicalKrullDimAt _ (x : T) = TauCeti.topologicalKrullDimAt _ x := by
  simp only [← openNeighbourhoodKrullDimension_eq_TauCeti]
  apply le_antisymm
  · refine le_iInf fun W => le_iInf fun hxW => ?_
    let inclusion : V → T := Subtype.val
    have hinclusion : Topology.IsOpenEmbedding inclusion := V.2.isOpenEmbedding_subtypeVal
    let imageOpen : TopologicalSpace.Opens T :=
      ⟨inclusion '' (W : Set V), hinclusion.isOpenMap _ W.2⟩
    have hxImage : (x : T) ∈ imageOpen := ⟨x, hxW, rfl⟩
    have hdim : topologicalKrullDim W = topologicalKrullDim imageOpen := by
      exact IsHomeomorph.topologicalKrullDim_eq _
        ((hinclusion.isEmbedding.homeomorphImage (W : Set V)).isHomeomorph)
    calc
      _ ≤ topologicalKrullDim imageOpen :=
        iInf_le_of_le imageOpen (iInf_le_of_le hxImage le_rfl)
      _ = topologicalKrullDim W := hdim.symm
  · refine le_iInf fun U => le_iInf fun hxU => ?_
    let inclusion : V → T := Subtype.val
    have hinclusion : Topology.IsOpenEmbedding inclusion := V.2.isOpenEmbedding_subtypeVal
    let W : TopologicalSpace.Opens V :=
      ⟨inclusion ⁻¹' (U : Set T), U.2.preimage hinclusion.continuous⟩
    have hxW : x ∈ W := hxU
    let toU : W → U := fun w => ⟨(w.1 : T), w.2⟩
    have hcomp : Topology.IsInducing (fun w : W => (w.1 : T)) :=
      hinclusion.isInducing.comp W.2.isOpenEmbedding_subtypeVal.isInducing
    have hinducingU : Topology.IsInducing (fun y : U => (y : T)) :=
      U.2.isOpenEmbedding_subtypeVal.isInducing
    have htoU : Topology.IsInducing toU :=
      (hinducingU.of_comp_iff (f := toU)).mp (by
        simpa [toU, Function.comp_def] using hcomp)
    have hdim : topologicalKrullDim W ≤ topologicalKrullDim U :=
      htoU.topologicalKrullDim_le
    exact le_trans (iInf_le_of_le W (iInf_le_of_le hxW le_rfl)) hdim

end HodgeAtoms.SmoothArtin
