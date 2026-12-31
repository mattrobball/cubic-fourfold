module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.inverse_chow
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.fiberwise_equiv_flat_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false in
/-- The inverse change of target is a fibrewise equivalence and induces
the same map by flat pullback as forward postcomposition by proper pushforward. -/
theorem stableMapPostcomp_chow
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let β' := IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y' n β'
    let f := stableMapPostcompMorphism Y Y' e he n β
    let g := stableMapPostcompMorphismInv Y Y' e he n β
    g.left.IsFiberwiseEquiv ∧
    ∃ (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left 0),
      ∀ (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
        (hf : IsProperMorphismDMStacks hM hM' f) (k : ℤ) (α : rationalChowGroup M.X k),
        chowProperPushforward ℂ k hM hM' f hf α =
          rationalChowReindex (X := M'.X) (Int.add_zero k)
            (rationalChowFlatPullback hM' hM g flat 0 pure k α) := by
  intro β' M M' f g
  have hg : g.left.IsFiberwiseEquiv := by
    unfold g stableMapPostcompMorphismInv stableMapPostcompMorphismOfIso
    let hi := schemeIso_inv_comp_structureMap e he
    have hb := integralHomologyMap_inv_comp_targetIso Y Y' e he β
    exact StackOver.ofSliceMap_isFiberwiseEquiv
      (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y' n β')
      (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
      (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y' n β')
      (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
      (markedMapPostcompDegreeSlice Y' Y e.symm hi n β' β hb)
      (markedMapPostcompDegreeSlice_app_isEquivalence Y' Y e.symm hi n β' β hb rfl)
  have h := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hg
  obtain ⟨flat, pure⟩ := (fiberwiseEquiv_spaceRep_and_flatZero
    M'.X.isGroupoid M.X.isGroupoid g.left (fun b => h b.unop)).2.2
  refine ⟨hg, flat, pure, ?_⟩
  intro hM hM' hf k α
  have hp := properDMStack_hom_isProper hM' hM
    (stableMapDMRealization_properties.{0} Y' n β').2.2.2.2.2 g
  exact chowPushforward_eq_pullback_of_section hM hM' f g hf hp h flat pure
    (stableMapPostcompMorphism_comp_inv_obj Y Y' e he n β) k α

end HodgeAtoms
