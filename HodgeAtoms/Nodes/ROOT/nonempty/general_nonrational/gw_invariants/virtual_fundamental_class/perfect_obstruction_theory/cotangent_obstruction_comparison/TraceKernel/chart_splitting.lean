module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.chart_induced_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_preserves_localization

public section
open CategoryTheory Limits Opposite
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

/-- A geometric lift to a thickened chart induces a ring lift of the
target structure map on the reduced chart. Its composite with the chart
comparison is precisely the ring map of the lifted morphism. -/
theorem chartLift_ringSection {X X' Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hY : IsDeligneMumford Y)
    (j : X.toSchPseudofunctor ⟶ X'.toSchPseudofunctor) (f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (c : U.V ⟶ W.V) (l : (ofAlgSpace W.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (γ : @Iso ((ofAlgSpace U.V).toSchPseudofunctor ⟶ X'.toSchPseudofunctor) _
      (U.v.vcomp j) ((algebraicSpaceStackMap c).vcomp W.v))
    (δ : @Iso ((ofAlgSpace U.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor) _
      (U.v.vcomp f) ((algebraicSpaceStackMap c).vcomp l)) :
    let hU := algebraicSpace_isDeligneMumford U.V
    let hW := algebraicSpace_isDeligneMumford W.V
    let V := inducedEtaleRingedToposMorphism U.v hX hU
    let V' := inducedEtaleRingedToposMorphism W.v hX' hW
    let J := inducedEtaleRingedToposMorphism j hX' hX
    let F := inducedEtaleRingedToposMorphism f hY hX
    let K := inducedEtaleRingedToposMorphism (algebraicSpaceStackMap c) hW hU
    let L := inducedEtaleRingedToposMorphism l hY hW
    let σ := (ringedToposIsoSymm (etaleRingedToposCompositionIso j U.v hX' hX hU)).trans
      ((etaleRingedToposTwoCellIso hX' hU γ).trans
        (etaleRingedToposCompositionIso W.v (algebraicSpaceStackMap c) hX' hW hU))
    let τ := (ringedToposIsoSymm (etaleRingedToposCompositionIso f U.v hY hX hU)).trans
      ((etaleRingedToposTwoCellIso hY hU δ).trans
        (etaleRingedToposCompositionIso l (algebraicSpaceStackMap c) hY hW hU))
    let a := RingedToposMorphism.squareBaseRingMap J K V' V σ
    let b := RingedToposMorphism.squareBaseRingMap F K L V τ
    let H := ringedInverseImage V.geometric
    IsIso a.val ∧ ∃ s, s ≫ a.val = b.val ∧ s ≫ H.map J.structureMap = H.map F.structureMap := by
  intro hU hW V V' J F K L σ τ a b H
  have chart {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
      (T : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) :
      IsIso (inducedEtaleRingedToposMorphism T.v hZ
        (algebraicSpace_isDeligneMumford T.V)).structureMap := by
    let := sliceChartDense hZ T
    obtain ⟨e, -, he⟩ := chartInducedRestriction hZ T (sliceChartDense hZ T)
    refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (sheafCompose
      (etaleTopology (ofAlgSpace T.V).toSchPseudofunctor) (forget CommRingCat.{u+1})) ?_ _
    refine @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ ?_ ?_ he
    · exact Iso.isIso_hom ((RingedToposMorphism.underlyingInverseImageIdentification (inducedEtaleRingedToposMorphism T.v hZ (algebraicSpace_isDeligneMumford T.V)).geometric).app _)
    · exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom (e.app _))
        (Functor.map_isIso _ _)
  have : IsIso V'.structureMap := chart hX' W
  have : IsIso V.structureMap := chart hX U
  have ha : IsIso a.val := by
    dsimp only [a]
    rw [RingedToposMorphism.squareBaseRingMap_val]
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_inv ((RingedToposMorphism.inverseImageCompositionComparison J.geometric V.geometric).app _)) ?_
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom ((RingedToposMorphism.inverseImageTwoMorphismComparison σ.toGeometricIso).app _)) ?_
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom ((RingedToposMorphism.inverseImageCompositionComparison V'.geometric K.geometric).app _))
      (Functor.map_isIso _ V'.structureMap)
  refine ⟨ha, b.val ≫ inv a.val, by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id], ?_⟩
  apply (cancel_mono V.structureMap).mp
  rw [Category.assoc, Category.assoc]
  exact (congrArg (fun z => b.val ≫ inv a.val ≫ z) a.property).trans
    ((congrArg (b.val ≫ ·) (IsIso.inv_hom_id_assoc a.val K.structureMap)).trans b.property.symm)
end HodgeAtoms.Stack
