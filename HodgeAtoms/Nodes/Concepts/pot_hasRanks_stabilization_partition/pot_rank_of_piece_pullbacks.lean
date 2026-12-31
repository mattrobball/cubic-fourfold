module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_natural_iso
public import HodgeAtoms.Nodes.Concepts.etale_module_pullback_has_rank
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.hasRanks
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_slice_comparison
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.etale_module_has_rank_over_chart
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.slice_transport_qc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.proper_pushforward_compat.module_pullback_square_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
public import HodgeAtoms.Nodes.Concepts.clopen_substack_loci
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
public import HodgeAtoms.Nodes.«def».chow.stack_points.api
public import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.atlas_open_chart_spec.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.represented_common_open_geometry

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "OS(" X ")" =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Φ(" h ", " hX ", " hY ")" =>
  inducedEtaleRingedToposMorphism h hX hY

set_option backward.isDefEq.respectTransparency false in
/-- Étale module rank on a separated finite-type Deligne–Mumford stack is detected on the pieces of
a finite clopen partition: if a sheaf of modules pulls back to constant rank `r` on every piece,
then the sheaf itself has constant rank `r`. -/
theorem pot_rank_of_piece_pullbacks
    {S : Scheme.{u}} {X : StackOver S} {ι : Type} [Finite ι]
    (hX : IsSeparatedDMFiniteType X)
    (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver X))
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
    (r : ℕ)
    (hRank : ∀ i : ι,
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison ((partition.piece i).toStackOver X).X).inv).obj
          ((potPiecePullback hX partition hPiece i).obj M)) r) :
    EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison X.X).inv).obj M) r := by
  classical
  let Y := X.X
  let RingX := ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)
  let compX := structureSheafComparison Y
  let G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars.{u + 1} compX.inv).obj M
  obtain ⟨W, a, haE, haS⟩ := hX.1.exists_etale_atlas
  let x0 : Y.toSchPseudofunctor.obj ⟨op W⟩ :=
    (a.app ⟨op W⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)
  choose Wi hWic hWi_iff using fun i =>
    partition.exists_clopen_mem_iff i W x0
  have hcover : ∀ w : W, ∃ i, w ∈ Wi i := by
    intro w
    let V : Scheme.{u} := Spec (W.residueField w)
    let hV : IsSpecOfField V :=
      ⟨W.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let g : V ⟶ W := W.fromSpecResidueField w
    have hg : ∀ v : V, g v = w := fun v => W.fromSpecResidueField_apply w v
    let xV := (Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x0
    have hmem : (Quot.mk _ ⟨V, hV, xV⟩ : StackPoints Y) ∈
        (⋃ i, (Set.range
          (points_map_continuous ((partition.piece i).inclusionOver X).left).choose :
            Set (StackPoints Y))) := by
      rw [partition.covers]
      trivial
    obtain ⟨j, z, hz⟩ := Set.mem_iUnion.mp hmem
    induction z using Quot.ind with
    | mk b =>
      refine ⟨j, ?_⟩
      have hprop : (partition.piece j).objects.prop ⟨op V⟩ xV := by
        refine ClosedSubstack.mem_of_points_eq (partition.piece j)
          ⟨V, hV, xV⟩ ⟨b.S, b.isSpecOfField, b.x.obj⟩ ?_ b.x.property
        exact hz.symm.trans
          (pointsMap_mk ((partition.piece j).inclusionOver X).left b.S b.isSpecOfField b.x)
      have hWj : ∀ v : V, g v ∈ Wi j := (hWi_iff j V g).mp hprop
      haveI : Nonempty V := (isSpecOfField_subsingleton hV).2
      let v : V := Classical.arbitrary V
      have hv : g v = w := hg v
      rw [← hv]
      exact hWj v
  have hlift : ∀ i : ι, ∃ r : StackInGroupoids.Hom
      (schemeStack (Wi i).toScheme) (partition.piece i).toStack,
      r.vcomp ((partition.piece i).inclusionOver X).left =
        (HodgeAtoms.schemeStackMap (Wi i).ι).vcomp a := by
    intro i
    let q : StackInGroupoids.Hom (schemeStack (Wi i).toScheme) X.X :=
      (HodgeAtoms.schemeStackMap (Wi i).ι).vcomp a
    have hq : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : (schemeStack (Wi i).toScheme).toSchPseudofunctor.obj T),
        (partition.piece i).objects.prop T ((q.app T).toFunctor.obj w) := by
      intro T w
      rcases T with ⟨Tas⟩
      let V : Scheme.{u} := Tas.unop
      let e := Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (Wi i).toScheme) Tas
      let a' : V ⟶ (Wi i).toScheme := e w
      let g : V ⟶ W := a' ≫ (Wi i).ι
      have hmem : ∀ v : V, g v ∈ Wi i := fun v => by
        have hv : (Wi i).ι (a' v) ∈ (Wi i : Set W) := by
          rw [← AlgebraicGeometry.Scheme.Opens.range_ι (U := Wi i)]
          exact Set.mem_range_self (a' v)
        exact hv
      have hbase : (partition.piece i).objects.prop ⟨op V⟩
          ((Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x0) :=
        (hWi_iff i V g).mpr hmem
      have hw : w = e.symm a' := (e.symm_apply_apply w).symm
      let wW : (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) (op W)).symm (𝟙 W)
      let gW : (schemeStack W).toSchPseudofunctor.obj ⟨op V⟩ :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) (op V)).symm g
      have hF : ((schemeStack W).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj wW = gW := by
        have h := StacksBridge.schemeStack_map_toLoc_mapObj (S := W) g.op (𝟙 W)
        rw [StacksBridge.mapObj_eq (𝟙 W),
          StacksBridge.mapObj_eq (g.op.unop ≫ 𝟙 W)] at h
        rw [Category.comp_id] at h
        exact h
      have hnat : (a.app ⟨Tas⟩).toFunctor.obj gW ≅
          (Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x0 := by
        have h := Cat.Hom.toNatIso (a.naturality g.op.toLoc)
        rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor] at h
        have hx := h.app wW
        change (a.app ⟨Tas⟩).toFunctor.obj
              (((schemeStack W).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj wW) ≅
            (Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
              ((a.app ⟨op W⟩).toFunctor.obj wW) at hx
        rw [hF] at hx
        exact hx
      have hqobj : (q.app ⟨Tas⟩).toFunctor.obj w =
          (a.app ⟨Tas⟩).toFunctor.obj gW := by
        rw [hw]
        change (a.app ⟨Tas⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (Wi i).ι).app ⟨Tas⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv
              (P := yoneda.obj (Wi i).toScheme) Tas).symm a')) = _
        rw [HodgeAtoms.Stack.schemeStackMap_app_obj_point (Wi i).ι a']
      rw [hqobj]
      haveI := (partition.piece i).isClosedUnderIsomorphisms
      exact CategoryTheory.ObjectProperty.prop_of_iso
        ((partition.piece i).objects.prop ⟨Tas⟩) hnat.symm hbase
    haveI := (partition.piece i).isClosedUnderMapObj
    refine ⟨ClosedSubstack.lift (partition.piece i) q hq, ?_⟩
    change (Pseudofunctor.StrongTrans.vcomp
      (ClosedSubstack.lift (partition.piece i) q hq)
      (partition.piece i).objects.ι) = q
    exact ClosedSubstack.lift_comp_inclusion (partition.piece i) q hq
  choose ri hri using hlift
  let chartMap : ∀ i : ι,
      StackInGroupoids.Hom (schemeStack (Wi i).toScheme) Y :=
    fun i => (HodgeAtoms.schemeStackMap (Wi i).ι).vcomp a
  have hChartEt : ∀ i : ι,
      IsRepresentableWith (HoldsViaSome @Etale) (chartMap i) := by
    intro i
    have hpre : MorphismProperty.presheaf @Etale (yoneda.map (Wi i).ι) :=
      MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance
    have hmap : IsRepresentableWith (HoldsViaSome @Etale)
        (HodgeAtoms.schemeStackMap (Wi i).ι) :=
      isRepresentableEtale_of_presheaf
        (W := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj W)
        (yoneda.map (Wi i).ι) hpre
    exact compositionRepresentableEtale
      (HodgeAtoms.schemeStackMap (Wi i).ι) a hmap haE
  let Zi : ι → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := fun i =>
    { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (Wi i).toScheme,
      v := chartMap i,
      isEtale := hChartEt i }
  let Zt : ULift.{u + 1} ι → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    fun j => Zi j.down
  have hcov : (etaleTopology Y.toSchPseudofunctor).CoversTop Zt := by
    have h := atlas_open_charts_coversTop hX.1 W a haE haS (ULift.{u + 1} ι)
      (fun j : ULift.{u + 1} ι => (Wi j.down).toScheme)
      (fun j => (Wi j.down).ι)
      (fun j => by infer_instance)
      (fun t => by
        obtain ⟨i, hw⟩ := hcover t
        have hw' : t ∈ Set.range (Wi i).ι := by
          rw [AlgebraicGeometry.Scheme.Opens.range_ι]
          exact hw
        obtain ⟨w, hw_eq⟩ := hw'
        exact ⟨ULift.up i, w, hw_eq⟩)
    have hfam : (fun j : ULift.{u + 1} ι => atlasOpenChart W a haE
        (Wi j.down).toScheme (Wi j.down).ι (by infer_instance)) = Zt := by
      funext j
      dsimp only [Zt, Zi, chartMap, hChartEt]
      exact atlasOpenChart_eq_mk W a haE (Wi j.down).toScheme (Wi j.down).ι
        (by infer_instance)
    rw [← hfam]
    exact h
  have hdata : ∀ i : ι,
      ∃ (qE : (projectiveBundleTestEtalePullback hX.1 G (Zi i).v).LocalGeneratorsData.{u + 1}),
        qE.IsLocallyFreeData ∧
        (∀ k, Nonempty ((qE.generators k).I ≃ Fin r)) ∧
        (G.over (Zi i)).IsQuasicoherent := by
    intro i
    let T : Scheme.{u} := (Wi i).toScheme
    let hT : IsDeligneMumford (schemeStack T) := schemeStack_isDeligneMumford T
    let x_i : StackInGroupoids.Hom (schemeStack T) Y := chartMap i
    have hx_i : IsRepresentableWith (HoldsViaSome @Etale) x_i := hChartEt i
    -- Rank of the piece pullback, pulled back to the scheme chart.
    have hPull_i : EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison (schemeStack T)).inv).obj
          ((Sheaf.modulePullback (structureSheafCommRing
              ((partition.piece i).toStackOver X).X.toSchPseudofunctor)
            (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
            (Φ(ri i, (hPiece i).1, hT))).obj
            ((potPiecePullback hX partition hPiece i).obj M))) r :=
      etaleModuleHasRank_modulePullback (hPiece i).1 hT (ri i)
        ((potPiecePullback hX partition hPiece i).obj M) r (hRank i)
    -- Identify the chart pullback with this piece pullback.
    obtain ⟨φ_M, -⟩ := sheafOfModules_restrictScalars_cancel_iso compX M
    let P_i_fun : SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⥤
        SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) :=
      Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (Φ(x_i, hX.1, hT))
    let e1 : projectiveBundleTestEtalePullback hX.1 G x_i ≅
        P_i_fun.obj M :=
      projectiveBundleTestEtalePullbackIso (hY := hX.1) (F := G) x_i ≪≫
        P_i_fun.mapIso φ_M
    let eComp :
        P_i_fun ≅
          (Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
              (structureSheafCommRing (schemeStack W).toSchPseudofunctor)
              (Φ(a, hX.1, schemeStack_isDeligneMumford W)) ⋙
            Sheaf.modulePullback (structureSheafCommRing (schemeStack W).toSchPseudofunctor)
              (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
              (Φ(HodgeAtoms.schemeStackMap (Wi i).ι,
                schemeStack_isDeligneMumford W, hT))) :=
      (CategoryTheory.Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposCompositionIso a (HodgeAtoms.schemeStackMap (Wi i).ι)
          hX.1 (schemeStack_isDeligneMumford W) hT) ≪≫
        CategoryTheory.Sheaf.modulePullbackCompIso.{u + 1}
          (inducedEtaleRingedToposMorphism a hX.1 (schemeStack_isDeligneMumford W))
          (inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap (Wi i).ι)
            (schemeStack_isDeligneMumford W) hT))
    obtain ⟨eSq⟩ := HodgeAtoms.Stack.modulePullback_square_iso
      (schemeStack_isDeligneMumford W) hX.1 hT (hPiece i).1
      a (HodgeAtoms.schemeStackMap (Wi i).ι)
      (((partition.piece i).inclusionOver X).left) (ri i)
      (eqToIso (hri i))
    let PR_i : SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) :=
      ((Sheaf.modulePullback (structureSheafCommRing
            ((partition.piece i).toStackOver X).X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
          (Φ(ri i, (hPiece i).1, hT))).obj
        ((potPiecePullback hX partition hPiece i).obj M))
    let ePB_PR : projectiveBundleTestEtalePullback hX.1 G x_i ≅ PR_i :=
      e1 ≪≫ eComp.app M ≪≫ eSq.symm.app M
    have hRankPB_i : EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison (schemeStack T)).inv).obj
          (projectiveBundleTestEtalePullback hX.1 G x_i)) r :=
      etaleModuleHasRank_of_iso
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison (schemeStack T)).inv).mapIso ePB_PR.symm) hPull_i
    obtain ⟨q0, hq0, hr0⟩ := hRankPB_i.exists_frames
    obtain ⟨qE, hqE, hrE⟩ := rankData_of_restrictScalars_cancel
      (structureSheafComparison (schemeStack T))
      (projectiveBundleTestEtalePullback hX.1 G x_i) r q0 hq0 hr0
    have hPB_qc : (projectiveBundleTestEtalePullback hX.1 G x_i).IsQuasicoherent := by
      letI : qE.IsLocallyFreeData := hqE
      exact qE.quasiCoherentData.isQuasicoherent
    let Nraw_i : SheafOfModules.{u + 1}
        (ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over (Zi i))) :=
      (SheafOfModules.overFunctor RingX (Zi i)).obj
        ((SheafOfModules.restrictScalars.{u + 1} compX.hom).obj G)
    obtain ⟨eSl⟩ := projectiveBundleTestEtalePullback_sliceComparison
      (hY := hX.1) (F := G) x_i hx_i
    have hNormal_qc :
        ((normalChartSliceModules hX.1 (Zi i)).obj Nraw_i).IsQuasicoherent :=
      CategoryTheory.ObjectProperty.prop_of_iso _ eSl hPB_qc
    have hNraw_qc : Nraw_i.IsQuasicoherent :=
      (normalChartSliceModules_isQuasicoherent_iff hX.1 (Zi i) Nraw_i).mpr hNormal_qc
    let Mslice_i : SheafOfModules.{u + 1}
        (ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over (Zi i))) :=
      (SheafOfModules.overFunctor RingX (Zi i)).obj M
    have hMslice_qc : Mslice_i.IsQuasicoherent :=
      CategoryTheory.ObjectProperty.prop_of_iso _
        ((SheafOfModules.overFunctor RingX (Zi i)).mapIso φ_M) hNraw_qc
    have hGslice_qc : (G.over (Zi i)).IsQuasicoherent := by
      let eRing :
          ((etaleTopology Y.toSchPseudofunctor).overPullback RingCat.{u + 1} (Zi i)).obj
              (structureSheaf Y.toSchPseudofunctor) ≅
            ((etaleTopology Y.toSchPseudofunctor).overPullback RingCat.{u + 1} (Zi i)).obj
              (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) :=
        ((etaleTopology Y.toSchPseudofunctor).overPullback RingCat.{u + 1} (Zi i)).mapIso
          (structureSheafComparison Y).symm
      exact isQuasicoherent_restrictScalars_of_iso eRing hMslice_qc
    exact ⟨qE, hqE, hrE, hGslice_qc⟩
  choose qE hqE hrE hSlice_qc using hdata
  have hG : G.IsQuasicoherent := by
    letI : ∀ j : ULift.{u + 1} ι, (G.over (Zt j)).IsQuasicoherent :=
      fun j => hSlice_qc j.down
    exact SheafOfModules.IsQuasicoherent.of_coversTop G Zt hcov
  have hqZi : ∀ i : ι, ∃ q : (G.over (Zi i)).LocalGeneratorsData.{u + 1},
      q.IsLocallyFreeData ∧ ∀ k, Nonempty ((q.generators k).I ≃ Fin r) := by
    intro i
    obtain ⟨q, hq, hr⟩ := etaleModuleHasRank_over_chart hX.1 G r hG (Zi i).v (Zi i).isEtale
      (qE i) (hqE i) (hrE i)
    exact ⟨q, hq, hr⟩
  choose qZ hqZ hrZ using hqZi
  let D : ∀ j : ULift.{u + 1} ι, (G.over (Zt j)).LocalGeneratorsData.{u + 1} :=
    fun j => qZ j.down
  have hD_lf : ∀ j, (D j).IsLocallyFreeData := fun j => hqZ j.down
  have hD_rk : ∀ (j : ULift.{u + 1} ι) (k : (D j).I),
      Nonempty (((D j).generators k).I ≃ Fin r) := fun j k => hrZ j.down k
  haveI : ∀ j, (D j).IsLocallyFreeData := hD_lf
  let q : G.LocalGeneratorsData.{u + 1} :=
    { I := (j : ULift.{u + 1} ι) × (D j).I
      X := fun p => ((D p.1).X p.2).left
      coversTop := hcov.over (Y := fun j : ULift.{u + 1} ι => (D j).X)
        (fun j => (D j).coversTop)
      generators := fun p => ((D p.1).generators p.2).ofIteratedSlice }
  have hq_lf : q.IsLocallyFreeData := by
    constructor
    intro p
    dsimp only [q] at p ⊢
    exact SheafOfModules.GeneratingSections.isIso_ofIteratedSlice_π
      ((D p.1).generators p.2)
  change EtaleModuleHasRank G r
  refine EtaleModuleHasRank.intro q hq_lf ?_
  intro i
  exact ⟨(Equiv.cast (SheafOfModules.GeneratingSections.ofIteratedSlice_I
    ((D i.1).generators i.2))).trans (hD_rk i.1 i.2).some⟩

end HodgeAtoms.Stack
