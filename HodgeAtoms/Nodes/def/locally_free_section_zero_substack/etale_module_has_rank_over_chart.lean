module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_slice_comparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_restriction
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.ringed_topos_pullback_locally_free
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.slice_transport_qc
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_site_point_lift
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_full_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.RestrictScalarsEquivalence
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.FlatBaseChangeColimits
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.PullbackULift
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UniverseLiftExact
import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
import StacksFrontier.AlgebraicGeometry.Simplicial.ZariskiCoversTop
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces Opposite HodgeAtoms.SchemeEtaleZariski
  _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Transport of frames from a scheme chart to the slice over the chart object: if the étale
pullback of `G` along a representable étale chart `x : h_T ⟶ Y` admits rank-`ρ` frames, then
the restriction of `G` to the slice over the chart object `{T, x}` admits rank-`ρ` frames. -/
theorem etaleModuleHasRank_over_chart {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y)
    (G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)) (ρ : ℕ)
    (hG : SheafOfModules.isQuasicoherent (structureSheaf Y.toSchPseudofunctor) G)
    {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
    (qE : (projectiveBundleTestEtalePullback hY G x).LocalGeneratorsData.{u + 1, u + 1, u + 1, u + 1})
    (hqE : qE.IsLocallyFreeData)
    (hrankE : ∀ i, Nonempty ((qE.generators i).I ≃ Fin ρ)) :
    ∃ q : (G.over { V := AlgSpace.ofScheme.obj T, v := x, isEtale := hx }).LocalGeneratorsData.{u + 1, u + 1, u + 1, u + 1},
      q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin ρ) := by
  classical
  let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj T, v := x, isEtale := hx }
  let E := projectiveBundleTestEtalePullback hY G x
  let Gslice := (SheafOfModules.overFunctor
    (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) Z).obj
    ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj G)
  obtain ⟨eSlice⟩ := projectiveBundleTestEtalePullback_sliceComparison hY G x hx
  dsimp only at eSlice
  haveI := normalChartSliceModules_isEquivalence_general hY Z
  haveI := hqE

  -- Slice transport along the chart equivalence, via pushforward along the forgetful functor.
  let UZ := (ofAlgSpace Z.V).toSchPseudofunctor
  let JZ := etaleTopology UZ
  let Jsl := (etaleTopology Y.toSchPseudofunctor).over Z
  let RY := structureSheafCommRing Y.toSchPseudofunctor
  let RZ := structureSheafCommRing UZ
  obtain ⟨ηe, εe, -, -⟩ := sliceSiteInverse hY Z
  let eSite : AlgebraicSpaceEtaleObject UZ ≌ Over Z :=
    CategoryTheory.Equivalence.mk (sliceChartFunctor hY Z) (sliceForgetFunctor hY Z)
      ηe.symm εe
  haveI : (sliceChartFunctor hY Z).IsDenseSubsite JZ Jsl := sliceChartDense hY Z
  haveI : (sliceChartFunctor hY Z).IsContinuous JZ Jsl := inferInstance
  haveI : (sliceChartFunctor hY Z).IsCocontinuous JZ Jsl := inferInstance
  haveI : eSite.functor.IsDenseSubsite JZ Jsl :=
    inferInstanceAs ((sliceChartFunctor hY Z).IsDenseSubsite JZ Jsl)
  haveI : eSite.functor.IsContinuous JZ Jsl :=
    inferInstanceAs ((sliceChartFunctor hY Z).IsContinuous JZ Jsl)
  haveI : eSite.functor.IsCocontinuous JZ Jsl :=
    inferInstanceAs ((sliceChartFunctor hY Z).IsCocontinuous JZ Jsl)
  have hΨcont : (sliceForgetFunctor hY Z).IsContinuous Jsl JZ :=
    eSite.toAdjunction.isContinuous_of_isCocontinuous JZ Jsl
  haveI : eSite.inverse.IsContinuous Jsl JZ := hΨcont
  haveI : (sliceForgetFunctor hY Z).IsContinuous Jsl JZ := hΨcont
  let φ₃ : ringCatSheaf RZ ⟶
      (eSite.functor.sheafPushforwardContinuous RingCat.{u + 1} JZ Jsl).obj
        (ringCatSheaf (RY.over Z)) :=
    (sheafCompose JZ (forget₂ CommRingCat RingCat.{u + 1})).map
      (normalChartSliceStructureIso hY Z).inv
  haveI : IsIso φ₃ :=
    Functor.map_isIso (sheafCompose JZ (forget₂ CommRingCat RingCat.{u + 1}))
      (normalChartSliceStructureIso hY Z).inv
  let adj := eSite.toAdjunction
  let shAdj := adj.sheafPushforwardContinuous (E := RingCat.{u + 1}) JZ Jsl
  let ψ₃ : ringCatSheaf (RY.over Z) ⟶
      (eSite.inverse.sheafPushforwardContinuous RingCat.{u + 1} Jsl JZ).obj
        (ringCatSheaf RZ) :=
    shAdj.unit.app (ringCatSheaf (RY.over Z)) ≫
      (eSite.inverse.sheafPushforwardContinuous RingCat.{u + 1} Jsl JZ).map (inv φ₃)
  have H₁ : Functor.whiskerRight (NatTrans.op eSite.counit) (ringCatSheaf (RY.over Z)).obj =
      ψ₃.hom ≫ eSite.inverse.op.whiskerLeft φ₃.hom := by
    ext U' : 2
    simp [ψ₃, shAdj, adj, Adjunction.sheafPushforwardContinuous_unit_app_hom_app]
  have H₂ : φ₃.hom ≫ eSite.functor.op.whiskerLeft ψ₃.hom ≫
      Functor.whiskerRight (NatTrans.op eSite.unit) (ringCatSheaf RZ).obj =
      𝟙 (ringCatSheaf RZ).obj := by
    ext U' : 2
    have hn : ((inv φ₃).hom.app (op (eSite.inverse.obj (eSite.functor.obj (Opposite.unop U'))))) ≫
        (ringCatSheaf RZ).obj.map (eSite.unit.app (Opposite.unop U')).op =
        (ringCatSheaf (RY.over Z)).obj.map (eSite.functor.map (eSite.unit.app (Opposite.unop U'))).op ≫
          (inv φ₃).hom.app U' :=
      ((inv φ₃).hom.naturality (eSite.unit.app (Opposite.unop U')).op).symm
    have htri : eSite.functor.map (eSite.unit.app (Opposite.unop U')) ≫
        adj.counit.app (eSite.functor.obj (Opposite.unop U')) = 𝟙 _ :=
      adj.left_triangle_components _
    dsimp only [Functor.id_obj] at htri
    change φ₃.hom.app U' ≫
        ((ringCatSheaf (RY.over Z)).obj.map (adj.counit.app (eSite.functor.obj (Opposite.unop U'))).op ≫
          (inv φ₃).hom.app (op (eSite.inverse.obj (eSite.functor.obj (Opposite.unop U'))))) ≫
        (ringCatSheaf RZ).obj.map (eSite.unit.app (Opposite.unop U')).op = 𝟙 _
    have hid : (ringCatSheaf (RY.over Z)).obj.map
        (eSite.functor.map (eSite.unit.app (Opposite.unop U')) ≫
          adj.counit.app (eSite.functor.obj (Opposite.unop U'))).op =
        𝟙 ((ringCatSheaf (RY.over Z)).obj.obj (op (eSite.functor.obj (Opposite.unop U')))) := by
      rw [htri]
      exact (ringCatSheaf (RY.over Z)).obj.map_id (op (eSite.functor.obj (Opposite.unop U')))
    rw [Category.assoc, hn, ← Category.assoc ((ringCatSheaf (RY.over Z)).obj.map _),
      ← CategoryTheory.Functor.map_comp, ← op_comp]
    erw [hid, Category.id_comp]
    exact congrArg (fun m => m.hom.app U') (IsIso.hom_inv_id φ₃)
  have hψ₃ : IsIso ψ₃ := by
    have hcomp : ∀ U' : (Over Z)ᵒᵖ, IsIso (ψ₃.hom.app U') := by
      intro U'
      have h1 : (Functor.whiskerRight (NatTrans.op eSite.counit)
            (ringCatSheaf (RY.over Z)).obj).app U' =
          ψ₃.hom.app U' ≫ (eSite.inverse.op.whiskerLeft φ₃.hom).app U' :=
        congrFun (congrArg NatTrans.app H₁) U'
      haveI : IsIso (ψ₃.hom.app U' ≫ (eSite.inverse.op.whiskerLeft φ₃.hom).app U') := by
        rw [← h1]
        infer_instance
      haveI : IsIso ((eSite.inverse.op.whiskerLeft φ₃.hom).app U') := by
        rw [Functor.whiskerLeft_app]
        infer_instance
      exact IsIso.of_isIso_comp_right (ψ₃.hom.app U')
        ((eSite.inverse.op.whiskerLeft φ₃.hom).app U')
    haveI : IsIso ψ₃.hom := (NatTrans.isIso_iff_isIso_app ψ₃.hom).mpr hcomp
    exact ⟨⟨inv ψ₃.hom⟩,
      by
        apply CategoryTheory.ObjectProperty.hom_ext
        change ψ₃.hom ≫ inv ψ₃.hom = 𝟙 _
        exact IsIso.hom_inv_id _,
      by
        apply CategoryTheory.ObjectProperty.hom_ext
        change inv ψ₃.hom ≫ ψ₃.hom = 𝟙 _
        exact IsIso.inv_hom_id _⟩
  let ringIsoΨ : ringCatSheaf (RY.over Z) ≅
      ((sliceForgetFunctor hY Z).sheafPushforwardContinuous RingCat.{u + 1} Jsl JZ).obj
        (ringCatSheaf RZ) := asIso ψ₃
  have hEqOver : ∀ W : Over Z,
      (Over.post (sliceForgetFunctor hY Z) :
        Over W ⥤ Over ((sliceForgetFunctor hY Z).obj W)).IsEquivalence := by
    intro W
    haveI : (sliceForgetFunctor hY Z).IsEquivalence := eSite.symm.isEquivalence_functor
    infer_instance
  have hTopIff : ∀ (W : Over Z) (S : Sieve W),
      S ∈ Jsl W ↔ S.functorPushforward (sliceForgetFunctor hY Z) ∈
        JZ ((sliceForgetFunctor hY Z).obj W) := by
    intro W S
    have hcomp : (S.functorPushforward eSite.inverse).functorPushforward eSite.functor =
        (S.pullback (eSite.counit.app W) :
          Sieve (eSite.functor.obj (eSite.inverse.obj W))) := by
      ext Y f
      simp
    have hmem : (S.functorPushforward eSite.inverse).functorPushforward eSite.functor ∈
        Jsl (eSite.functor.obj (eSite.inverse.obj W)) ↔
        S.functorPushforward eSite.inverse ∈ JZ (eSite.inverse.obj W) :=
      CategoryTheory.Functor.IsDenseSubsite.functorPushforward_mem_iff
    rw [hcomp] at hmem
    constructor
    · intro hS
      exact hmem.mp (Jsl.pullback_stable _ hS)
    · intro hS
      have hpb := Jsl.pullback_stable (eSite.counitInv.app W) (hmem.mpr hS)
      rw [← Sieve.pullback_comp] at hpb
      have hid : eSite.counitInv.app W ≫ eSite.counit.app W = 𝟙 W :=
        eSite.counitIso.inv_hom_id_app W
      rw [hid] at hpb
      simpa using hpb
  haveI : HasPullbacks (Over Z) := by
    haveI := etaleSite_hasPullbacks Y.toSchPseudofunctor
    infer_instance
  haveI : ∀ W : Over Z, HasSheafify (Jsl.over W) AddCommGrpCat.{u + 1} :=
    fun W => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ W : Over Z, (Jsl.over W).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    fun W => by infer_instance
  haveI : ∀ W : AlgebraicSpaceEtaleObject UZ,
      HasSheafify (JZ.over W) AddCommGrpCat.{u + 1} :=
    fun W => by infer_instance
  haveI : ∀ W : AlgebraicSpaceEtaleObject UZ,
      (JZ.over W).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    fun W => by infer_instance
  haveI : ∀ (W : Over Z) (Y' : Over W),
      HasSheafify ((Jsl.over W).over Y') AddCommGrpCat.{u + 1} :=
    fun W Y' => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ (W : Over Z) (Y' : Over W),
      ((Jsl.over W).over Y').WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    fun W Y' => by infer_instance
  haveI : ∀ (W : AlgebraicSpaceEtaleObject UZ) (Y' : Over W),
      HasSheafify ((JZ.over W).over Y') AddCommGrpCat.{u + 1} :=
    fun W Y' => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ (W : AlgebraicSpaceEtaleObject UZ) (Y' : Over W),
      ((JZ.over W).over Y').WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    fun W Y' => by infer_instance
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject UZ) := etaleSite_hasPullbacks UZ
  obtain ⟨qPush, hqPush, hrkPush⟩ :=
    pushforward_preserves_rank (sliceForgetFunctor hY Z) hEqOver hTopIff ringIsoΨ
      E ρ qE hqE hrankE
  haveI := hqPush
  have hisoPush : (SheafOfModules.pushforward ringIsoΨ.hom).obj E ≅ Gslice := by
    let eModule := SheafOfModules.pushforwardPushforwardEquivalence eSite φ₃ ψ₃ H₁ H₂
    have hfun : eModule.functor ≅ (normalChartSliceModules hY Z).asEquivalence.functor :=
      NatIso.ofComponents (fun M => eqToIso rfl) (by
        intro X Y f
        ext W : 3
        rfl)
    have hinv : eModule.inverse ≅
        (normalChartSliceModules hY Z).asEquivalence.inverse :=
      Iso.isoInverseOfIsoFunctor hfun
    exact (SheafOfModules.pushforward ringIsoΨ.hom).mapIso eSlice ≪≫
      hinv.app _ ≪≫
      (normalChartSliceModules hY Z).asEquivalence.unitIso.symm.app Gslice
  obtain ⟨qSlice, hqSlice, hrankSlice⟩ :
      ∃ q : Gslice.LocalGeneratorsData.{u + 1},
        q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin ρ) := by
    refine ⟨qPush.ofIsIso hisoPush.hom, inferInstance, fun i => ?_⟩
    have cast_I (U V : Over Z) (h : U = V) (G' : (Gslice.over U).GeneratingSections) :
        (cast (congrArg (fun X => (Gslice.over X).GeneratingSections) h) G').I = G'.I := by
      cases h
      rfl
    have hgenI : ((qPush.ofIsIso hisoPush.hom).generators i).I =
        (qPush.generators ((qPush.ofIsIso_I hisoPush.hom).mp i)).I := by
      change ((qPush.ofIsIso hisoPush.hom).generators i).I =
        (qPush.generators ((qPush.ofIsIso_I hisoPush.hom).mp i)).I
      rw [qPush.ofIsIso_generators hisoPush.hom i]
      rw [cast_I _ _ (congrFun (qPush.ofIsIso_X hisoPush.hom) i).symm,
        SheafOfModules.GeneratingSections.ofEpi_I]
    exact ⟨Equiv.cast hgenI |>.trans (hrkPush _).some⟩
  haveI := hqSlice
  obtain ⟨q', hq', hrank'⟩ :=
    transport_rank_scalars
      (((etaleTopology Y.toSchPseudofunctor).overPullback RingCat.{u + 1} Z).mapIso
        (structureSheafComparison Y).symm) Gslice ρ qSlice hqSlice hrankSlice

  haveI := hq'
  have hiso : ((SheafOfModules.restrictScalars
        ((etaleTopology Y.toSchPseudofunctor).overPullback RingCat.{u + 1} Z |>.map
          (structureSheafComparison Y).symm.hom)).obj Gslice) ≅ G.over Z := by
    refine (SheafOfModules.fullyFaithfulForget _).preimageIso ?_
    exact (Stacks.PresheafOfModules.restrictScalarsCompIdIso
      ((((etaleTopology Y.toSchPseudofunctor).overPullback RingCat.{u + 1} Z).map
        (structureSheafComparison Y).hom).hom)
      ((((etaleTopology Y.toSchPseudofunctor).overPullback RingCat.{u + 1} Z).map
        (structureSheafComparison Y).symm.hom).hom)
      (congrArg (fun f => f.hom) (by simp [← Functor.map_comp] :
        (((etaleTopology Y.toSchPseudofunctor).overPullback RingCat.{u + 1} Z).map
          (structureSheafComparison Y).symm.hom) ≫
        (((etaleTopology Y.toSchPseudofunctor).overPullback RingCat.{u + 1} Z).map
          (structureSheafComparison Y).hom) = 𝟙 _)) (G.over Z).val).symm
  let qZ : (G.over Z).LocalGeneratorsData.{u + 1} := q'.ofIsIso hiso.hom
  have hqZ : qZ.IsLocallyFreeData := inferInstance
  refine ⟨qZ, hqZ, fun i => ?_⟩
  have cast_I (U V : Over Z) (h : U = V) (G' : ((G.over Z).over U).GeneratingSections) :
      (cast (congrArg (fun X => ((G.over Z).over X).GeneratingSections) h) G').I = G'.I := by
    cases h
    rfl
  have hgenI : (qZ.generators i).I =
      (q'.generators ((q'.ofIsIso_I hiso.hom).mp i)).I := by
    change ((q'.ofIsIso hiso.hom).generators i).I =
      (q'.generators ((q'.ofIsIso_I hiso.hom).mp i)).I
    rw [q'.ofIsIso_generators hiso.hom i]
    rw [cast_I _ _ (congrFun (q'.ofIsIso_X hiso.hom) i).symm,
      SheafOfModules.GeneratingSections.ofEpi_I]
  exact ⟨Equiv.cast hgenI |>.trans (hrank' _).some⟩

end HodgeAtoms.Stack

