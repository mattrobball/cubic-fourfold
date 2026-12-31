module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictModuleToSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_dual.scheme_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.def.chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.scheme_object_site
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictModuleToSchemeCharts
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.section_pullback_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.api
import HodgeAtoms.Nodes.def.stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.def.stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists

/-!
# Single-chart étale transport bijection and scalar linearity
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Charts" X => InducedCategory
  (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)
local notation "TopChart" S =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj ⊤

/-- The morphism from a stored scheme chart of an algebraic space to the space is
representable by étale maps. -/
theorem chartToX_isEtale (X : AlgSpace.{u}) (U : Charts X) :
    IsRepresentableWith (HoldsViaSome @Etale) U.toX :=
  compositionRepresentableEtale _ U.object.v
    ((isEtaleSpaceHom_iff U.chart.inv).1 (iso_isEtaleSpaceHom U.chart.symm)) U.object.isEtale

/-- The canonical section pair over the top Zariski open of a scheme chart `U` of `X`,
whose underlying map of algebraic spaces is `(⊤_U).ι ≫ U.chart.inv`. -/
def chartTopSectionPair (X : AlgSpace.{u}) (U : Charts X) :
    ((sectionPairFunctor U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U)).obj U.object).obj.obj
      (op (TopChart U.U)) := by
  refine ⟨AlgSpace.ofScheme.map (U.U.restrictFunctor.obj ⊤).hom ≫ U.chart.inv, ?_⟩
  have hv : (TopChart U.U).v =
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (⊤ : U.U.Opens).ι)).vcomp
        (Pseudofunctor.StrongTrans.id (schemeStack U.U).toSchPseudofunctor) :=
    (zariskiRestrictionObj_comparison_id_v U.U ⊤).trans
      (congrArg _ (schemeEtaleComparisonFunctor_id_obj_v U.U))
  have h1 : HodgeAtoms.Stack.ofPresheafHom
      (AlgSpace.ofScheme.map (U.U.restrictFunctor.obj ⊤).hom ≫ U.chart.inv).hom =
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (⊤ : U.U.Opens).ι)).vcomp
        (HodgeAtoms.Stack.ofPresheafHom U.chart.inv.hom) :=
    ofPresheafHom_comp_algSpace (A := AlgSpace.ofScheme.obj (U.U.restrictFunctor.obj ⊤).left)
      (B := AlgSpace.ofScheme.obj U.U) (C := U.object.V)
      (AlgSpace.ofScheme.map (U.U.restrictFunctor.obj ⊤).hom).hom U.chart.inv.hom
  refine eqToIso (congrArg (·.vcomp U.object.v) h1) ≪≫
    Pseudofunctor.StrongTrans.associator _ _ _ ≪≫
    ?_ ≪≫ eqToIso (congrArg (·.vcomp U.toX) hv.symm)
  exact Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
    (Pseudofunctor.StrongTrans.rightUnitor _).symm U.toX

/-- The first component of `chartTopSectionPair` is `(⊤_U).ι ≫ U.chart.inv`. -/
theorem chartTopSectionPair_fst (X : AlgSpace.{u}) (U : Charts X) :
    (chartTopSectionPair X U).1 =
      AlgSpace.ofScheme.map (U.U.restrictFunctor.obj ⊤).hom ≫ U.chart.inv := by
  rfl

/-- The first component of `chartTopSectionPair` is an isomorphism of algebraic spaces. -/
theorem chartTopSectionPair_fst_isIso (X : AlgSpace.{u}) (U : Charts X) :
    IsIso (chartTopSectionPair X U).1 := by
  rw [chartTopSectionPair_fst]
  have htop : IsIso (U.U.restrictFunctor.obj ⊤).hom := by
    change IsIso (⊤ : U.U.Opens).ι
    rw [← Scheme.topIso_hom U.U]
    infer_instance
  infer_instance

/-- Pulling back étale sections of a module on `X` along `chartTopSectionPair` is bijective. -/
theorem etaleSectionPullbackPub_chartTop_bijective (X : AlgSpace.{u})
    (M : DifferentialStackModules (ofAlgSpace X)) (U : Charts X) :
    Function.Bijective (fun s : M.val.obj (op U.object) =>
      etaleSectionPullbackPub U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U) M U.object
        (TopChart U.U) (chartTopSectionPair X U) s) := by
  have : IsIso (chartTopSectionPair X U).1 := chartTopSectionPair_fst_isIso X U
  exact etaleSectionPullbackPub_bijective_of_isIso (algebraicSpace_isDeligneMumford X) (SDM U.U)
    U.toX (chartToX_isEtale X U) M U.object (TopChart U.U) (chartTopSectionPair X U)

/-- The underlying type of sections of `(restrictModuleToSchemeCharts X).obj M` over `U` is
`M.val.obj (op U.object)`. -/
theorem restrictModuleToSchemeCharts_obj_eq (X : AlgSpace.{u})
    (M : DifferentialStackModules (ofAlgSpace X)) (U : Charts X) :
    (((restrictModuleToSchemeCharts X).obj M).val.obj (op U) : Type (u + 1)) =
      (M.val.obj (op U.object) : Type (u + 1)) := by
  rfl

/-- Restriction of sections of `(restrictModuleToSchemeCharts X).obj M` along a chart arrow
`f : V ⟶ U` agrees with restriction in `M` along `f.hom`. -/
theorem restrictModuleToSchemeCharts_map_apply (X : AlgSpace.{u})
    (M : DifferentialStackModules (ofAlgSpace X)) {V U : Charts X} (f : V ⟶ U)
    (s : M.val.obj (op U.object)) :
    (((restrictModuleToSchemeCharts X).obj M).val.map f.op
      (cast (restrictModuleToSchemeCharts_obj_eq X M U).symm s)) =
      cast (restrictModuleToSchemeCharts_obj_eq X M V).symm (M.val.map f.hom.op s) := by
  rfl

/-- The scalar action of a chart-realization ring section on `(restrictModuleToSchemeCharts X).obj M`
is the action of the corresponding `chartRingSection` on `M`. -/
theorem restrictModuleToSchemeCharts_smul (X : AlgSpace.{u})
    (M : DifferentialStackModules (ofAlgSpace X)) (U : Charts X)
    (a : (O X).obj.obj (op U)) (s : M.val.obj (op U.object)) :
    (a • (cast (restrictModuleToSchemeCharts_obj_eq X M U).symm s) :
      ((restrictModuleToSchemeCharts X).obj M).val.obj (op U)) =
      cast (restrictModuleToSchemeCharts_obj_eq X M U).symm
        (chartRingSection (ofAlgSpace X) U.object a • s) := by
  let SX := (ofAlgSpace X).toSchPseudofunctor
  let J := Et X
  let K := etaleTopology SX
  let G := inducedFunctor (fun Q : SchemeChartEtaleObjectData SX => Q.object)
  have : G.IsDenseSubsite J K := schemeChartsDense X
  let RC : Sheaf J CommRingCat.{u + 1} :=
    ⟨chartRealizationStructureRingPresheaf SX,
      (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
  let e : RC ≅ (G.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj
      (structureSheafCommRing SX) :=
    sheafificationIso RC ≪≫
      (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility J K G CommRingCat.{u + 1}).app
        (structurePresheaf SX)
  have hcompat :
      toSheafify J (G.op ⋙ structurePresheaf SX) ≫
        ((Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility J K G CommRingCat.{u + 1}).hom.app
          (structurePresheaf SX)).hom =
        Functor.whiskerLeft G.op (toSheafify K (structurePresheaf SX)) := by
    have : G.IsDenseSubsite J K := schemeChartsDense X
    have h3 : Functor.whiskerLeft G.op
        ((Functor.IsDenseSubsite.sheafifyAdjunctionOfIsEquivalence J K G CommRingCat.{u + 1}).unit.app
          (structurePresheaf SX)) =
        toSheafify J (G.op ⋙ structurePresheaf SX) ≫
          ((G.sheafPushforwardContinuous CommRingCat.{u + 1} J K).asEquivalence.counitInv.app _).hom := by
      have := Functor.IsDenseSubsite.isLocallyFull J K G
      have := Functor.IsDenseSubsite.isCoverDense J K G
      rw [← Adjunction.homEquiv_id, Functor.IsDenseSubsite.sheafifyAdjunctionOfIsEquivalence,
        Adjunction.mkOfHomEquiv_homEquiv]
      change Functor.whiskerLeft G.op (Functor.IsCoverDense.restrictHomEquivHom
        (((sheafificationAdjunction J CommRingCat.{u + 1}).homEquiv _ _)
          (((G.sheafPushforwardContinuous CommRingCat.{u + 1} J K).asEquivalence.symm.toAdjunction.homEquiv _ _)
            (𝟙 _)))) = _
      refine (Functor.IsCoverDense.restrictHomEquivHom.symm_apply_apply _).trans ?_
      rw [Adjunction.homEquiv_id, Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app]
      rfl
    have hα : (Functor.IsDenseSubsite.sheafifyOfIsEquivalenceCompIso J K G CommRingCat.{u + 1}).inv.app
          (structurePresheaf SX) =
        (G.sheafPushforwardContinuous CommRingCat.{u + 1} J K).asEquivalence.counitInv.app _ := by
      have h : (Functor.IsDenseSubsite.sheafifyOfIsEquivalenceCompIso J K G CommRingCat.{u + 1}).inv.app
            (structurePresheaf SX) =
          ((𝟙 _ ≫ (G.sheafPushforwardContinuous CommRingCat.{u + 1} J K).asEquivalence.counitInv.app
            ((presheafToSheaf J CommRingCat.{u + 1}).obj (G.op ⋙ structurePresheaf SX))) ≫ 𝟙 _) ≫ 𝟙 _ := rfl
      refine h.trans ?_
      simp only [Category.id_comp, Category.comp_id]
      rfl
    have hc : (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility J K G CommRingCat.{u + 1}).hom.app
          (structurePresheaf SX) =
        (Functor.IsDenseSubsite.sheafifyOfIsEquivalenceCompIso J K G CommRingCat.{u + 1}).inv.app
          (structurePresheaf SX) ≫
          (G.sheafPushforwardContinuous CommRingCat.{u + 1} J K).map
            (((Functor.IsDenseSubsite.sheafifyAdjunctionOfIsEquivalence J K G CommRingCat.{u + 1}).leftAdjointUniq
              (sheafificationAdjunction K CommRingCat.{u + 1})).hom.app (structurePresheaf SX)) := rfl
    rw [hc, hα]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) h3.symm).trans ?_
    exact (Functor.whiskerLeft_comp _ _ _).symm.trans (congrArg (Functor.whiskerLeft G.op)
      (Adjunction.unit_leftAdjointUniq_hom_app
        (Functor.IsDenseSubsite.sheafifyAdjunctionOfIsEquivalence J K G CommRingCat.{u + 1})
        (sheafificationAdjunction K CommRingCat.{u + 1}) (structurePresheaf SX)))
  have heq : (e.hom.hom.app (op U)) a = chartRingSection (ofAlgSpace X) U.object a := by
    rw [chartRingSection_eq]
    have h1 := congrArg (fun η => η.app (op U) a) hcompat
    exact h1
  change (((e.hom.hom.app (op U)) a) • s : M.val.obj (op U.object)) =
    chartRingSection (ofAlgSpace X) U.object a • s
  rw [heq]

/-- On the Zariski realization of an étale module, scalar multiplication over `⊤` coincides with
the étale scalar action through the sheafification of the restricted global section. -/
theorem etaleZariskiDirectImage_smul_top (P : Scheme.{u})
    (M : DifferentialStackModules (schemeStack P)) (r : Γ(P, ⊤))
    (m : M.val.obj (op (TopChart P))) :
    cast (etaleZariskiDirectImage_obj_eq_top P M ⊤)
      ((r : P.ringCatSheaf.obj.obj (op ⊤)) •
        (cast (etaleZariskiDirectImage_obj_eq_top P M ⊤).symm m :
          (schemeEtaleZariskiModulePresheaf P M).obj (op ⊤))) =
      ((toSheafify (etaleTopology (schemeStack P).toSchPseudofunctor)
          (structurePresheaf (schemeStack P).toSchPseudofunctor)).app (op (TopChart P))
        ((representedGlobalSectionsEvaluation (⊤ : P.Opens).toScheme).symm
          (P.restrictFunctorΓ.inv.app (op ⊤) r)) • m) := by
  let εP := etaleZariskiRingedToposMorphism P
  let ρ := (RingedToposMorphism.ringedInverseDirectAdjunction εP.geometric).homEquiv _ _
    εP.structureMap
  have hsmul := moduleDirectImage_smul_app εP M
    (op (AsSmall.equiv.functor.obj (⊤ : P.Opens))) (ULift.up r) m
  have hact := moduleDirectImageOverDirectImageRing_smul_app εP M
    (op (AsSmall.equiv.functor.obj (⊤ : P.Opens)))
    ((RingCat.Hom.hom (((sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map ρ).hom.app
      (op (AsSmall.equiv.functor.obj (⊤ : P.Opens))))) (ULift.up r)) m
  have hring := etaleZariskiStructureMapOnOpens P ⊤ r
  let J := (AsSmall.equiv : P.Opens ≌ AsSmall.{u + 1} P.Opens).inverse.inducedTopology
    (Opens.grothendieckTopology P)
  let : @BraidedCategory (Sheaf J (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesLimitsOfSize.{0, 0} εP.geometric.R := εP.geometric.adj.rightAdjoint_preservesLimits
  let : PreservesFiniteProducts εP.geometric.R := inferInstance
  let : εP.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts εP.geometric.R
  have hμ : ∀ (A B : Sheaf (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u + 1)))
      (p : (εP.geometric.R.obj A).obj.obj (op (AsSmall.equiv.functor.obj (⊤ : P.Opens))) ×
           (εP.geometric.R.obj B).obj.obj (op (AsSmall.equiv.functor.obj (⊤ : P.Opens)))),
      (Functor.LaxMonoidal.μ εP.geometric.R A B).hom.app
        (op (AsSmall.equiv.functor.obj (⊤ : P.Opens))) p = p := by
    intro A B p
    have h1 := ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst εP.geometric.R A B))
      (op (AsSmall.equiv.functor.obj (⊤ : P.Opens)))) p
    have h2 := ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd εP.geometric.R A B))
      (op (AsSmall.equiv.functor.obj (⊤ : P.Opens)))) p
    exact Prod.ext h1 h2
  refine hsmul.trans (hact.trans ?_)
  change (εP.geometric.R.map (moduleSheafScalarAction (structureSheafCommRing (schemeStack P).toSchPseudofunctor) M)).hom.app
      (op (AsSmall.equiv.functor.obj (⊤ : P.Opens)))
      ((Functor.LaxMonoidal.μ εP.geometric.R _ _).hom.app
        (op (AsSmall.equiv.functor.obj (⊤ : P.Opens)))
        (ρ.hom.app (op (AsSmall.equiv.functor.obj (⊤ : P.Opens))) (ULift.up r), m)) = _
  rw [hμ]
  let rEt : (structureSheafCommRing (schemeStack P).toSchPseudofunctor).obj.obj (op (TopChart P)) :=
    ρ.hom.app (op (AsSmall.equiv.functor.obj (⊤ : P.Opens))) (ULift.up r)
  change rEt • m = _
  exact congrArg (· • m) hring

/-- Pulling back a section along `chartTopSectionPair` intertwines scalar multiplication by a
global function on `U.object` with scalar multiplication by its image under `schemeChartRingEquiv`
in `schemeEtaleZariskiModulePresheaf U.U`. -/
theorem etaleSectionPullbackPub_chartTop_smul (X : AlgSpace.{u})
    (M : DifferentialStackModules (ofAlgSpace X)) (U : Charts X)
    (a : (O X).obj.obj (op U)) (s : M.val.obj (op U.object)) :
    let hX := algebraicSpace_isDeligneMumford X
    let hU := SDM U.U
    let MU := (Sheaf.modulePullback.{u + 1}
      (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack U.U).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism U.toX hX hU)).obj M
    etaleSectionPullbackPub U.toX hX hU M U.object (TopChart U.U) (chartTopSectionPair X U)
        (chartRingSection (ofAlgSpace X) U.object a • s) =
      cast (etaleZariskiDirectImage_obj_eq_top U.U MU ⊤)
        ((schemeChartRingEquiv X U a : U.U.ringCatSheaf.obj.obj (op ⊤)) •
          (cast (etaleZariskiDirectImage_obj_eq_top U.U MU ⊤).symm
            (etaleSectionPullbackPub U.toX hX hU M U.object (TopChart U.U)
              (chartTopSectionPair X U) s) :
            (schemeEtaleZariskiModulePresheaf U.U MU).obj (op ⊤))) := by
  intro hX hU MU
  rw [etaleSectionPullbackPub_smul, etaleZariskiDirectImage_smul_top]
  have htop : (U.U.restrictFunctorΓ.inv.app (op ⊤)) (schemeChartRingEquiv X U a) =
      ((⊤ : U.U.Opens).ι).appTop (schemeChartRingEquiv X U a) := by
    rw [Scheme.restrictFunctorΓ_inv_app]
    simp only [Scheme.Hom.appTop]
    exact congrArg (fun f => U.U.presheaf.map f (schemeChartRingEquiv X U a))
      (Subsingleton.elim _ _)
  have htrans : globalFunctionsMap (chartTopSectionPair X U).1.hom a =
      (representedGlobalSectionsEvaluation (⊤ : U.U.Opens).toScheme).symm
        (U.U.restrictFunctorΓ.inv.app (op ⊤) (schemeChartRingEquiv X U a)) := by
    rw [htop, chartTopSectionPair_fst]
    have hcomp := globalFunctionsMap_comp_apply
      (AlgSpace.ofScheme.map (U.U.restrictFunctor.obj ⊤).hom).hom U.chart.inv.hom a
    refine hcomp.symm.trans ?_
    rw [schemeChartRingEquiv_apply]
    have htr := representedGlobalSectionsEvaluation_transport U.U (⊤ : U.U.Opens).toScheme
      (⊤ : U.U.Opens).ι (representedGlobalSectionsEvaluation U.U (globalFunctionsMap U.chart.inv.hom a))
    rw [RingEquiv.symm_apply_apply] at htr
    exact htr
  rw [htrans, chartRingSection_eq]

end HodgeAtoms.Stack
