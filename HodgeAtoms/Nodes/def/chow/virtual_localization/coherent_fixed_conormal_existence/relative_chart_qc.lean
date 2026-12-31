module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.dense_subsite_qc
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictModuleToSchemeCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
import StacksFrontier.Cotangent.Spaces.ConstantBaseRingPresheaf
import StacksFrontier.CategoryTheory.Sites.Modules.FlatMorphisms.RingedSites

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Restriction of a stack module `M` to the slice over an étale chart `V` is quasi-coherent
whenever `(relativeChartRestriction V).obj M` is quasi-coherent on the chart's scheme-object
étale site. -/
theorem isQuasicoherent_over_of_relativeChartRestriction
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hqc : ((relativeChartRestriction V).obj M).IsQuasicoherent) :
    (M.over V).IsQuasicoherent := by
  let A := (ofAlgSpace V.V).toSchPseudofunctor
  let L := schemeObjectSite A
  let J := etaleTopology A
  let K := (etaleTopology X.toSchPseudofunctor).over V
  let j := inducedFunctor (fun Q : SchemeChartEtaleObjectData A => Q.object)
  let F := sliceChartFunctor hX V
  haveI : j.IsDenseSubsite L J := schemeChartsDense V.V
  haveI : F.IsDenseSubsite J K := sliceChartDense hX V
  haveI hL : HasSheafify L CommRingCat.{u + 1} :=
    Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_commRingCat.{u + 1, u + 1, u + 1} L
  haveI hJ : HasSheafify J CommRingCat.{u + 1} :=
    Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_commRingCat.{u + 1, u + 1, u + 1} J
  haveI : HasWeakSheafify L CommRingCat.{u + 1} := hL.isRightAdjoint
  haveI : HasWeakSheafify J CommRingCat.{u + 1} := hJ.isRightAdjoint
  haveI hXsite : HasSheafify (etaleTopology X.toSchPseudofunctor) CommRingCat.{u + 1} :=
    Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_commRingCat.{u + 1, u + 1, u + 1}
      (etaleTopology X.toSchPseudofunctor)
  haveI : HasWeakSheafify (etaleTopology X.toSchPseudofunctor) CommRingCat.{u + 1} :=
    hXsite.isRightAdjoint
  let N := (normalChartSliceModules hX V).obj (M.over V)
  -- Step 1: reflect quasi-coherence from `L = schemeObjectSite A` to `J = etaleTopology A`.
  let RC : Sheaf L CommRingCat.{u + 1} :=
    ⟨chartRealizationStructureRingPresheaf A,
      (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf V.V)⟩
  let eL : RC ≅ (j.sheafPushforwardContinuous CommRingCat.{u + 1} L J).obj
      (structureSheafCommRing A) :=
    sheafificationIso RC ≪≫
      (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility L J j
        CommRingCat.{u + 1}).app
        (structurePresheaf A)
  let φL : (⟨_, chartRealizationStructureRingPresheaf_isSheaf V.V⟩ : Sheaf L RingCat.{u + 1}) ≅
      Stacks.DenseSubsiteModules.ringRestriction L J j
        (ringCatSheaf (structureSheafCommRing A)) :=
    (sheafCompose L (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).mapIso eL
  -- Identify `(relativeChartRestriction V).obj M` with `(restrictModuleToSchemeCharts V.V).obj N`:
  -- both functors are the pushforward along the composite chart functor, and the two
  -- composite ring maps agree by the sheafification computations below.
  have hcomp_qc : ((restrictModuleToSchemeCharts V.V).obj N).IsQuasicoherent := by
    letI := relativeChartSiteFunctor_continuous V
    haveI hcont_jF : (j ⋙ F).IsContinuous L K :=
      Functor.isContinuous_comp j F L J K
    haveI hcont_Fforget : (F ⋙ Over.forget V).IsContinuous J
        (etaleTopology X.toSchPseudofunctor) :=
      Functor.isContinuous_comp F (Over.forget V) J K
        (etaleTopology X.toSchPseudofunctor)
    haveI hcont : (j ⋙ F ⋙ Over.forget V).IsContinuous L
        (etaleTopology X.toSchPseudofunctor) :=
      relativeChartSiteFunctor_continuous V
    let ηX := toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)
    let φrel : (⟨_, chartRealizationStructureRingPresheaf_isSheaf V.V⟩ :
        Sheaf L RingCat.{u + 1}) ⟶
        ((relativeChartSiteFunctor V).sheafPushforwardContinuous RingCat.{u + 1} L
          (etaleTopology X.toSchPseudofunctor)).obj
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) :=
      ⟨{ app := fun U => (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).map
            (ηX.app ((relativeChartSiteFunctor V).op.obj U)),
          naturality := fun U W g =>
            (CategoryTheory.Functor.whiskerRight ηX
              (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).naturality
                ((relativeChartSiteFunctor V).op.map g) }⟩
    let φres : (⟨_, chartRealizationStructureRingPresheaf_isSheaf V.V⟩ :
        Sheaf L RingCat.{u + 1}) ⟶
        (j.sheafPushforwardContinuous RingCat.{u + 1} L J).obj
          (ringCatSheaf (structureSheafCommRing A)) :=
      (sheafCompose L (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map eL.hom
    let φnorm : ringCatSheaf (structureSheafCommRing A) ⟶
        (F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj
          (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over V)) :=
      (sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
        (normalChartSliceStructureIso hX V).inv
    let Ψ : (⟨_, chartRealizationStructureRingPresheaf_isSheaf V.V⟩ :
        Sheaf L RingCat.{u + 1}) ⟶
        ((j ⋙ F ⋙ Over.forget V).sheafPushforwardContinuous RingCat.{u + 1} L
          (etaleTopology X.toSchPseudofunctor)).obj
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) :=
      φres ≫ (j.sheafPushforwardContinuous RingCat.{u + 1} L J).map
        (φnorm ≫ (F.sheafPushforwardContinuous RingCat.{u + 1} J K).map
          (𝟙 (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over V))))
    have hY : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor) :=
      Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
        (structurePresheaf_isSheaf X)
    have hChart : Presheaf.IsSheaf J (structurePresheaf A) :=
      Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
        (structurePresheaf_isSheaf (ofAlgSpace V.V))
    have he : Ψ = φrel := by
      apply CategoryTheory.Sheaf.hom_ext
      ext ⟨Q⟩ a
      have step1 : Ψ.hom.app (op Q) a =
          (normalChartSliceStructureIso hX V).inv.hom.app (op Q.object)
            ((toSheafify J (structurePresheaf A)).app (op (j.obj Q)) a) := by
        have hcompat := congrFun (congrArg (fun f => f.app (op Q))
          (Stacks.CategoryTheory.Functor.IsDenseSubsite.toSheafify_comp_sheafEquivSheafificationCompatibility_hom_app
            L J j CommRingCat.{u + 1} (structurePresheaf A))) a
        exact congrArg (fun t => (normalChartSliceStructureIso hX V).inv.hom.app
          (op Q.object) t) hcompat
      have step2 : φrel.hom.app (op Q) a =
          ηX.app (op ((relativeChartSiteFunctor V).obj Q)) a := rfl
      have key : (isoSheafify (etaleTopology X.toSchPseudofunctor) hY).inv.app
            (op ((relativeChartSiteFunctor V).obj Q)) (Ψ.hom.app (op Q) a) =
          (isoSheafify (etaleTopology X.toSchPseudofunctor) hY).inv.app
            (op ((relativeChartSiteFunctor V).obj Q)) (φrel.hom.app (op Q) a) := by
        rw [step1, step2]
        show (isoSheafify (etaleTopology X.toSchPseudofunctor) hY).inv.app
              (op ((Over.forget V).obj ((sliceChartFunctor hX V).obj Q.object)))
            ((normalChartSliceStructureIso hX V).inv.hom.app (op Q.object)
              ((toSheafify J (structurePresheaf A)).app (op (j.obj Q)) a)) =
          (isoSheafify (etaleTopology X.toSchPseudofunctor) hY).inv.app
            (op ((Over.forget V).obj ((sliceChartFunctor hX V).obj Q.object)))
            (ηX.app (op ((relativeChartSiteFunctor V).obj Q)) a)
        rw [normalChartSliceStructureIso_inv_inv_app_apply hX V hY hChart Q.object
          ((toSheafify J (structurePresheaf A)).app (op (j.obj Q)) a)]
        have eA : (isoSheafify J hChart).inv.app (op Q.object)
            ((toSheafify J (structurePresheaf A)).app (op (j.obj Q)) a) = a := by
          rw [isoSheafify_inv]
          exact congrFun (congrArg (fun f => f.app (op (j.obj Q)))
            (toSheafify_sheafifyLift J (𝟙 (structurePresheaf A)) hChart)) a
        have eX : (isoSheafify (etaleTopology X.toSchPseudofunctor) hY).inv.app
            (op ((Over.forget V).obj ((sliceChartFunctor hX V).obj Q.object)))
            (ηX.app (op ((relativeChartSiteFunctor V).obj Q)) a) = a := by
          rw [isoSheafify_inv]
          exact congrFun (congrArg (fun f => f.app
              (op ((Over.forget V).obj ((sliceChartFunctor hX V).obj Q.object))))
            (toSheafify_sheafifyLift (etaleTopology X.toSchPseudofunctor) (𝟙 _) hY)) a
        rw [eA]
        exact eX.symm
      have hinv := congrArg (fun t => (isoSheafify (etaleTopology X.toSchPseudofunctor)
        hY).hom.app (op ((relativeChartSiteFunctor V).obj Q)) t) key
      have hid : ∀ t, (isoSheafify (etaleTopology X.toSchPseudofunctor) hY).hom.app
            (op ((relativeChartSiteFunctor V).obj Q))
            ((isoSheafify (etaleTopology X.toSchPseudofunctor) hY).inv.app
              (op ((relativeChartSiteFunctor V).obj Q)) t) = t := fun t =>
        congrFun (congrArg (fun f => f.app (op ((relativeChartSiteFunctor V).obj Q)))
          (isoSheafify (etaleTopology X.toSchPseudofunctor) hY).inv_hom_id) t
      exact (hid _).symm.trans (hinv.trans (hid _))
    have eiso : (SheafOfModules.overFunctor
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) V ⋙
          normalChartSliceModules hX V ⋙ restrictModuleToSchemeCharts V.V) ≅
        relativeChartRestriction V := by
      let φ1 : ringCatSheaf (structureSheafCommRing A) ⟶
          ((F ⋙ Over.forget V).sheafPushforwardContinuous RingCat.{u + 1} J
            (etaleTopology X.toSchPseudofunctor)).obj
            (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) :=
        φnorm ≫ (F.sheafPushforwardContinuous RingCat.{u + 1} J K).map
          (𝟙 (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over V)))
      have c2 : (SheafOfModules.overFunctor
            (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) V ⋙
            normalChartSliceModules hX V) ≅
          SheafOfModules.pushforward.{u + 1} (F := F ⋙ Over.forget V) φ1 :=
        SheafOfModules.pushforwardComp.{u + 1} (F := F) (G := Over.forget V)
          (R' := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
          (φ := φnorm)
          (ψ := 𝟙 (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over V)))
      have c3 : (SheafOfModules.pushforward.{u + 1} (F := F ⋙ Over.forget V) φ1 ⋙
            restrictModuleToSchemeCharts V.V) ≅
          SheafOfModules.pushforward.{u + 1} (F := j ⋙ (F ⋙ Over.forget V))
            (φres ≫ (j.sheafPushforwardContinuous RingCat.{u + 1} L J).map φ1) :=
        SheafOfModules.pushforwardComp.{u + 1} (F := j) (G := F ⋙ Over.forget V)
          (φ := φres) (ψ := φ1)
      exact Functor.isoWhiskerRight c2 (restrictModuleToSchemeCharts V.V) ≪≫ c3 ≪≫
        SheafOfModules.pushforwardCongr he
    exact (SheafOfModules.isQuasicoherent _).prop_of_iso (eiso.app M).symm hqc
  have hEqL : ∀ Q : InducedCategory (AlgebraicSpaceEtaleObject A)
      (fun A' : SchemeChartEtaleObjectData A => A'.object),
      letI : (Over.post (X := Q) j).IsDenseSubsite (L.over Q) (J.over (j.obj Q)) :=
        Stacks.Sites.overPost_isDenseSubsite (J := L) (K := J) j Q
      ((Over.post (X := Q) j).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (L.over Q) (J.over (j.obj Q))).IsEquivalence := fun Q => by
    letI : (Over.post (X := Q) j).IsDenseSubsite (L.over Q) (J.over (j.obj Q)) :=
      Stacks.Sites.overPost_isDenseSubsite (J := L) (K := J) j Q
    infer_instance
  have hN_qc : N.IsQuasicoherent :=
    isQuasicoherent_of_dense_pushforward L J j φL hEqL N hcomp_qc
  -- Step 2: reflect quasi-coherence from `J = etaleTopology A` to `K = (etaleTopology X).over V`.
  let φJ : ringCatSheaf (structureSheafCommRing A) ≅
      Stacks.DenseSubsiteModules.ringRestriction J K F
        ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over V) :=
    (sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).mapIso
      (normalChartSliceStructureIso hX V).symm
  have hEqJ : ∀ Q : AlgebraicSpaceEtaleObject A,
      letI : (Over.post (X := Q) F).IsDenseSubsite (J.over Q) (K.over (F.obj Q)) :=
        Stacks.Sites.overPost_isDenseSubsite (J := J) (K := K) F Q
      ((Over.post (X := Q) F).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (J.over Q) (K.over (F.obj Q))).IsEquivalence := fun Q => by
    letI : (Over.post (X := Q) F).IsDenseSubsite (J.over Q) (K.over (F.obj Q)) :=
      Stacks.Sites.overPost_isDenseSubsite (J := J) (K := K) F Q
    infer_instance
  exact isQuasicoherent_of_dense_pushforward J K F φJ hEqJ (M.over V) hN_qc

end HodgeAtoms
