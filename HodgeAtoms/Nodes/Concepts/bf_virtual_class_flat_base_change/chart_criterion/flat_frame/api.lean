module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.frame_representative
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.end_comparison
import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.slice_representative.chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

open HomologicalComplex

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
/-- The flat chart comparison gives a cochain representative compatible with
the prescribed conormal end and its marked coefficient sections. -/
theorem normalChartFlatConormalComparison.exists_frame_representative {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) (chart : RelativeConeEmbeddingChart p)
    (P : RelativeDmCotangentPresentation chart.toTarget)
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    [locX : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    (Ω : chart.P.Modules)
    (omegaModel : uliftModulePresheaf.{1} chart.P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf chart.P
        ((DerivedCategory.homologyFunctor
          (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing
            (schemeStack chart.P).toSchPseudofunctor))) 0).obj
          (@RelativeDmCotangentPresentation.cotangentObject _ _ _
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)) hS P locP))) :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let O := site.structureSheafAsSmall.{0,1,1}
    let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let Z := normalSheafChartEtaleObject chart
    let qb := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let q := qb.obj Z
    let SChart := inducedFunctor (fun b : SchemeChartEtaleObjectData X => b.object)
    let REAL := flatSlice_vectorModuleRealization F site q
    ∀ (v : Sheaf.RingedToposMorphism R O)
      (d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj SChart.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op)
      (rEt : Sheaf.RingedToposMorphism R (R.over Z.object))
      (rFl : Sheaf.RingedToposMorphism O (O.over q))
      (vU : Sheaf.RingedToposMorphism (R.over Z.object) (O.over q))
      (square : Sheaf.RingedToposMorphism.Iso
        (Sheaf.RingedToposMorphism.comp rEt vU) (Sheaf.RingedToposMorphism.comp v rFl))
      (eEt : rEt.geometric.L ≅ J.overPullback (Type 1) Z.object)
      (eFl : rFl.geometric.L ≅ K.overPullback (Type 1) q)
      (sameScheme : (AsSmall.down.obj q).base.left = chart.U)
      (hM : ((@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj).IsQuasicoherent)
      (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent),
    let M : QuasicoherentSheaf chart.U := ⟨_, hM⟩
    let G : QuasicoherentSheaf chart.U := ⟨_, hG⟩
    ∀ (dQC : M ⟶ G),
    let toFlat : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      sameScheme ▸ REAL.choose_spec.choose
    let dEt := (Sheaf.moduleDirectImage.{1} vU).map (toFlat.map dQC)
    let E := SheafOfModules.{1} (ringCatSheaf (R.over Z.object))
    ∀ [locU : HasDerivedCategory.{1} E],
    let normalized := @normalChartFlatConormalComparison Base F hF hStk site hX S p hS A chart P U locX locP Ω omegaModel
      v d rEt rFl vU square eEt eFl sameScheme hM hG dQC locU
  let mFlat := toFlat.obj M
  let gFlat := toFlat.obj G
  let direct := Sheaf.moduleDirectImage.{1} vU
  let fixesM := isChartFlatModuleModel F hF hStk site hX chart M v d rEt rFl vU square eEt eFl
    sameScheme mFlat rfl
  -- The library conormal sheaf is compared with the pullback of the ideal sheaf.
  let conormalIso : (Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf ≅ (@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj :=
    let := chart.isClosedImmersion
    chart.i.conormalObjIsoPullbackKer.symm
  let conormalLift : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ⟶
      uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj M.obj.val :=
    PresheafOfModules.homMk
      (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
        AddCommGrpCat.uliftFunctor.{1, 0})
      (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
    let OU := ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)
    let EU := SheafOfModules.{1} OU
    let hU : IsDeligneMumford (schemeStack chart.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let hP : IsDeligneMumford (schemeStack chart.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    letI := derivedSheafLocallySmall OU
    letI locScheme : HasDerivedCategory.{1} EU :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso EU (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EU))
    let res := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z.object
    letI : PreservesFiniteLimits res := (sliceModuleRestriction_exact (ringCatSheaf R) Z.object).1.1
    letI : PreservesFiniteColimits res := (sliceModuleRestriction_exact (ringCatSheaf R) Z.object).1.2
    letI : res.Additive := ⟨by intros; rfl⟩
    let L := A.cotangentObject hX hS
    let model : E ⥤ EU := normalChartSliceModules hX Z.object
    let RU := structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor
    let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism chart.toSource hX hU
    let pull : SheafOfModules.{1} (ringCatSheaf R) ⥤ EU := Sheaf.modulePullback R RU η
    let D : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)) ⥤ DerivedCategory.{1} EU :=
      dmStackDerivedPullback chart.toSource hX hU
    letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
    ∀ μ, normalized μ →
    ∃ μ' : (res.mapDerivedCategory (C₂ := E)).obj L ⟶
        DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk dEt)),
    HEq μ μ' ∧
      ∀ (N : EU) (r : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
            schemeEtaleZariskiModulePresheaf chart.U N)
        (I : RelativeDmCotangentPresentation (schemeStackMap chart.i))
        (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
          ((DerivedCategory.singleFunctor EU 0).obj N)⟦(1 : ℤ)⟧),
        isChartConormalEnd chart.i I N r closed →
        ∀ (K : CochainComplex (SheafOfModules.{1} (ringCatSheaf R)) ℤ) (ψ : DerivedCategory.Q.obj K ⟶ L)
          {G' : E} (_ : IsZero G') (d' : (direct.obj mFlat) ⟶ G') (s : Arrow.mk dEt ⟶ Arrow.mk d') (_ : s.left = 𝟙 (direct.obj mFlat))
          (γ : pull.obj (K.X (-1)) ⟶ N)
          (δ : D.obj L ⟶ I.cotangentObject hU hP.isAlgebraicStack)
          (_ : δ = (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap chart.i)
            chart.toSource chart.toTarget chart.overTarget.symm A I).val),
          RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1) K (N)
              (D.map ψ ≫ δ ≫ conormalTruncationMap closed) γ →
          ∃ (modelM : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
              ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
                schemeEtaleZariskiModulePresheaf chart.U (model.obj (direct.obj mFlat)))
            (ordinary : pull ≅ res ⋙ model) (b : N ≅ model.obj (direct.obj mFlat))
            (f : (res.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
              (cochainDoubleFunctor E (-1)).obj (Arrow.mk d')),
            (∃ model, fixesM model ∧ HEq modelM.hom (conormalLift ≫ model.hom)) ∧ normalChartModulePullbackComparison hX Z.object ordinary ∧
            (∀ (W : chart.U.Opens) (s : ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val.obj (op W)),
              ((Sheaf.moduleDirectImage (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism chart.U)).map
                b.hom).val.app (op (AsSmall.equiv.functor.obj W))
                  (r.hom.app (op W) (ULift.up s)) = modelM.hom.app (op W) (ULift.up s)) ∧
            (res.mapDerivedCategoryFactors (C₂ := E)).hom.app K ≫ DerivedCategory.Q.map f =
              (res.mapDerivedCategory (C₂ := E)).map ψ ≫ μ' ≫
                DerivedCategory.Q.map ((cochainDoubleFunctor E (-1)).map s) ∧
            ordinary.hom.app (K.X (-1)) ≫ model.map (f.f (-1) ≫
              (doubleXIso₀ d' (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom) = γ ≫ b.hom := by
  set_option backward.isDefEq.respectTransparency true in
  · intro X J R O K Z qb q SChart REAL v d rEt rFl vU square eEt eFl sameScheme hM hG M G
      dQC toFlat dEt E locU normalized mFlat gFlat direct fixesM conormalIso conormalLift
      OU EU hU hP res L model RU η pull D μ h
    let fixesG := isChartFlatModuleModel F hF hStk site hX chart G v d rEt rFl vU square eEt eFl
      sameScheme gFlat rfl
    let μ₀ : normalChartConormalHom Z.object R (A.cotangentObject hX hS) dEt := by
      with_reducible_and_instances exact μ
    have hμ : HEq μ μ₀ := by with_reducible_and_instances exact HEq.rfl
    refine ⟨μ₀, hμ, ?_⟩
    have hc : @normalChartConormalComparison (StackOver.ofSlice F hF hStk).X S p
        hX hS A chart P U locX locP Ω omegaModel
        locU (direct.obj mFlat) (direct.obj gFlat) dEt
          (fun e => ∃ model, fixesM model ∧ HEq e.hom (conormalLift ≫ model.hom))
          (fun e => ∃ model, fixesG model ∧ HEq e model) μ₀ := by
      unfold normalized at h
      delta normalChartFlatConormalComparison at h
      with_reducible_and_instances exact h
    have fr := @normalChartConormalComparison.exists_frame_representative (StackOver.ofSlice F hF hStk).X S p
      hX hS A chart P U locX locP Ω omegaModel locU (direct.obj mFlat) (direct.obj gFlat) dEt
    have hr₀ := @fr (fun e => ∃ model, fixesM model ∧ HEq e.hom (conormalLift ≫ model.hom))
      (fun e => ∃ model, fixesG model ∧ HEq e model)
    have hr₁ := hr₀ μ₀
    have hr := hr₁ hc
    with_reducible_and_instances exact hr

end HodgeAtoms.Stack
