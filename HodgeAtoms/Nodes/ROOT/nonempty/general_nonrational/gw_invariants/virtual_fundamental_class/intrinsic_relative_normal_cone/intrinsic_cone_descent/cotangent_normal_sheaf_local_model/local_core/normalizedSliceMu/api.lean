module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data_public.ChartSliceData

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.normalized_slice.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
/-- Fixed coefficients on both ends of the étale comparison give the normalized
flat comparison with those same coefficient identifications. -/
theorem normalChartFlatConormalComparison.ofEtale {Base : Scheme.{0}}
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
  let compare := @normalChartConormalComparison (StackOver.ofSlice F hF hStk).X S p
    hX hS A chart P U locX locP Ω omegaModel
    locU (direct.obj mFlat) (direct.obj gFlat) dEt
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
  -- The same presheaf isomorphisms enter both presentations of the coefficient
  -- modules. Their types are expressed through different site functors.
  let fixesG := isChartFlatModuleModel F hF hStk site hX chart G v d rEt rFl vU square eEt eFl
    sameScheme gFlat rfl
  (∃ μ : normalChartConormalHom Z.object R (A.cotangentObject hX hS) dEt, compare
    (fun e => ∃ model, fixesM model ∧ HEq e.hom (conormalLift ≫ model.hom))
    (fun e => ∃ model, fixesG model ∧ HEq e model) μ) → ∃ μ, normalized μ := by
  intro X J R O K Z qb q SChart REAL v d rEt rFl vU square eEt eFl sameScheme hM hG M G
    dQC toFlat dEt E locU normalized mFlat gFlat direct compare fixesM conormalIso conormalLift fixesG h
  unfold normalized
  delta normalChartFlatConormalComparison
  refine h.elim fun μ hμ => ?_
  with_reducible_and_instances refine ⟨μ, ?_⟩
  with_reducible_and_instances exact hμ

end HodgeAtoms.Stack

namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
/-- For a chart slice data package, the normalized conormal comparison map
exists: some conormal map from the restricted cotangent object to the two-term
conormal complex of the direct image differential satisfies the flat normalized
comparison. -/
theorem exists_normalizedConormalComparison_of_chartSliceData {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) (a : SmoothAtlas S.toSchPseudofunctor)
    (chart : RelativeConeEmbeddingChart p)
    [locX : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))] :
    letI := chart.isClosedImmersion
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let R := structureSheafCommRing X
    let O := site.structureSheafAsSmall.{0,1,1}
    let Z := normalSheafChartEtaleObject chart
    let qb := schemeChartToBigFlat F ⋙
      (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let q := qb.obj Z
    let j := inducedFunctor (fun t : SchemeChartEtaleObjectData X => t.object)
    let v : Sheaf.RingedToposMorphism R O :=
      bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let d : v.geometric.R ⋙ sheafToPresheaf (etaleTopology X) (Type 1) ⋙
        (Functor.whiskeringLeft _ _ _).obj j.op ≅
      sheafToPresheaf ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
        site.siteTopology) (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op :=
      (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
    ∀ (dat : ChartSliceData R O v Z.object q (geometricChartComparison j qb v.geometric d Z))
      (sameScheme : (AsSmall.down.obj q).base.left = chart.U),
    let E := SheafOfModules.{1} (ringCatSheaf (R.over Z.object))
    ∀ [loc : HasDerivedCategory.{1} E],
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    let hChart := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let RP := ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)
    let locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) :=
      letI := derivedSheafLocallySmall RP
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RP)))
    let presentation :=
      RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a
    let chartPresentation :=
      RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toSource.vcomp p) hChart hS a
    let omegaModel := @smoothSchemeCotangentDegreeZero S hS chart.P chart.toTarget hP
      chart.smooth (hS.diagonal chart.P chart.toTarget) a locP
    let Ω := omegaModel.choose
    ∀ (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent)
      (dQC : chart.i.conormal ⟶ (⟨_, hG⟩ : QuasicoherentSheaf chart.U)),
      IsChartCotangentDifferential hS a chart
        ((Scheme.Modules.pullback chart.i).obj Ω) dQC.hom →
      ∃ μ, @normalChartFlatConormalComparison Base F hF hStk site hX S p hS A chart
        presentation chartPresentation locX locP Ω omegaModel.choose_spec.2.some
        v d dat.rEt dat.rFl dat.vA dat.square dat.eEt dat.eFl sameScheme
        chart.i.conormal.property hG dQC loc μ := by
  intro X R O Z qb q j v d dat sameScheme E loc hP hChart RP locP presentation
    chartPresentation omegaModel Ω hG dQC hd
  let toFlat : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
    sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
  have step := (@normalChartFlatConormalComparison.ofEtale Base F hF hStk site hX S p hS A chart
    presentation chartPresentation locX locP Ω omegaModel.choose_spec.2.some v d dat.rEt dat.rFl
    dat.vA dat.square dat.eEt dat.eFl sameScheme
    (@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).property hG dQC loc)
  with_reducible_and_instances refine step ?_
  refine (chartFlat_models F hF hStk site hX chart dat sameScheme).elim fun ρ hρ => ?_
  have hs := (chartNormalized_slice hX hS A a chart (loc := loc) hG dQC hd toFlat
    (Sheaf.moduleDirectImage dat.vA)
    (fun N => isChartFlatModuleModel F hF hStk site hX chart N v d dat.rEt dat.rFl
      dat.vA dat.square dat.eEt dat.eFl sameScheme (toFlat.obj N) rfl)
    ρ hρ.1 hρ.2.1 hρ.2.2)
  with_reducible_and_instances exact hs



end HodgeAtoms.Stack.CotangentLocal
