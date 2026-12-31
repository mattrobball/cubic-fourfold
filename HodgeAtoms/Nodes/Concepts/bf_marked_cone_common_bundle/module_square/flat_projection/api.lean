module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.etale_projection.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.to_etale.api
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u


attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- Intrinsic normalization for each transitivity diagram inducing a given arrow. -/
def MarkedProjectionMatch {X S : StackInGroupoids.{u}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) (chart : RelativeConeEmbeddingChart p)
    [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))] :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject chart).object
    let E := SheafOfModules.{u + 1} (ringCatSheaf (R.over Z))
    ∀ [loc : HasDerivedCategory.{u + 1} E] {M G : E} (_d : M ⟶ G),
      let model := normalChartSliceModules hX Z
      let ConormalModel := uliftModulePresheaf.{u+1} chart.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
        schemeEtaleZariskiModulePresheaf chart.U (model.obj M)
      (ConormalModel → Prop) → {T : Type (u+1)} → T → Prop := by
  intro R Z E loc M G d model ConormalModel fixesConormal T μ
  let res := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) Z
  let L := A.cotangentObject hX hS
  letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.1
  letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.2
  letI : res.Additive := ⟨by intros; rfl⟩
  let resDerived := res.mapDerivedCategory (C₂ := E)
  exact ∀ data : NormalChartTransitivityData d (resDerived.obj L),
    HEq μ data.conormalMap →
    MarkedEtaleProjection hX hS A chart M fixesConormal
      (data.etaleIso.hom ≫ data.immersionMap ≫ conormalTruncationMap data.conormalTruncIso)

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- Transfer projection normalization along a heterogeneous comparison of chart arrows. -/
theorem markedProjectionMatchOfComparison {X S : StackInGroupoids.{u}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) (chart : RelativeConeEmbeddingChart p)
    (P : RelativeDmCotangentPresentation chart.toTarget)
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    (Ω : chart.P.Modules)
    (omegaModel : uliftModulePresheaf.{u+1} chart.P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf chart.P
        ((DerivedCategory.homologyFunctor
          (SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing
            (schemeStack chart.P).toSchPseudofunctor))) 0).obj
          (@RelativeDmCotangentPresentation.cotangentObject _ _ _
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)) hS P locP))) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject chart).object
    let E := SheafOfModules.{u + 1} (ringCatSheaf (R.over Z))
    ∀ [loc : HasDerivedCategory.{u + 1} E] {M G : E} (d : M ⟶ G),
      let compare := @normalChartConormalComparison X S p hX hS A chart P U locX locP Ω omegaModel
        loc M G d
      ∀ fixesConormal {T : Type (u+1)} (μ : T),
      (∃ ν fixesG, compare fixesConormal fixesG ν ∧ HEq μ ν) →
      MarkedProjectionMatch hX hS A chart d fixesConormal μ := by
  intro R Z E loc M G d compare fixesConormal T μ h
  obtain ⟨ν, fixesG, hν, he⟩ := h
  unfold MarkedProjectionMatch
  refine fun data hdata => ?_
  exact markedEtaleProjectionOfMatch hX hS A chart P U Ω omegaModel d fixesConormal fixesG
    data ν hν (he.symm.trans hdata)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true in
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
/-- A matching flat chart yields a conormal endpoint on the common
scheme with its prescribed comparison on open sections. -/
theorem markedFlatProjection {Base : Scheme.{0}}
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
    ∀ [loc : HasDerivedCategory.{1} E],
    let normalized := @normalChartFlatConormalComparison Base F hF hStk site hX S p hS A chart P U locX locP Ω omegaModel
      v d rEt rFl vU square eEt eFl sameScheme hM hG dQC loc
  let mFlat := toFlat.obj M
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
  ∀ μ, normalized μ →
    @MarkedProjectionMatch _ S p hX hS A chart locX locP loc _ _ dEt
      (fun modelM => ∃ model, fixesM model ∧ HEq modelM.hom (conormalLift ≫ model.hom)) _ μ := by
  intro X J R O K Z qb q SChart REAL v d rEt rFl vU square eEt eFl sameScheme hM hG M G
    dQC toFlat dEt E loc normalized mFlat direct fixesM conormalIso conormalLift
    μ hμ
  have heq := normalChartFlatConormalComparison.toEtale F hF hStk site hX hS A chart
    P U Ω omegaModel v d rEt rFl vU square eEt eFl sameScheme hM hG dQC μ hμ
  with_reducible_and_instances
    exact @markedProjectionMatchOfComparison _ S p hX hS A chart P U locX locP Ω omegaModel
      loc _ _ dEt (fun modelM => ∃ model, fixesM model ∧ HEq modelM.hom (conormalLift ≫ model.hom))
      _ μ heq

end HodgeAtoms.Stack
