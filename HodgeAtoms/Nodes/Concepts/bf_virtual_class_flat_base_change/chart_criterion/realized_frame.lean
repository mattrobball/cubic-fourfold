module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_cone_chart_picard_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.projected_frame

public noncomputable section

open HomologicalComplex
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local irreducible] Sheaf.moduleDirectImage DerivedCategory.Q instCategoryDerivedCategory

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A realized chart admits a representative of each conormal frame on a
projection of the flat arrow preserving the conormal source and the chart roof. -/
theorem RealizesConeChartPicardComparison.projectedFrame {Base : Scheme.{0}}
    {S : StackInGroupoids.{0}}
    (hS : IsAlgebraicStack S)
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk))))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (FlatRing(site))))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p)
    (chartModel : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
    (chart : RelativeConeEmbeddingChart p)
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf (FlatRing(site)))) ℤ)
    (representativeMap :
      let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
      let forgetAb := SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))
      let additiveK := (forgetAb.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
      picardStackOfComplex FlatTopology(F, site) additiveK ⟶
        dmStackDualPicard F hF hStk site hX v (A.cotangentObject hX hS))
    (normalComparison :
      let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
      chartModel.normal.toSchPseudofunctor.CoGrothendieck ⥤
        (dmStackDualPicard F hF hStk site hX v (A.cotangentObject hX hS)).CoGrothendieck)
    (h : RealizesConeChartPicardComparison hS F hF hStk site p hX a A chartModel chart Krep
      representativeMap normalComparison) :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let R := structureSheafCommRing X
    let O := FlatRing(site)
    let J := FlatTopology(F, site)
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let L := A.cotangentObject hX hS
    let forgetAb := SheafOfModules.toSheaf (ringCatSheaf O)
    let additiveK := (forgetAb.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let representativePic := picardStackOfComplex J additiveK
    let Z := normalSheafChartEtaleObject chart
    let q : AsSmall.{1} F.CoGrothendieck := ((schemeChartToBigFlat F) ⋙ AsSmall.up).obj Z
    let sameScheme : (AsSmall.down.obj q).base.left = chart.U :=
      (Z.toX.app ⟨op chart.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 chart.U))) |>.2
    let Oq := O.over q
    let Flq := SheafOfModules.{1} (ringCatSheaf Oq)
    let toFlat : QuasicoherentSheaf chart.U ⥤ Flq :=
      sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    let hChart := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let RP := ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)
    let locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) :=
      letI := derivedSheafLocallySmall RP
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RP)))
    let _presentation := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a
    let _chartPresentation :=
      RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toSource.vcomp p) hChart hS a
    let omegaModel := @smoothSchemeCotangentDegreeZero S hS chart.P chart.toTarget hP chart.smooth
      (hS.diagonal chart.P chart.toTarget) a locP
    let Ω := omegaModel.choose
    let conormal : QuasicoherentSheaf chart.U :=
      ⟨(@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj, chartModel.conormalQC chart⟩
    ∃ (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent)
      (dQC : conormal ⟶ (⟨(Scheme.Modules.pullback chart.i).obj Ω, hG⟩ :
        QuasicoherentSheaf chart.U)),
    HEq dQC (⟨chartModel.differential chart⟩ : conormal ⟶ chartModel.cotangent chart) ∧
    let dFlat := toFlat.map dQC
    let dualOn := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ Flq)).map dFlat.op)
    let ad := (SheafOfModules.toSheaf (ringCatSheaf Oq)).mapArrow.obj dualOn
    let Qchart := Stack.abelianQuotientStack (J.over q) ad.left ad.right ad.hom
    let Pchart := (Over.forget q).op.toPseudofunctor.comp representativePic
    let RU := ringCatSheaf (R.over Z.object)
    let EtU := SheafOfModules.{1} RU
    letI := derivedSheafLocallySmall RU
    letI locEtU : HasDerivedCategory.{1} EtU :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso EtU (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EtU))
    let restrictEt := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z.object
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z.object).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z.object).1.2
    letI : restrictEt.Additive := { map_add := by intros; rfl }
    let OU := ringCatSheaf (O.over q)
    let FlU := SheafOfModules.{1} OU
    letI := derivedSheafLocallySmall OU
    letI : HasDerivedCategory.{1} FlU :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso FlU (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard FlU))
    let res := SheafOfModules.overFunctor.{1} (ringCatSheaf O) q
    letI := (sliceModuleRestriction_exact (ringCatSheaf O) q).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf O) q).1.2
    letI : res.Additive := { map_add := by intros; rfl }
    let testChart : Over q ⥤ Over chart.U := normalSheafChartTests F q sameScheme
    let normalFst := TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection chart.toSource
    let intoNormal := (chartModel.equivariant chart).φ ≫ normalFst
    let forgetSlice := sliceTotalComparison representativePic q ⋙
      CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget representativePic) q
    let JEt := etaleTopology X
    ∃ (rEt : Sheaf.RingedToposMorphism R (R.over Z.object))
      (rFl : Sheaf.RingedToposMorphism O (O.over q))
      (eEt : rEt.geometric.L ≅ JEt.overPullback (Type 1) Z.object)
      (eFl : rFl.geometric.L ≅ J.overPullback (Type 1) q)
      (vU : Sheaf.RingedToposMorphism (R.over Z.object) (O.over q))
      (square : Sheaf.RingedToposMorphism.Iso
        (Sheaf.RingedToposMorphism.comp rEt vU) (Sheaf.RingedToposMorphism.comp v rFl))
      (restrictionEt : Sheaf.modulePullback R (R.over Z.object) rEt ≅
        SheafOfModules.overFunctor (ringCatSheaf R) Z.object)
      (restrictionFl : Sheaf.modulePullback O (O.over q) rFl ≅
        SheafOfModules.overFunctor (ringCatSheaf O) q),
      isNormalizedSliceRestriction R Z.object rEt eEt restrictionEt ∧
      isNormalizedSliceRestriction O q rFl eFl restrictionFl ∧
    ∃ (qEq : chartModel.quotient chart = conormalTranslationQuotient dQC)
      (restrictedLinear : StructureSheafLinearPicardStack (J.over q) Oq Pchart)
      (cmp : Qchart ⟶ Pchart)
      (geometricQuotient : (conormalTranslationQuotient dQC).X.toSchPseudofunctor.CoGrothendieck ≌
        Qchart.CoGrothendieck),
      isConormalQuotientAtlasAlong dQC (conormalTranslationQuotient dQC)
        (qEq ▸ chartModel.atlas chart)
        (𝟙 (StackOver.toOver (conormalTranslationQuotient dQC))) ∧
      (∃ pointModel : conormalQuotientPointModel dQC ad testChart geometricQuotient.functor,
        letI := conormalTranslationGrpObjAdapter
          (⟨(Scheme.Modules.pullback chart.i).obj Ω, hG⟩ : QuasicoherentSheaf chart.U)
        letI := conormalTranslationAction dQC
        isChartFlatDualPointIdentification F site q sameScheme
          ⟨(Scheme.Modules.pullback chart.i).obj Ω, hG⟩
          (fun V x => pointModel.groupPoints.hom.app (op V) (ULift.up x)) ∧
        isChartFlatDualPointIdentification F site q sameScheme conormal
          (fun V x => pointModel.conePoints.hom.app (op V) (ULift.up x))) ∧
      Nonempty (Pseudofunctor.CoGrothendieck.map intoNormal ⋙ normalComparison ≅
        (qEq ▸ geometricQuotient.functor :
            (chartModel.quotient chart).X.toSchPseudofunctor.CoGrothendieck ⥤
              Qchart.CoGrothendieck) ⋙
          Pseudofunctor.CoGrothendieck.map cmp ⋙ forgetSlice ⋙
          Pseudofunctor.CoGrothendieck.map representativeMap) ∧
    let dEt := (Sheaf.moduleDirectImage.{1} vU).map dFlat
    let mFlat := toFlat.obj conormal
    let direct := Sheaf.moduleDirectImage.{1} vU
    let fixesM := isChartFlatModuleModel F hF hStk site hX chart conormal v (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose rEt rFl vU square eEt eFl
      sameScheme mFlat rfl
    -- The library conormal sheaf is compared with the pullback of the ideal sheaf.
    let conormalIso : (Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf ≅ (@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj :=
      let := chart.isClosedImmersion
      chart.i.conormalObjIsoPullbackKer.symm
    let conormalLift : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ⟶
      uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj conormal.obj.val :=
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
    let res := restrictEt
    let model : EtU ⥤ EU := normalChartSliceModules hX Z.object
    let RU := structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor
    let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism chart.toSource hX hU
    let pull : SheafOfModules.{1} (ringCatSheaf R) ⥤ EU := Sheaf.modulePullback R RU η
    let D : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)) ⥤ DerivedCategory.{1} EU :=
      dmStackDerivedPullback chart.toSource hX hU
    letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
      ∀ (N : EU) (r : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
            schemeEtaleZariskiModulePresheaf chart.U N)
        (I : RelativeDmCotangentPresentation (schemeStackMap chart.i))
        (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
          ((DerivedCategory.singleFunctor EU 0).obj N)⟦(1 : ℤ)⟧),
        isChartConormalEnd chart.i I N r closed →
        ∀ (K : CochainComplex (SheafOfModules.{1} (ringCatSheaf R)) ℤ) (ψ : DerivedCategory.Q.obj K ⟶ L)
          (γ : pull.obj (K.X (-1)) ⟶ N)
          (δ : D.obj L ⟶ I.cotangentObject hU hP.isAlgebraicStack)
          (_ : δ = (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap chart.i)
            chart.toSource chart.toTarget chart.overTarget.symm A I).val),
          RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1) K (N)
              (D.map ψ ≫ δ ≫ conormalTruncationMap closed) γ →
          ∃ (tr : NormalChartTransitivityData dEt ((res.mapDerivedCategory (C₂ := EtU)).obj L))
            (G' : SheafOfModules.{1} (ringCatSheaf (O.over q))) (d₀ : mFlat ⟶ G')
            (proj : Arrow.mk dFlat ⟶ Arrow.mk d₀)
            (s : Arrow.mk dEt ⟶ Arrow.mk (direct.map d₀)),
            normalChartPicardRoof Z.object q R O v rEt rFl vU square restrictionEt restrictionFl L Krep dFlat dualOn restrictedLinear cmp tr ∧ proj.left = 𝟙 mFlat ∧ s.left = direct.map proj.left ∧ s.right = direct.map proj.right ∧
          let arrow : (res.mapDerivedCategory (C₂ := EtU)).obj L ⟶
              DerivedCategory.Q.obj ((cochainDoubleFunctor EtU (-1)).obj (Arrow.mk dEt)) :=
            tr.conormalMap
          ∃ (modelM : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
              ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
                schemeEtaleZariskiModulePresheaf chart.U (model.obj (direct.obj mFlat)))
            (ordinary : pull ≅ res ⋙ model) (b : N ≅ model.obj (direct.obj mFlat))
            (f : (res.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
              (cochainDoubleFunctor EtU (-1)).obj (Arrow.mk (direct.map d₀))),
            (∃ model, fixesM model ∧ HEq modelM.hom (conormalLift ≫ model.hom)) ∧ normalChartModulePullbackComparison hX Z.object ordinary ∧
            (∀ (W : chart.U.Opens) (s : ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val.obj (op W)),
              ((Sheaf.moduleDirectImage (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism chart.U)).map
                b.hom).val.app (op (AsSmall.equiv.functor.obj W))
                  (r.hom.app (op W) (ULift.up s)) = modelM.hom.app (op W) (ULift.up s)) ∧
            (res.mapDerivedCategoryFactors (C₂ := EtU)).hom.app K ≫ DerivedCategory.Q.map f =
              (res.mapDerivedCategory (C₂ := EtU)).map ψ ≫ arrow ≫
                DerivedCategory.Q.map ((cochainDoubleFunctor EtU (-1)).map s) ∧
            ordinary.hom.app (K.X (-1)) ≫ model.map (f.f (-1) ≫
              (doubleXIso₀ (direct.map d₀) (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom) = γ ≫ b.hom := by
  refine Exists.imp (fun hG => Exists.imp (fun dQC => And.imp_right ?_)) h.agrees
  refine Exists.imp fun rEt => Exists.imp fun rFl => ?_
  refine Exists.imp fun eEt => Exists.imp fun eFl => ?_
  refine Exists.imp fun vU => Exists.imp fun square => ?_
  refine Exists.imp fun restrictionEt => Exists.imp fun restrictionFl => ?_
  refine And.imp_right (And.imp_right ?_)
  refine Exists.imp fun qEq => Exists.imp fun lin => ?_
  refine Exists.imp fun cmp => Exists.imp fun geom => ?_
  refine And.imp_right (And.imp_right ?_)
  rintro ⟨hmatch, N⟩
  refine ⟨N, ?_⟩
  let RP := ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)
  let locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) :=
    letI := derivedSheafLocallySmall RP
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RP)))
  let R := EtaleRing(F, hF, hStk)
  let Z := normalSheafChartEtaleObject chart
  let RU := ringCatSheaf (R.over Z.object)
  let EtU := SheafOfModules.{1} RU
  let := derivedSheafLocallySmall RU
  let locEtU : HasDerivedCategory.{1} EtU :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso EtU (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EtU))
  have step := @normalChartFlatConormalComparison.exists_projected_frame Base F hF hStk site hX S p hS A chart
  exact @step _ _ inferInstance locP _ _ _ _ rEt rFl vU square eEt eFl _ (chartModel.conormalQC chart) hG dQC _ rfl locEtU _ hmatch

end HodgeAtoms.Stack
