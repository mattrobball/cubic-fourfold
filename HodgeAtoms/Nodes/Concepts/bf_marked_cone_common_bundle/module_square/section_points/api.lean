module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_factor.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.point_extraction.api
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.etale_projection.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb

set_option quotPrecheck false
local notation "sl(" Z ")" => StackOver.ofSlice (MarkedConeSlice.F Z) (MarkedConeSlice.hF Z)
  (MarkedConeSlice.hStk Z)
local notation "ringF(" Z ")" => @StackBigFlatSite.structureSheafAsSmall.{0,1,1} _ (MarkedConeSlice.F Z) (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z)
local notation "mods(" Z ")" => SheafOfModules.{1} (ringCatSheaf ringF(Z))
local notation "pt(" Z ")" => Pseudofunctor.CoGrothendieck.map (MarkedConeSlice.e Z).inv ⋙
  sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck)
local notation "topos(" Z ")" => bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
local notation "ob(" Z "," h "," E ")" => (dmStackDerivedPullback (MarkedConeSlice.e Z).hom
  (h).1 (MarkedConeSlice.hM Z).1).obj
  (DerivedCategory.Q.obj (RelativePerfectObstructionTheory.resolution E))
local notation "dualF(" Z "," h "," E ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z))).obj (op ob(Z,h,E))
local notation "hOne(" Z ")" => DerivedCategory.homologyFunctor (mods(Z)) 1

local notation "sec(" Z "," W "," L "," t "," Y "," i "," x "," m ")" =>
  (((CategoryTheory.Functor.mapDerivedCategoryCompHomologyFunctorIso L 1).inv.app Y ≫
    (hOne(W)).map (Iso.hom i)).val.app (op ((pt(W)).obj x))
    (((t) ((hOne(Z)).obj Y)).hom.app (op x) m))

local notation "du(" Z ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z)))
local notation "dx(" Z "," h ")" => ((dmStackDerivedPullback (MarkedConeSlice.e Z).hom
  (h).1 (MarkedConeSlice.hM Z).1).op ⋙ du(Z))
local notation "cot(" A "," h "," g ")" => (RelativeDmCotangentPresentation.cotangentObject (h).1 (g).1 A)
local notation "pic(" Z "," K ")" => (dmStackDualPicard (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) K)
variable {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
  (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)


attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

local notation "out(" Z "," A "," h "," g ")" =>
  ((hOne(Z)).obj ((dx(Z,h)).obj (op cot(A,h,g)))).val.presheaf
local notation "chartsOf(" Z "," p ")" =>
  CotangentNormalSheafCharts (X := (sl(Z)).X) (S := B.X) ((MarkedConeSlice.e Z).hom ≫ (p).left) (sl(Z)).toBase
local notation "chartOf(" Z "," p ")" =>
  RelativeConeEmbeddingChart (X := (sl(Z)).X) (S := B.X) ((MarkedConeSlice.e Z).hom ≫ (p).left)
local notation "values(" Z "," p "," A "," h "," g ")" =>
  ∀ c : chartOf(Z,p), ∀ T : Scheme.{0},
    letI := c.isClosedImmersion
    (T ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op c.i.conormal)).X.left) →
      Σ U : AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck, (out(Z,A,h,g)).obj (op U)

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

open MonoidalCategory TauCeti.AlgebraicGeometry.Spaces
set_option cleanup.letToHave false
set_option synthInstance.maxSize 512
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison

open CategoryTheory.Limits HodgeAtoms.SchemeEtaleZariski
attribute [local irreducible] Sheaf.modulePullback Sheaf.moduleDirectImage Sheaf.ringedToposTotalLeftPullback
theorem markedChartSectionWithPoints (A₀ : RelativeDmCotangentPresentation p.left) (Y : MarkedConeSlice X)
    (chartModel : chartsOf(Y,p)) (chart : chartOf(Y,p)) :
    let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Y.F.obj ⟨op T⟩) := fun T => Y.hF (op T)
    let E := normalSheafChartEtaleObject chart
    let q : AsSmall.{1} Y.F.CoGrothendieck := ((schemeChartToBigFlat Y.F) ⋙ AsSmall.up).obj E
    let hq : (AsSmall.down.obj q).base.left = chart.U :=
      (E.toX.app ⟨op chart.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 chart.U))) |>.2
    let I : QuasicoherentSheaf chart.U := ⟨(@Scheme.Hom.conormal _ _ chart.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj, chartModel.conormalQC chart⟩
    let O := ringF(Y)
    let H : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      hq ▸ (flatSlice_vectorModuleRealization Y.F Y.site q).choose_spec.choose
    let M := SheafOfModules.dual.{1} (R := O.over q) (H.obj I)
    let L := ((hOne(Y)).obj ((dx(Y,hX)).obj (op cot(A₀,hX,hB))))
    let res := SheafOfModules.overFunctor.{1} (ringCatSheaf O) q
    ∀ z : M ⟶ res.obj L, MarkedFlatChartArrow hX hB p A₀ Y chartModel chart z →
    ∀ Q : Prop, (
    let F := Y.F
    let hF := Y.hF
    let hStk := Y.hStk
    let site := Y.site
    let hS := hB.1
    let S := B.X
    let hY := Y.hM.1
    let f : (sl(Y)).X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := Y.e.hom ≫ p.left
    ∀ (a : SmoothAtlas S.toSchPseudofunctor)
      (A : RelativeDmCotangentPresentation (X := (sl(Y)).X) (S := B.X) f),
    let d := (RelativeDmCotangentDescent hX.1 Y.hM.1 hB.1 hB.1 p.left f Y.e.hom
      (𝟙 B.X.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := (sl(Y)).X.toSchPseudofunctor)
        (b := B.X.toSchPseudofunctor) f).symm A₀ A).val
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let R := structureSheafCommRing X
    let O := FlatRing(site)
    let J := FlatTopology(F, site)
    let v : Sheaf.RingedToposMorphism R O := bigFlatToSmallEtaleRingedTopos F hF hStk site hY
    let Z := normalSheafChartEtaleObject chart
    let q : AsSmall.{1} F.CoGrothendieck := ((schemeChartToBigFlat F) ⋙ AsSmall.up).obj Z
    let sameScheme : (AsSmall.down.obj q).base.left = chart.U :=
      (Z.toX.app ⟨op chart.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 chart.U))) |>.2
    let Oq := O.over q
    let Flq := SheafOfModules.{1} (ringCatSheaf Oq)
    let toFlat : QuasicoherentSheaf chart.U ⥤ Flq :=
      sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    let RP := ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)
    let locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) :=
      letI := derivedSheafLocallySmall RP
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RP)))
    let omegaModel := @smoothSchemeCotangentDegreeZero S hS chart.P chart.toTarget hP chart.smooth
      (hS.diagonal chart.P chart.toTarget) a locP
    let Ω := omegaModel.choose
    let conormal : QuasicoherentSheaf chart.U :=
      ⟨(@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj, chartModel.conormalQC chart⟩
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
    ∀ (rEt : Sheaf.RingedToposMorphism R (R.over Z.object))
      (rFl : Sheaf.RingedToposMorphism O (O.over q))
      (eEt : rEt.geometric.L ≅ (etaleTopology X).overPullback (Type 1) Z.object)
      (eFl : rFl.geometric.L ≅ J.overPullback (Type 1) q)
      (vU : Sheaf.RingedToposMorphism (R.over Z.object) (O.over q))
      (square : Sheaf.RingedToposMorphism.Iso
        (Sheaf.RingedToposMorphism.comp rEt vU) (Sheaf.RingedToposMorphism.comp v rFl))
      (restrictionEt : Sheaf.modulePullback R (R.over Z.object) rEt ≅
        SheafOfModules.overFunctor (ringCatSheaf R) Z.object)
      (restrictionFl : Sheaf.modulePullback O (O.over q) rFl ≅
        SheafOfModules.overFunctor (ringCatSheaf O) q),
      (isNormalizedSliceRestriction R Z.object rEt eEt restrictionEt ∧
      isNormalizedSliceRestriction O q rFl eFl restrictionFl) →
    letI : (Sheaf.modulePullback (R.over Z.object) (O.over q) vU).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ vU).choose
    let hD := DmStackDualComplex_eq_comp F hF hStk site hY v (derivedSheafMonoidalClosedData O)
    let mFlat := toFlat.obj conormal
    let direct := Sheaf.moduleDirectImage.{1} vU
    let fixesM := isChartFlatModuleModel F hF hStk site hY chart conormal v
      (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hY).choose rEt rFl vU square eEt eFl
      sameScheme mFlat rfl
    -- The library conormal sheaf is compared with the pullback of the ideal sheaf.
    let conormalIso : (Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf ≅ (@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj :=
      let := chart.isClosedImmersion
      chart.i.conormalObjIsoPullbackKer.symm
    let conormalLift : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ⟶
        uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj conormal.obj.val :=
      PresheafOfModules.homMk
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf chart.U.ringCatSheaf.obj).map conormalIso.hom.val)
          AddCommGrpCat.uliftFunctor.{1, 0})
        (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
    let L' := (dmStackDerivedPullback Y.e.hom hX.1 hY).obj cot(A₀,hX,hB)
    (∃ x, @MarkedEtaleProjection _ S f hY hS A chart _ locP locEtU (direct.obj mFlat)
      (fun modelM => ∃ model, fixesM model ∧ HEq modelM.hom (conormalLift ≫ model.hom)) x ∧
      MarkedSectionAfterDescent Z.object q R O v rEt rFl vU square restrictionEt restrictionFl
        L' d mFlat du(Y) hD z x) →
    let J₀ := etaleTopology X
    let qb := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let D₀ := inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object)
    let d₁ := (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hY).choose
    (∃ B₀ : Over Z.object,
    ∃ p₀ : (v.geometric.L.obj ((presheafToSheaf J₀ (Type 1)).obj (yoneda.obj Z.object))).obj.obj (op q),
      (geometricChartComparison D₀ qb v.geometric d₁ Z).hom.app (op q) p₀ =
        ((sheafificationAdjunction J (Type 1)).unit.app (yoneda.obj q)).app (op q) (𝟙 q) ∧
      ∀ V' : Over q, ∃
        (pt : (v.geometric.L.obj ((presheafToSheaf J₀ (Type 1)).obj (yoneda.obj B₀.left))).obj.obj (op V'.left))
        (y : (vU.geometric.L.obj ((presheafToSheaf (J₀.over Z.object) (Type 1)).obj (yoneda.obj B₀))).obj.obj (op V')),
        (v.geometric.L.map ((presheafToSheaf J₀ (Type 1)).map (yoneda.map B₀.hom))).hom.app (op V'.left) pt =
          (v.geometric.L.obj ((presheafToSheaf J₀ (Type 1)).obj (yoneda.obj Z.object))).obj.map V'.hom.op p₀ ∧
        ChartPointsMatch Z.object q R O v rEt rFl vU square eEt eFl (B := B₀) (W := V') pt y) → Q) → Q := by
  intro _ E q hq I O H M L res z hz Q k
  with_reducible_and_instances
    refine markedChartSectionFactor hX hB p A₀ Y chartModel chart z hz Q
      (fun a C rEt rFl eEt eFl vU square ρ σ hn hf => ?_)
  refine k a C rEt rFl eEt eFl vU square ρ σ hn hf ?_
  refine Exists.elim hf fun x hx => ?_
  have pr := hx.1
  unfold MarkedEtaleProjection at pr
  refine Exists.elim pr fun model hm => Exists.elim hm.1 fun u hu => ?_
  exact markedChartPointExtraction Y.F Y.hF Y.hStk Y.site Y.hM.1 chart I topos(Y)
    (bigFlatToSmallEtaleRingedTopos_spec Y.F Y.hF Y.hStk Y.site Y.hM.1).choose
    rEt rFl vU square eEt eFl hq _ rfl u hu.1

end HodgeAtoms.Stack
