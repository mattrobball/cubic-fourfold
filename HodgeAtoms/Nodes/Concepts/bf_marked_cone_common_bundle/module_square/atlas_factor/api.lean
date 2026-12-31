module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_image

public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_sections

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_value
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_membership
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_orbit
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.site_match
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_comparison
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_cell_reverse
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.pair_orbit
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.square_evaluation
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.signed_section_map
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.atlas_point
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.flat_projection.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.section_factor.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex.eq_comp.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_arrow
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_arrow
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.flat_factor.api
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

set_option backward.isDefEq.respectTransparency true in
/-- Extract a normalized intrinsic projection and the corresponding factorization
from an actual section of a marked chart. -/
theorem markedAtlasSectionFactor (A₀ : RelativeDmCotangentPresentation p.left) (Y : MarkedConeSlice X)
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
    ∀ z : M ⟶ res.obj L, 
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
    ∀ (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent)
      (dQC : conormal ⟶ (⟨(Scheme.Modules.pullback chart.i).obj Ω, hG⟩ :
        QuasicoherentSheaf chart.U)),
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
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
          AddCommGrpCat.uliftFunctor.{1, 0})
        (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
    let L' := (dmStackDerivedPullback Y.e.hom hX.1 hY).obj cot(A₀,hX,hB)
    let presentation := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a
    let chartPresentation := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toSource.vcomp f)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)) hS a
    let normalizedChartMap := @normalChartFlatConormalComparison _ F hF hStk site hY S f hS A
      chart presentation chartPresentation inferInstance locP Ω omegaModel.choose_spec.2.some
      v (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hY).choose rEt rFl vU square eEt eFl
      sameScheme (chartModel.conormalQC chart) hG dQC locEtU
    NormalChartTransitivityData.existsMatchingMap (E := EtU)
      (markedSignedSectionMap Z.object q R O v rEt rFl vU square restrictionEt restrictionFl
        (A.cotangentObject hY hS) (toFlat.map dQC) ((du(Y)).map d.op) z) normalizedChartMap →
    ∃ x, @MarkedEtaleProjection _ S f hY hS A chart _ locP locEtU (direct.obj mFlat)
      (fun modelM => ∃ model, fixesM model ∧ HEq modelM.hom (conormalLift ≫ model.hom)) x ∧
      MarkedSectionAfterDescent Z.object q R O v rEt rFl vU square restrictionEt restrictionFl
        L' d mFlat du(Y) hD z x := by
  intro inst E q₀ hq I O₀ H M L₀ res₀ z F hF hStk site hS S hY f a A
    d X₀ R O J v Z q sameScheme Oq Flq toFlat hP RP locP omegaModel Ω conormal hG dQC
    RU EtU restrictEt OU FlU res rEt rFl eEt eFl vU square restrictionEt restrictionFl
    hD mFlat direct fixesM conormalIso conormalLift L' presentation chartPresentation
    normalizedChartMap hm
  let smallEt := derivedSheafLocallySmall RU
  let locEtU : HasDerivedCategory.{1} EtU :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso EtU (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EtU))
  let restrictEt := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z.object
  let limEt := (sliceModuleRestriction_exact (ringCatSheaf R) Z.object).1.1
  let colEt := (sliceModuleRestriction_exact (ringCatSheaf R) Z.object).1.2
  let addEt : restrictEt.Additive := { map_add := by intros; rfl }
  let smallFl := derivedSheafLocallySmall OU
  let locFl : HasDerivedCategory.{1} FlU :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso FlU (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard FlU))
  let limFl := (sliceModuleRestriction_exact (ringCatSheaf O) q).1.1
  let colFl := (sliceModuleRestriction_exact (ringCatSheaf O) q).1.2
  let addFl : res.Additive := { map_add := by intros; rfl }
  let addVU : (Sheaf.modulePullback (R.over Z.object) (O.over q) vU).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ vU).choose
  let D := du(Y)
  let spec := (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hY).choose
  have applyChart := @markedFlatSectionFactor _ F hF hStk site hY S f hS A chart presentation
    chartPresentation _ locP Ω omegaModel.choose_spec.2.some v spec
  let globalLoc : HasDerivedCategory.{1} (mods(Y)) := inferInstance
  with_reducible_and_instances
    have step := @applyChart rEt rFl vU square eEt eFl sameScheme (chartModel.conormalQC chart)
      hG dQC locEtU globalLoc locFl restrictionEt restrictionFl limEt colEt addEt limFl colFl
      addFl addVU L' d D hD z
    exact step hm

end HodgeAtoms.Stack
