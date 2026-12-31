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
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.signed_section_map
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.atlas_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex.eq_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.existsMatchingMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.slice_forget
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section.picard.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.atlas_point_exists
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_arrow
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section.match.api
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
local notation "C(" Z ")" => AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck
local notation "J(" Z ")" => ((AsSmall.down : C(Z) ⥤ _).inducedTopology
  (@StackBigFlatSite.siteTopology _ (MarkedConeSlice.F Z) (fun T => MarkedConeSlice.hF Z (op T))
    (MarkedConeSlice.site Z)))
local notation "u(" Z ")" => (sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ C(Z)))
open scoped MonObj CartesianMonoidalCategory
open MonoidalCategory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
set_option cleanup.letToHave false
set_option synthInstance.maxSize 512

set_option backward.isDefEq.respectTransparency true in
theorem markedChartFlatValue (A : RelativeDmCotangentPresentation p.left)
    (Z : MarkedConeSlice X) (M : chartsOf(Z,p)) (c : chartOf(Z,p)) :
    let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
    let J := (AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _).inducedTopology Z.site.siteTopology
    let U : mods(Z) ⥤ Sheaf J AddCommGrpCat.{1} := SheafOfModules.toSheaf (ringCatSheaf ringF(Z))
    let f : (sl(Z)).X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := Z.e.hom ≫ p.left
    ∀ (a : SmoothAtlas B.X.toSchPseudofunctor)
      (A' : RelativeDmCotangentPresentation (X := (sl(Z)).X) (S := B.X) f),
    let K := A'.cotangentObject Z.hM.1 hB.1
    let D := (du(Z)).obj (op K)
    let d := (RelativeDmCotangentDescent hX.1 Z.hM.1 hB.1 hB.1 p.left f Z.e.hom
      (𝟙 B.X.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := (sl(Z)).X.toSchPseudofunctor)
        (b := B.X.toSchPseudofunctor) f).symm A A').val
    ∀ (Krep : CochainComplex (mods(Z)) ℤ)
      (rep : picardStackOfComplex J ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep) ⟶ pic(Z,K))
      (normal : M.normal.toSchPseudofunctor.CoGrothendieck ≌ (pic(Z,K)).CoGrothendieck),
      IsChosenRepresentativeMap Z.F Z.hF Z.hStk Z.site Z.hM.1 K Krep rep →
      RealizesConeChartPicardComparison (S := B.X) hB.1 Z.F Z.hF Z.hStk Z.site f Z.hM.1 a A' M c Krep rep normal.functor →
      ∀ hN : IsPicardStackOf (U.mapDerivedCategory.obj D) (pic(Z,K)),
        ∀ T : Scheme.{0},
          letI := c.isClosedImmersion
          ∀ t : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op c.i.conormal)).X.left,
          let z := (Pseudofunctor.CoGrothendieck.map
            ((M.equivariant c).φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} M.projection c.toSource) ⋙
            normal.functor).obj ⟨T, ((M.atlas c).app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩⟩
          ∃ (W : C(Z)) (s : (out(Z,A,hX,hB)).obj (op W)) (i : z.base ≅ W),
            MarkedFlatChartSection hX hB p A Z M c T t ⟨W, s⟩ ∧
            markedRoofSectionEval Z.F Z.hF Z.hStk Z.site Z.hM.1 K
              ((dx(Z,hX)).obj (op cot(A,hX,hB))) ((du(Z)).map d.op) hN z = ((hOne(Z)).obj ((dx(Z,hX)).obj (op cot(A,hX,hB)))).val.map i.hom.op s := by
  refine @fun a A' Krep rep normal hchosen hrealizes hN T t => ?_
  refine hrealizes.agrees.elim fun hG hh =>
    hh.elim fun dQC hm => hm.elim fun hHEq hm =>
    hm.elim fun rEt hh => hh.elim fun rFl hh => hh.elim fun eEt hh => hh.elim fun eFl hh =>
    hh.elim fun vU hh => hh.elim fun square hh => hh.elim fun restrictionEt hh =>
    hh.elim fun restrictionFl hr => hr.elim fun hnormEt hr => hr.elim fun hnormFl hr =>
    hr.elim fun qEq hh => hh.elim fun linear hh => hh.elim fun cmp hh => hh.elim fun geom hg =>
    hg.elim fun hatlas hg => hg.elim fun hpoint hg => hg.elim fun hmatching hiso => ?_
  refine hpoint.elim fun model hm => hm.elim fun _ hcone => ?_
  letI : ∀ Test : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op Test⟩) :=
    fun Test => Z.hF (op Test)
  have atPoint := @markedAtlasPointExists.{2,1} _ c.U Z.F (fun T => Z.hF (op T)) Z.site
    (((schemeChartToBigFlat Z.F) ⋙ AsSmall.up).obj (normalSheafChartEtaleObject c))
    (((normalSheafChartEtaleObject c).toX.app ⟨op c.U⟩).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 c.U))) |>.2) _ _ dQC (M.quotient c)
    qEq (M.atlas c) hatlas _
  have h := (atPoint geom.functor model hcone
    (Pseudofunctor.CoGrothendieck.map
      ((M.equivariant c).φ ≫
        TauCeti.Stack.twoFiberProduct.fst.{1, 0} M.projection c.toSource) ⋙
      normal.functor)
    (Pseudofunctor.CoGrothendieck.map cmp ⋙
      (sliceTotalComparison (picardStackOfComplex     ((AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _).inducedTopology Z.site.siteTopology)     (((SheafOfModules.toSheaf (ringCatSheaf ringF(Z))).mapHomologicalComplex       (ComplexShape.up ℤ)).obj Krep)) (((schemeChartToBigFlat Z.F) ⋙ AsSmall.up).obj (normalSheafChartEtaleObject c)) ⋙
        CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget (picardStackOfComplex     ((AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _).inducedTopology Z.site.siteTopology)     (((SheafOfModules.toSheaf (ringCatSheaf ringF(Z))).mapHomologicalComplex       (ComplexShape.up ℤ)).obj Krep))) (((schemeChartToBigFlat Z.F) ⋙ AsSmall.up).obj (normalSheafChartEtaleObject c))) ⋙
      Pseudofunctor.CoGrothendieck.map rep) hiso)
  refine (h T t).elim fun w hw => hw.elim fun i hi => hi.elim fun m hp => ?_
  let Et := normalSheafChartEtaleObject c
  let q : C(Z) := ((schemeChartToBigFlat Z.F) ⋙ AsSmall.up).obj Et
  let R := structureSheafCommRing (sl(Z)).X.toSchPseudofunctor
  let S := ringF(Z)
  let RU := ringCatSheaf (R.over Et.object)
  let OU := ringCatSheaf (S.over q)
  let EtU := SheafOfModules.{1} RU
  let FlU := SheafOfModules.{1} OU
  letI := derivedSheafLocallySmall RU
  letI : HasDerivedCategory.{1} EtU :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso EtU (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EtU))
  letI := derivedSheafLocallySmall OU
  letI : HasDerivedCategory.{1} FlU :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso FlU (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard FlU))
  letI := (sliceModuleRestriction_exact (ringCatSheaf R) Et.object).1.1
  letI := (sliceModuleRestriction_exact (ringCatSheaf R) Et.object).1.2
  letI : (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Et.object).Additive :=
    {map_add := by intros; rfl}
  letI := (sliceModuleRestriction_exact (ringCatSheaf S) q).1.1
  letI := (sliceModuleRestriction_exact (ringCatSheaf S) q).1.2
  letI : (SheafOfModules.overFunctor.{1} (ringCatSheaf S) q).Additive :=
    {map_add := by intros; rfl}
  refine ((NormalChartTransitivityData.existsMatchingMap_iff _ _).mp hmatching).elim
    fun H hh => hh.elim fun cm hcm => ?_
  refine hp.2.2.elim fun iso => ?_
  have rv := markedPicardRoofValue Z.F Z.hF Z.hStk Z.site Z.hM.1
    (A'.cotangentObject Z.hM.1 hB.1) Krep rep hchosen (normalSheafChartEtaleObject c)
    (((schemeChartToBigFlat Z.F) ⋙ AsSmall.up).obj (normalSheafChartEtaleObject c))
    rEt rFl vU square restrictionEt restrictionFl
    ((@Eq.rec _ (AsSmall.down.{0,1,1}.obj (((schemeChartToBigFlat Z.F) ⋙ AsSmall.up).obj
        (normalSheafChartEtaleObject c))).base.left
      (fun V _ => QuasicoherentSheaf V ⥤ SheafOfModules.{1} (ringCatSheaf ((ringF(Z)).over
        (((schemeChartToBigFlat Z.F) ⋙ AsSmall.up).obj (normalSheafChartEtaleObject c)))))
      (flatSlice_vectorModuleRealization Z.F Z.site
        (((schemeChartToBigFlat Z.F) ⋙ AsSmall.up).obj (normalSheafChartEtaleObject c))).choose_spec.choose
      c.U (((normalSheafChartEtaleObject c).toX.app ⟨op c.U⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 c.U))) |>.2)).map dQC)
    ((dx(Z,hX)).obj (op cot(A,hX,hB))) ((du(Z)).map ((RelativeDmCotangentDescent hX.1 Z.hM.1 hB.1 hB.1 p.left (@CategoryTheory.CategoryStruct.comp _ _ (sl(Z)).X.toSchPseudofunctor X.X.toSchPseudofunctor B.X.toSchPseudofunctor Z.e.hom p.left) Z.e.hom
    (𝟙 B.X.toSchPseudofunctor)
    (Bicategory.rightUnitor (a := (sl(Z)).X.toSchPseudofunctor)
      (b := B.X.toSchPseudofunctor) (@CategoryTheory.CategoryStruct.comp _ _ (sl(Z)).X.toSchPseudofunctor X.X.toSchPseudofunctor B.X.toSchPseudofunctor Z.e.hom p.left)).symm A A').val).op) hN
  with_reducible_and_instances have r₀ := rv linear cmp H hcm.2.2
  have rr := r₀ w
    ((Pseudofunctor.CoGrothendieck.map
      ((M.equivariant c).φ ≫
        TauCeti.Stack.twoFiberProduct.fst.{1, 0} M.projection c.toSource) ⋙
      normal.functor).obj ⟨T, ((M.atlas c).app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩⟩)
    iso m hp.2.1
  refine rr.elim fun y hh => hh.elim fun j hj => ?_
  refine ⟨w.base.left, y.val.app (op w.base) m, j, ?_, ?_⟩
  · unfold MarkedFlatChartSection
    with_reducible_and_instances refine ⟨y, ?_, w.base, i, m, hp.1, rfl⟩
    unfold MarkedFlatChartArrow
    with_reducible_and_instances
      refine ⟨a, A', hG, dQC, hHEq, rEt, rFl, eEt, eFl, vU, square, restrictionEt, restrictionFl,
        hnormEt, hnormFl, ?_⟩
    with_reducible_and_instances
      refine markedMatchingMapIntro H cm hcm.1 hcm.2.1 ?_
      exact hj.1
  · with_reducible_and_instances exact hj.2
end HodgeAtoms.Stack
