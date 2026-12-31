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

import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section_on_chart.api
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_arrow
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.over_modules
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ring_tests
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.scalar_pullback
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_base_comparison
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_normalized
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.class_reindex
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.normalized_pasting
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.mate_open
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.endpoint_square
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.normalized_projection
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.conormal_class
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_point_transport
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_ringed
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.open_test_pair
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_descent
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_immersion
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section_on_chart.api
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.flat_point_sections
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces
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

open MonoidalCategory
local notation "fl(" Z ")" => Sheaf.ringedToposTotalLeftPullback
  (structureSheafCommRing (sl(Z)).X.toSchPseudofunctor) ringF(Z) topos(Z)

set_option backward.isDefEq.respectTransparency false in
noncomputable def markedChartPointIso (Z W : MarkedConeSlice X)
      (U P : Scheme.{0}) (l : (schemeStack U).toSchPseudofunctor ⟶ (sl(Z)).X.toSchPseudofunctor)
      (l' : (schemeStack U).toSchPseudofunctor ⟶ (sl(W)).X.toSchPseudofunctor)
      (e : IsRepresentableWith (HoldsViaSome @Etale) l) (e' : IsRepresentableWith (HoldsViaSome @Etale) l')
      (g : (schemeStack P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      (s : IsRepresentableWith (HoldsViaSome @Smooth) g) (m : U ⟶ P) [o : AlgebraicGeometry.IsClosedImmersion m]
      (d : ofPresheafHom (yoneda.map m) ≫ g ≅ l ≫ Z.e.hom ≫ p.left)
      (d' : ofPresheafHom (yoneda.map m) ≫ g ≅ l' ≫ W.e.hom ≫ p.left)
      (α : l ≫ Z.e.hom ≅ l' ≫ W.e.hom) :
    let c : chartOf(Z,p) := ⟨U,l,e,P,g,s,m,o,d⟩
    let c' : chartOf(W,p) := ⟨U,l',e',P,g,s,m,o,d'⟩
    let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
    let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (W.F.obj ⟨op T⟩) := fun T => W.hF (op T)
    let E := normalSheafChartEtaleObject c
    let E' := normalSheafChartEtaleObject c'
    let q : C(Z) := ((schemeChartToBigFlat Z.F) ⋙ AsSmall.up).obj E
    let q' : C(W) := ((schemeChartToBigFlat W.F) ⋙ AsSmall.up).obj E'
    let hq : (AsSmall.down.obj q).base.left = U :=
      (E.toX.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))) |>.2
    let hq' : (AsSmall.down.obj q').base.left = U :=
      (E'.toX.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))) |>.2
    let y := etaleElemToCoGroth E'.object
      (Functor.elementsMk E'.object.V.obj (op E'.U)
        (E'.chart.inv.hom.app (op E'.U) (𝟙 E'.U)))
    let v := (Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv)).obj y
    { τ : (u(Z)).obj v ≅ q //
      (AsSmall.down.map τ.hom).base.left ≫ eqToHom hq = eqToHom v.fiber.2 } := by
  let α' : l' ≫ (W.e.hom ≫ Z.e.inv) ≅ l :=
    (α_ l' W.e.hom Z.e.inv).symm ≪≫ Bicategory.whiskerRightIso α.symm Z.e.inv ≪≫
      (α_ l Z.e.hom Z.e.inv) ≪≫ Bicategory.whiskerLeftIso l Z.e.unit.symm ≪≫ (ρ_ l)
  let Ez : SchemeChartEtaleObjectData (sl(Z)).X.toSchPseudofunctor :=
    normalSheafChartEtaleObject (⟨U, l, e, P, g, s, m, o, d⟩ : chartOf(Z,p))
  let Ew : SchemeChartEtaleObjectData (sl(W)).X.toSchPseudofunctor :=
    normalSheafChartEtaleObject (⟨U, l', e', P, g, s, m, o, d'⟩ : chartOf(W,p))
  let yZ := etaleElemToCoGroth Ez.object
    (Functor.elementsMk Ez.object.V.obj (op Ez.U)
      (Ez.chart.inv.hom.app (op Ez.U) (𝟙 Ez.U)))
  let yW := etaleElemToCoGroth Ew.object
    (Functor.elementsMk Ew.object.V.obj (op Ew.U)
      (Ew.chart.inv.hom.app (op Ew.U) (𝟙 Ew.U)))
  let v := (Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv)).obj yW
  have hv : v.fiber = ((l' ≫ (W.e.hom ≫ Z.e.inv)).app ⟨op U⟩).toFunctor.obj
      (ULift.up (Discrete.mk (Ew.chart.inv.hom.app (op Ew.U) (𝟙 Ew.U)))) := rfl
  have hyZ : yZ.fiber = (l.app ⟨op U⟩).toFunctor.obj
      (ULift.up (Discrete.mk (Ew.chart.inv.hom.app (op Ew.U) (𝟙 Ew.U)))) := rfl
  let αc : (((l' ≫ (W.e.hom ≫ Z.e.inv)).app ⟨op U⟩).toFunctor.obj
        (ULift.up (Discrete.mk (Ew.chart.inv.hom.app (op Ew.U) (𝟙 Ew.U))))) ≅
      ((l.app ⟨op U⟩).toFunctor.obj
        (ULift.up (Discrete.mk (Ew.chart.inv.hom.app (op Ew.U) (𝟙 Ew.U))))) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α' ⟨op U⟩)).app _
  let pullIso : ∀ a : ((sl(Z)).X.toSchPseudofunctor).obj ⟨op U⟩,
      (((sl(Z)).X.toSchPseudofunctor).map (𝟙 U).op.toLoc).toFunctor.obj a ≅ a :=
    fun a => (Cat.Hom.toNatIso (((sl(Z)).X.toSchPseudofunctor).mapId ⟨op U⟩)).app a
  let eF : v.fiber ≅
      (((sl(Z)).X.toSchPseudofunctor).map (𝟙 U).op.toLoc).toFunctor.obj yZ.fiber :=
    (eqToIso hv) ≪≫ αc ≪≫ (eqToIso hyZ).symm ≪≫ (pullIso yZ.fiber).symm
  let m : v ⟶ yZ := ⟨𝟙 U, eF.hom⟩
  have : IsIso m :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber
      m (inferInstanceAs (IsIso (𝟙 U))) inferInstance
  let τ₀ : v ≅ yZ := asIso m
  refine ⟨AsSmall.up.mapIso ((sliceExtensionTotalComparison Z.F).mapIso τ₀) ≪≫
    eqToIso (schemeChartToBigFlat_obj_point Z.F Z.hF Z.hStk Ez).symm, ?_⟩
  have hmap := HodgeAtoms.sliceExtensionTotalComparison_map_base_left Z.F τ₀.hom
  have hτ₀base : τ₀.hom.base = 𝟙 U := rfl
  rw [hτ₀base] at hmap
  have heq : eqToHom (v.fiber.2.trans v.fiber.2.symm) = 𝟙 _ := rfl
  have h2 : ((sliceExtensionTotalComparison Z.F).map τ₀.hom).base.left ≫
        eqToHom yZ.fiber.2 = eqToHom v.fiber.2 := by
    have h3 := congrArg (fun f => eqToHom v.fiber.2 ≫ f) hmap
    simp only [← Category.assoc, eqToHom_trans v.fiber.2 v.fiber.2.symm, heq,
      Category.id_comp] at h3
    exact h3
  have hmapEq : ∀ {a b : C(Z)} (h : a = b),
      AsSmall.down.map (eqToHom h) = eqToHom (congrArg AsSmall.down.obj h) := by
    intro a b h
    subst h
    rfl
  have hbaseEq : ∀ {a b : Z.F.CoGrothendieck} (h : a = b),
      (eqToHom h).base.left = eqToHom (congrArg (fun x => x.base.left) h) := by
    intro a b h
    subst h
    rfl
  have hdownup : AsSmall.down.map ((AsSmall.up : Z.F.CoGrothendieck ⥤ C(Z)).map
      ((sliceExtensionTotalComparison Z.F).map τ₀.hom)) =
      (sliceExtensionTotalComparison Z.F).map τ₀.hom := by
    simp
  have hEqIsoHom : ∀ {a b : C(Z)} (h : a = b), (eqToIso h).hom = eqToHom h := by
    intro a b h
    subst h
    rfl
  simp only [Iso.trans_hom, Functor.mapIso_hom, hEqIsoHom, Functor.map_comp, hdownup,
    hmapEq, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, Over.comp_left, hbaseEq]
  rw [Category.assoc, eqToHom_trans]
  exact h2

set_option backward.isDefEq.respectTransparency false in
theorem markedChartReindexIso (Z W : MarkedConeSlice X)
      (U P : Scheme.{0}) (l : (schemeStack U).toSchPseudofunctor ⟶ (sl(Z)).X.toSchPseudofunctor)
      (l' : (schemeStack U).toSchPseudofunctor ⟶ (sl(W)).X.toSchPseudofunctor)
      (e : IsRepresentableWith (HoldsViaSome @Etale) l) (e' : IsRepresentableWith (HoldsViaSome @Etale) l')
      (g : (schemeStack P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      (s : IsRepresentableWith (HoldsViaSome @Smooth) g) (m : U ⟶ P) [o : AlgebraicGeometry.IsClosedImmersion m]
      (d : ofPresheafHom (yoneda.map m) ≫ g ≅ l ≫ Z.e.hom ≫ p.left)
      (d' : ofPresheafHom (yoneda.map m) ≫ g ≅ l' ≫ W.e.hom ≫ p.left)
      (α : l ≫ Z.e.hom ≅ l' ≫ W.e.hom) :
    let c : chartOf(Z,p) := ⟨U,l,e,P,g,s,m,o,d⟩
    let c' : chartOf(W,p) := ⟨U,l',e',P,g,s,m,o,d'⟩
    let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
    let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (W.F.obj ⟨op T⟩) := fun T => W.hF (op T)
    let E := normalSheafChartEtaleObject c
    let E' := normalSheafChartEtaleObject c'
    let q : C(Z) := ((schemeChartToBigFlat Z.F) ⋙ AsSmall.up).obj E
    let q' : C(W) := ((schemeChartToBigFlat W.F) ⋙ AsSmall.up).obj E'
    let hq : (AsSmall.down.obj q).base.left = U :=
      (E.toX.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))) |>.2
    let hq' : (AsSmall.down.obj q').base.left = U :=
      (E'.toX.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))) |>.2
    let y := etaleElemToCoGroth E'.object
      (Functor.elementsMk E'.object.V.obj (op E'.U)
        (E'.chart.inv.hom.app (op E'.U) (𝟙 E'.U)))
    let v := (Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv)).obj y
    ∃ τ : (u(Z)).obj v ≅ q,
      (AsSmall.down.map τ.hom).base.left ≫ eqToHom hq = eqToHom v.fiber.2 := by
  let t := markedChartPointIso p Z W U P l l' e e' g s m d d' α
  exact ⟨t.val, t.property⟩

end HodgeAtoms.Stack
