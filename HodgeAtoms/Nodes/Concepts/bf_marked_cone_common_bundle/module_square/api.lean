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
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.reindex.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.tests.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.ring.api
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
theorem markedChartModuleSquareAuxTestRing (Z W : MarkedConeSlice X)
    (R : C(W) ⥤ C(Z))
    (b : u(W) ⋙ R ≅ Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z))
    (a : R.op ⋙ ringF(Z).obj ≅ ringF(W).obj)
    (hb : ∀ y, ∃ h : ringF(Z).obj.obj (op ((Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z)).obj y)) =
          ringF(W).obj.obj (op (u(W).obj y)),
        ringF(Z).obj.map (b.hom.app y).op ≫ a.hom.app (op (u(W).obj y)) = eqToHom h)
    (U P : Scheme.{0}) (l : (schemeStack U).toSchPseudofunctor ⟶ (sl(Z)).X.toSchPseudofunctor)
    (l' : (schemeStack U).toSchPseudofunctor ⟶ (sl(W)).X.toSchPseudofunctor)
    (e : IsRepresentableWith (HoldsViaSome @Etale) l) (e' : IsRepresentableWith (HoldsViaSome @Etale) l')
    (g : (schemeStack P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
    (s : IsRepresentableWith (HoldsViaSome @Smooth) g) (m : U ⟶ P) [o : AlgebraicGeometry.IsClosedImmersion m]
    (d : ofPresheafHom (yoneda.map m) ≫ g ≅ l ≫ Z.e.hom ≫ p.left)
    (d' : ofPresheafHom (yoneda.map m) ≫ g ≅ l' ≫ W.e.hom ≫ p.left)
    (α : l ≫ Z.e.hom ≅ l' ≫ W.e.hom) :
    let Ew : SchemeChartEtaleObjectData (sl(W)).X.toSchPseudofunctor :=
      normalSheafChartEtaleObject (⟨U, l', e', P, g, s, m, o, d'⟩ : chartOf(W,p))
    let Ez : SchemeChartEtaleObjectData (sl(Z)).X.toSchPseudofunctor :=
      normalSheafChartEtaleObject (⟨U, l, e, P, g, s, m, o, d⟩ : chartOf(Z,p))
    let qw : C(W) := (((schemeChartToBigFlat W.F) ⋙ AsSmall.up).obj Ew)
    let qz : C(Z) := (((schemeChartToBigFlat Z.F) ⋙ AsSmall.up).obj Ez)
    let hqw : (AsSmall.down.obj qw).base.left = U :=
      (Ew.toX.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))) |>.2
    let hqz : (AsSmall.down.obj qz).base.left = U :=
      (Ez.toX.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))) |>.2
    ∃ (j0 : R.obj qw ≅ qz)
      (i : normalSheafChartTests W.F qw hqw ≅
        (Over.post (X := qw) R ⋙ Over.map j0.hom) ⋙ normalSheafChartTests Z.F qz hqz),
      ∀ (V : Over qw) (s : ringF(W).obj.obj (op V.left)),
        (i.hom.app V).left.appTop.hom
          ((@flatSlice_vectorModuleRealization _ Z.F (fun T => Z.hF (op T)) Z.site qz).choose.hom.app
            (op ((Over.post (X := qw) R ⋙ Over.map j0.hom).obj V)) ((a.inv.app (op V.left)).hom s)).down =
          ((@flatSlice_vectorModuleRealization _ W.F (fun T => W.hF (op T)) W.site qw).choose.hom.app
            (op V) s).down := by
  intro Ew Ez qw qz hqw hqz
  let y' := etaleElemToCoGroth Ew.object
    (Functor.elementsMk Ew.object.V.obj (op Ew.U)
      (Ew.chart.inv.hom.app (op Ew.U) (𝟙 Ew.U)))
  obtain ⟨τ, hτ⟩ := markedChartReindexIso p Z W U P l l' e e' g s m d d' α
  let j0 : R.obj qw ≅ qz := (b.app y').trans τ
  obtain ⟨cT, hcT, iT, hiT⟩ :=
    markedChartTestIso Z W (W.e.hom ≫ Z.e.inv) R b a hb y' qz hqz τ hτ
  exact ⟨j0, iT, markedChartTestRing Z W R a cT hcT qw qz hqw hqz j0 iT hiT⟩

set_option backward.isDefEq.respectTransparency false in
theorem markedChartModuleSquareAuxSliceRinged (Z W : MarkedConeSlice X)
    (R : C(W) ⥤ C(Z)) [R.IsEquivalence] [R.IsContinuous J(W) J(Z)]
    [R.IsCocontinuous J(W) J(Z)]
    (post : ∀ x, (Over.post (X := x) R).IsEquivalence)
    (dense : ∀ x, (Over.post (X := x) R).IsDenseSubsite (J(W).over x) (J(Z).over (R.obj x)))
    (a : R.op ⋙ ringF(Z).obj ≅ ringF(W).obj) (qw : C(W)) (qz : C(Z)) (j0 : R.obj qw ≅ qz) :
    let aslice : (Over.post (X := qw) R ⋙ Over.map j0.hom).op ⋙ (ringF(Z).over qz).obj ≅
        (ringF(W).over qw).obj :=
      Functor.isoWhiskerLeft (Over.forget qw).op a
    let D := Over.post (X := qw) R ⋙ Over.map j0.hom
    let t : ringCatSheaf (ringF(W).over qw) ⟶
        (D.sheafPushforwardContinuous RingCat.{1} (J(W).over qw) (J(Z).over qz)).obj
          (ringCatSheaf (ringF(Z).over qz)) :=
      ⟨Functor.whiskerRight aslice.inv (forget₂ CommRingCat RingCat.{1})⟩
    let G₀ := SheafOfModules.pushforward.{1} t
    let U₀ := SheafOfModules.toSheaf (ringCatSheaf (ringF(Z).over qz)) ⋙
      sheafCompose (J(Z).over qz) (forget AddCommGrpCat.{1})
    D.IsEquivalence ∧ D.IsCocontinuous (J(W).over qw) (J(Z).over qz) ∧
    ∃ (φ : Sheaf.RingedToposMorphism (ringF(Z).over qz) (ringF(W).over qw))
      (ε : φ.geometric.L ≅ D.sheafPushforwardContinuous (Type 1) (J(W).over qw) (J(Z).over qz))
      (Φ : Sheaf.modulePullback (ringF(Z).over qz) (ringF(W).over qw) φ ≅ G₀),
      (∀ V z, φ.structureMap.hom.app V z =
        aslice.hom.app V ((ε.hom.app ((sheafCompose (J(Z).over qz) (forget CommRingCat.{1})).obj
          (ringF(Z).over qz))).hom.app V z)) ∧
      (∀ (adj : Sheaf.modulePullback (ringF(Z).over qz) (ringF(W).over qw) φ ⊣
          Sheaf.moduleDirectImage φ),
        adj = Sheaf.modulePullbackDirectImageAdjunction (ringF(Z).over qz) (ringF(W).over qw) φ →
        ∀ M, HEq (U₀.map (adj.homEquiv M (G₀.obj M) (Φ.hom.app M)) ≫
            (eqToIso (Sheaf.moduleDirectImage_comp_underlying φ)).hom.app (G₀.obj M))
          (φ.geometric.adj.homEquiv (U₀.obj M) _ (ε.hom.app (U₀.obj M)))) := by
  intro aslice D t G₀ U₀
  haveI := post qw
  haveI := dense qw
  obtain ⟨hTeq, -, hTcc, hGeq, -⟩ := markedOverModules R j0 (ringF(Z)) (ringF(W)) a
  haveI := hTeq
  obtain ⟨φs, εs, Φs, -, hes, hβs, -⟩ := markedRingedReindex
    (ringF(Z).over qz) (ringF(W).over qw) D aslice hGeq
  exact ⟨hTeq, hTcc, φs, εs, Φs, hes, hβs⟩

end HodgeAtoms.Stack
