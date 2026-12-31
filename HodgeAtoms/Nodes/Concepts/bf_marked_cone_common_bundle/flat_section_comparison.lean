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
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_immersion
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section_on_chart.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.signed.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.point.api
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

open MonoidalCategory
local notation "fl(" Z ")" => Sheaf.ringedToposTotalLeftPullback
  (structureSheafCommRing (sl(Z)).X.toSchPseudofunctor) ringF(Z) topos(Z)

set_option backward.isDefEq.respectTransparency false in
theorem markedChartModuleSquare (A : RelativeDmCotangentPresentation p.left)
    (Z W : MarkedConeSlice X) (M : chartsOf(Z,p)) (N : chartsOf(W,p))
    (R : C(W) ⥤ C(Z)) [R.IsEquivalence] [R.IsContinuous J(W) J(Z)]
    [R.IsCocontinuous J(W) J(Z)]
    (post : ∀ x, (Over.post (X := x) R).IsEquivalence)
    (dense : ∀ x, (Over.post (X := x) R).IsDenseSubsite (J(W).over x) (J(Z).over (R.obj x)))
    (b : u(W) ⋙ R ≅ Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z))
    (a : R.op ⋙ ringF(Z).obj ≅ ringF(W).obj)
    (hb : ∀ y, ∃ h : ringF(Z).obj.obj (op ((Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z)).obj y)) =
          ringF(W).obj.obj (op (u(W).obj y)),
        ringF(Z).obj.map (b.hom.app y).op ≫ a.hom.app (op (u(W).obj y)) = eqToHom h) :
  let u : ringCatSheaf ringF(W) ⟶ (R.sheafPushforwardContinuous RingCat.{1} J(W) J(Z)).obj
      (ringCatSheaf ringF(Z)) := ⟨CategoryTheory.Functor.whiskerRight a.inv
        (forget₂ CommRingCat RingCat.{1})⟩
  let L := SheafOfModules.pushforward.{1} u
  ∀ [hL : L.IsEquivalence] [(R.sheafPushforwardContinuous (Type 1) J(W) J(Z)).IsEquivalence],
  let U₀ := SheafOfModules.toSheaf (ringCatSheaf ringF(Z)) ⋙ sheafCompose J(Z) (forget AddCommGrpCat.{1})
  ∀ (φ : Sheaf.RingedToposMorphism ringF(Z) ringF(W))
    (e : φ.geometric.L ≅ R.sheafPushforwardContinuous (Type 1) J(W) J(Z))
    (β : Sheaf.modulePullback ringF(Z) ringF(W) φ ≅ L),
    IsIso φ.structureMap →
    ∀ he : (∀ V z, φ.structureMap.hom.app V z =
      a.hom.app V ((e.hom.app ((sheafCompose J(Z) (forget CommRingCat.{1})).obj ringF(Z))).hom.app V z)),
    (∀ (adj : Sheaf.modulePullback ringF(Z) ringF(W) φ ⊣ Sheaf.moduleDirectImage φ),
      adj = Sheaf.modulePullbackDirectImageAdjunction ringF(Z) ringF(W) φ → ∀ M,
      HEq (U₀.map (adj.homEquiv M (L.obj M)
        (β.hom.app M)) ≫ (eqToIso (Sheaf.moduleDirectImage_comp_underlying φ)).hom.app (L.obj M))
        (φ.geometric.adj.homEquiv (U₀.obj M) _ (e.hom.app (U₀.obj M)))) →
  let r := W.e.trans Z.e.symm
  let hg := markedEquivalenceEtale (A := (sl(W)).X) (B := (sl(Z)).X) r
  let l₀ : r.hom ≫ Z.e.hom ≅ W.e.hom :=
    (α_ W.e.hom Z.e.inv Z.e.hom) ≪≫ Bicategory.whiskerLeftIso W.e.hom Z.e.counit ≪≫
      (ρ_ W.e.hom)
  let sq := (markedChartSquareEvaluation Z W Z.hM.1 W.hM.1 r hg R b φ e a he hb).choose
  let P := dmStackDerivedPullback Z.e.hom hX.1 Z.hM.1
  let Q := dmStackDerivedPullback W.e.hom hX.1 W.hM.1
  let G := Sheaf.ringedToposTotalLeftPullback ringF(Z) ringF(W) φ
  let θ := ringedToposDerivedPullbackSquareIso
    (inducedEtaleRingedToposMorphism r.hom Z.hM.1 W.hM.1) φ topos(Z) topos(W) sq
  let τ := (dmDerivedPullbackCompIso (X := X.X) (Y := (sl(Z)).X) (Z := (sl(W)).X)
      Z.e.hom r.hom hX.1 Z.hM.1 W.hM.1).symm ≪≫
    dmEtaleDerivedTwoMorphism (X := X.X) (Y := (sl(W)).X) (f := r.hom ≫ Z.e.hom)
      (g := W.e.hom) hX.1 W.hM.1 l₀
  let K₀ := cot(A,hX,hB)
  let M₀ := P ⋙ fl(Z)
  let N₀ := Q ⋙ fl(W)
  ∀ c : M₀ ⋙ G ≅ N₀,
    c.hom.app K₀ = θ.hom.app (P.obj K₀) ≫
      (fl(W)).map ((eqToIso (dmStackDerivedPullback_eq (X := (sl(Z)).X) (X' := (sl(W)).X)
        r.hom Z.hM.1 W.hM.1)).inv.app (P.obj K₀) ≫ τ.hom.app K₀) →
  letI := derived_monoidal_structure ringF(Z)
  letI := derived_monoidal_structure ringF(W)
  letI := derived_symmetric_monoidal_tensor ringF(Z)
  letI := derived_symmetric_monoidal_tensor ringF(W)
  letI := derivedSheafMonoidalClosedData ringF(Z)
  letI := derivedSheafMonoidalClosedData ringF(W)
  letI : G.Braided := Sheaf.pullback_symmetric_monoidal _ _ φ
  let D₀ := dx(Z,hX)
  let E₀ := dx(W,hX)
  let U := MonoidalClosed.internalHom.flip.obj (𝟙_ (DerivedCategory (mods(Z))))
  let V := MonoidalClosed.internalHom.flip.obj (𝟙_ (DerivedCategory (mods(W))))
  letI : (Sheaf.modulePullback ringF(Z) ringF(W) φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso ringF(Z) ringF(W) φ).choose
  ∀ (δ : G ≅ L.mapDerivedCategory) (i : D₀ ⋙ L.mapDerivedCategory ≅ E₀)
      (hD : D₀ = M₀.op ⋙ U) (hE : E₀ = N₀.op ⋙ V),
    (∀ K : CochainComplex (mods(Z)) ℤ, δ.hom.app (DerivedCategory.Q.obj K) =
      (Sheaf.ringedToposPullbackCochainComparison ringF(Z) ringF(W) φ).app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex β.hom (ComplexShape.up ℤ)).app K) ≫
          L.mapDerivedCategoryFactors.inv.app K) →
    i.hom.app (op K₀) ≫ (eqToIso hE).hom.app (op K₀) =
      δ.inv.app (D₀.obj (op K₀)) ≫ G.map ((eqToIso hD).hom.app (op K₀)) ≫
        monoidalInternalDualComparison G (M₀.obj K₀) ≫ V.map (c.inv.app K₀).op →
    let Y := (dx(Z,hX)).obj (op cot(A,hX,hB))
    let T := (dx(W,hX)).obj (op cot(A,hX,hB))
    let j : L.obj ((hOne(Z)).obj Y) ≅ (hOne(W)).obj T :=
      (L.mapDerivedCategoryCompHomologyFunctorIso 1).symm.app Y ≪≫
        (hOne(W)).mapIso (i.app (op cot(A,hX,hB)))
    let η₀ : R.op ⋙ out(Z,A,hX,hB) ⟶ out(W,A,hX,hB) :=
      (PresheafOfModules.toPresheaf (ringCatSheaf ringF(W)).obj).map j.hom.val
    ∀ (U P : Scheme.{0}) (l : (schemeStack U).toSchPseudofunctor ⟶ (sl(Z)).X.toSchPseudofunctor)
      (l' : (schemeStack U).toSchPseudofunctor ⟶ (sl(W)).X.toSchPseudofunctor)
      (e : IsRepresentableWith (HoldsViaSome @Etale) l) (e' : IsRepresentableWith (HoldsViaSome @Etale) l')
      (g : (schemeStack P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      (s : IsRepresentableWith (HoldsViaSome @Smooth) g) (m : U ⟶ P) [o : AlgebraicGeometry.IsClosedImmersion m]
      (d : ofPresheafHom (yoneda.map m) ≫ g ≅ l ≫ Z.e.hom ≫ p.left)
      (d' : ofPresheafHom (yoneda.map m) ≫ g ≅ l' ≫ W.e.hom ≫ p.left)
      (α : l ≫ Z.e.hom ≅ l' ≫ W.e.hom),
      Bicategory.whiskerRightIso α p.left ≪≫ ((α_ l' W.e.hom p.left) ≪≫ d'.symm) =
        (α_ l Z.e.hom p.left) ≪≫ d.symm →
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
    MarkedFlatModuleSquare Z.F W.F Z.site W.site q q' hq hq' R m.conormal
      ((hOne(Z)).obj Y) ((hOne(W)).obj T) η₀
      (fun z => MarkedFlatChartArrow hX hB p A Z M c z)
      (fun w => MarkedFlatChartArrow hX hB p A W N c' w) := by
  refine @fun hL hs φ e β hφ he hβ c hc δ i hD hE hδ hi A₀ P₀ l l' el el' g sm m o d d' α hα => ?_
  have hdual := markedSignedChartEquality hX hB p A Z W M N R post dense b a hb φ e β hφ he hβ
    c hc δ i hD hE hδ hi A₀ P₀ l l' el el' g sm m d d' α hα
  let E := normalSheafChartEtaleObject (⟨A₀, l, el, P₀, g, sm, m, o, d⟩ : chartOf(Z,p))
  let E' := normalSheafChartEtaleObject (⟨A₀, l', el', P₀, g, sm, m, o, d'⟩ : chartOf(W,p))
  let y := etaleElemToCoGroth E'.object
    (Functor.elementsMk E'.object.V.obj (op E'.U)
      (E'.chart.inv.hom.app (op E'.U) (𝟙 E'.U)))
  let q : C(Z) := ((schemeChartToBigFlat Z.F) ⋙ AsSmall.up).obj E
  let hq : (AsSmall.down.obj q).base.left = A₀ :=
    (E.toX.app ⟨op A₀⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 A₀))) |>.2
  let τ := markedChartPointIso p Z W A₀ P₀ l l' el el' g sm m d d' α
  exact markedSquareAtPoint Z W R post dense b a hb y q hq τ.val τ.property m.conormal
    _ _ _ (MarkedFlatChartArrow hX hB p A Z M ⟨A₀, l, el, P₀, g, sm, m, o, d⟩)
    (MarkedFlatChartArrow hX hB p A W N ⟨A₀, l', el', P₀, g, sm, m, o, d'⟩) hdual

set_option backward.isDefEq.respectTransparency false in
theorem markedFlatArrowComparison (A : RelativeDmCotangentPresentation p.left)
    (Z W : MarkedConeSlice X) (M : chartsOf(Z,p)) (N : chartsOf(W,p))
    (R : C(W) ⥤ C(Z)) [R.IsEquivalence] [R.IsContinuous J(W) J(Z)]
    [R.IsCocontinuous J(W) J(Z)]
    (post : ∀ x, (Over.post (X := x) R).IsEquivalence)
    (dense : ∀ x, (Over.post (X := x) R).IsDenseSubsite (J(W).over x) (J(Z).over (R.obj x)))
    (b : u(W) ⋙ R ≅ Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z))
    (a : R.op ⋙ ringF(Z).obj ≅ ringF(W).obj)
    (hb : ∀ y, ∃ h : ringF(Z).obj.obj (op ((Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z)).obj y)) =
          ringF(W).obj.obj (op (u(W).obj y)),
        ringF(Z).obj.map (b.hom.app y).op ≫ a.hom.app (op (u(W).obj y)) = eqToHom h) :
  let u : ringCatSheaf ringF(W) ⟶ (R.sheafPushforwardContinuous RingCat.{1} J(W) J(Z)).obj
      (ringCatSheaf ringF(Z)) := ⟨CategoryTheory.Functor.whiskerRight a.inv
        (forget₂ CommRingCat RingCat.{1})⟩
  let L := SheafOfModules.pushforward.{1} u
  ∀ [hL : L.IsEquivalence] [(R.sheafPushforwardContinuous (Type 1) J(W) J(Z)).IsEquivalence],
  let U₀ := SheafOfModules.toSheaf (ringCatSheaf ringF(Z)) ⋙ sheafCompose J(Z) (forget AddCommGrpCat.{1})
  ∀ (φ : Sheaf.RingedToposMorphism ringF(Z) ringF(W))
    (e : φ.geometric.L ≅ R.sheafPushforwardContinuous (Type 1) J(W) J(Z))
    (β : Sheaf.modulePullback ringF(Z) ringF(W) φ ≅ L),
    IsIso φ.structureMap →
    ∀ he : (∀ V z, φ.structureMap.hom.app V z =
      a.hom.app V ((e.hom.app ((sheafCompose J(Z) (forget CommRingCat.{1})).obj ringF(Z))).hom.app V z)),
    (∀ (adj : Sheaf.modulePullback ringF(Z) ringF(W) φ ⊣ Sheaf.moduleDirectImage φ),
      adj = Sheaf.modulePullbackDirectImageAdjunction ringF(Z) ringF(W) φ → ∀ M,
      HEq (U₀.map (adj.homEquiv M (L.obj M)
        (β.hom.app M)) ≫ (eqToIso (Sheaf.moduleDirectImage_comp_underlying φ)).hom.app (L.obj M))
        (φ.geometric.adj.homEquiv (U₀.obj M) _ (e.hom.app (U₀.obj M)))) →
  let r := W.e.trans Z.e.symm
  let hg := markedEquivalenceEtale (A := (sl(W)).X) (B := (sl(Z)).X) r
  let l₀ : r.hom ≫ Z.e.hom ≅ W.e.hom :=
    (α_ W.e.hom Z.e.inv Z.e.hom) ≪≫ Bicategory.whiskerLeftIso W.e.hom Z.e.counit ≪≫
      (ρ_ W.e.hom)
  let sq := (markedChartSquareEvaluation Z W Z.hM.1 W.hM.1 r hg R b φ e a he hb).choose
  let P := dmStackDerivedPullback Z.e.hom hX.1 Z.hM.1
  let Q := dmStackDerivedPullback W.e.hom hX.1 W.hM.1
  let G := Sheaf.ringedToposTotalLeftPullback ringF(Z) ringF(W) φ
  let θ := ringedToposDerivedPullbackSquareIso
    (inducedEtaleRingedToposMorphism r.hom Z.hM.1 W.hM.1) φ topos(Z) topos(W) sq
  let τ := (dmDerivedPullbackCompIso (X := X.X) (Y := (sl(Z)).X) (Z := (sl(W)).X)
      Z.e.hom r.hom hX.1 Z.hM.1 W.hM.1).symm ≪≫
    dmEtaleDerivedTwoMorphism (X := X.X) (Y := (sl(W)).X) (f := r.hom ≫ Z.e.hom)
      (g := W.e.hom) hX.1 W.hM.1 l₀
  let K₀ := cot(A,hX,hB)
  let M₀ := P ⋙ fl(Z)
  let N₀ := Q ⋙ fl(W)
  ∀ c : M₀ ⋙ G ≅ N₀,
    c.hom.app K₀ = θ.hom.app (P.obj K₀) ≫
      (fl(W)).map ((eqToIso (dmStackDerivedPullback_eq (X := (sl(Z)).X) (X' := (sl(W)).X)
        r.hom Z.hM.1 W.hM.1)).inv.app (P.obj K₀) ≫ τ.hom.app K₀) →
  letI := derived_monoidal_structure ringF(Z)
  letI := derived_monoidal_structure ringF(W)
  letI := derived_symmetric_monoidal_tensor ringF(Z)
  letI := derived_symmetric_monoidal_tensor ringF(W)
  letI := derivedSheafMonoidalClosedData ringF(Z)
  letI := derivedSheafMonoidalClosedData ringF(W)
  letI : G.Braided := Sheaf.pullback_symmetric_monoidal _ _ φ
  let D₀ := dx(Z,hX)
  let E₀ := dx(W,hX)
  let U := MonoidalClosed.internalHom.flip.obj (𝟙_ (DerivedCategory (mods(Z))))
  let V := MonoidalClosed.internalHom.flip.obj (𝟙_ (DerivedCategory (mods(W))))
  letI : (Sheaf.modulePullback ringF(Z) ringF(W) φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso ringF(Z) ringF(W) φ).choose
  ∀ (δ : G ≅ L.mapDerivedCategory) (i : D₀ ⋙ L.mapDerivedCategory ≅ E₀)
      (hD : D₀ = M₀.op ⋙ U) (hE : E₀ = N₀.op ⋙ V),
    (∀ K : CochainComplex (mods(Z)) ℤ, δ.hom.app (DerivedCategory.Q.obj K) =
      (Sheaf.ringedToposPullbackCochainComparison ringF(Z) ringF(W) φ).app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex β.hom (ComplexShape.up ℤ)).app K) ≫
          L.mapDerivedCategoryFactors.inv.app K) →
    i.hom.app (op K₀) ≫ (eqToIso hE).hom.app (op K₀) =
      δ.inv.app (D₀.obj (op K₀)) ≫ G.map ((eqToIso hD).hom.app (op K₀)) ≫
        monoidalInternalDualComparison G (M₀.obj K₀) ≫ V.map (c.inv.app K₀).op →
    let Y := (dx(Z,hX)).obj (op cot(A,hX,hB))
    let T := (dx(W,hX)).obj (op cot(A,hX,hB))
    let j : L.obj ((hOne(Z)).obj Y) ≅ (hOne(W)).obj T :=
      (L.mapDerivedCategoryCompHomologyFunctorIso 1).symm.app Y ≪≫
        (hOne(W)).mapIso (i.app (op cot(A,hX,hB)))
    let η₀ : R.op ⋙ out(Z,A,hX,hB) ⟶ out(W,A,hX,hB) :=
      (PresheafOfModules.toPresheaf (ringCatSheaf ringF(W)).obj).map j.hom.val
    ∀ (U P : Scheme.{0}) (l : (schemeStack U).toSchPseudofunctor ⟶ (sl(Z)).X.toSchPseudofunctor)
      (l' : (schemeStack U).toSchPseudofunctor ⟶ (sl(W)).X.toSchPseudofunctor)
      (e : IsRepresentableWith (HoldsViaSome @Etale) l) (e' : IsRepresentableWith (HoldsViaSome @Etale) l')
      (g : (schemeStack P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      (s : IsRepresentableWith (HoldsViaSome @Smooth) g) (m : U ⟶ P) [o : AlgebraicGeometry.IsClosedImmersion m]
      (d : ofPresheafHom (yoneda.map m) ≫ g ≅ l ≫ Z.e.hom ≫ p.left)
      (d' : ofPresheafHom (yoneda.map m) ≫ g ≅ l' ≫ W.e.hom ≫ p.left)
      (α : l ≫ Z.e.hom ≅ l' ≫ W.e.hom),
      Bicategory.whiskerRightIso α p.left ≪≫ ((α_ l' W.e.hom p.left) ≪≫ d'.symm) =
        (α_ l Z.e.hom p.left) ≪≫ d.symm →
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
    MarkedFlatArrowsAgree Z.F W.F Z.site W.site q q' hq hq' R m.conormal
      ((hOne(Z)).obj Y) ((hOne(W)).obj T) η₀
      (fun z => MarkedFlatChartArrow hX hB p A Z M c z)
      (fun w => MarkedFlatChartArrow hX hB p A W N c' w) := by
  refine @fun hL hs φ e β hφ he hβ c hc δ i hD hE hδ hi A₀ P₀ l l' el el' g sm m o d d' α hα => ?_
  apply @markedFlatAgreementOfSquare _ _ Z.F W.F (fun T => Z.hF (op T)) (fun T => W.hF (op T))
  exact markedChartModuleSquare hX hB p A Z W M N R post dense b a hb φ e β hφ he hβ
    c hc δ i hD hE hδ hi A₀ P₀ l l' el el' g sm m d d' α hα

set_option backward.isDefEq.respectTransparency false in
theorem markedFlatSectionComparison (A : RelativeDmCotangentPresentation p.left)
    (Z W : MarkedConeSlice X) (M : chartsOf(Z,p)) (N : chartsOf(W,p))
    (R : C(W) ⥤ C(Z)) [R.IsEquivalence] [R.IsContinuous J(W) J(Z)]
    [R.IsCocontinuous J(W) J(Z)]
    (post : ∀ x, (Over.post (X := x) R).IsEquivalence)
    (dense : ∀ x, (Over.post (X := x) R).IsDenseSubsite (J(W).over x) (J(Z).over (R.obj x)))
    (b : u(W) ⋙ R ≅ Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z))
    (a : R.op ⋙ ringF(Z).obj ≅ ringF(W).obj)
    (hb : ∀ y, ∃ h : ringF(Z).obj.obj (op ((Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z)).obj y)) =
          ringF(W).obj.obj (op (u(W).obj y)),
        ringF(Z).obj.map (b.hom.app y).op ≫ a.hom.app (op (u(W).obj y)) = eqToHom h) :
  let u : ringCatSheaf ringF(W) ⟶ (R.sheafPushforwardContinuous RingCat.{1} J(W) J(Z)).obj
      (ringCatSheaf ringF(Z)) := ⟨CategoryTheory.Functor.whiskerRight a.inv
        (forget₂ CommRingCat RingCat.{1})⟩
  let L := SheafOfModules.pushforward.{1} u
  ∀ [hL : L.IsEquivalence] [(R.sheafPushforwardContinuous (Type 1) J(W) J(Z)).IsEquivalence],
  let U₀ := SheafOfModules.toSheaf (ringCatSheaf ringF(Z)) ⋙ sheafCompose J(Z) (forget AddCommGrpCat.{1})
  ∀ (φ : Sheaf.RingedToposMorphism ringF(Z) ringF(W))
    (e : φ.geometric.L ≅ R.sheafPushforwardContinuous (Type 1) J(W) J(Z))
    (β : Sheaf.modulePullback ringF(Z) ringF(W) φ ≅ L),
    IsIso φ.structureMap →
    ∀ he : (∀ V z, φ.structureMap.hom.app V z =
      a.hom.app V ((e.hom.app ((sheafCompose J(Z) (forget CommRingCat.{1})).obj ringF(Z))).hom.app V z)),
    (∀ (adj : Sheaf.modulePullback ringF(Z) ringF(W) φ ⊣ Sheaf.moduleDirectImage φ),
      adj = Sheaf.modulePullbackDirectImageAdjunction ringF(Z) ringF(W) φ → ∀ M,
      HEq (U₀.map (adj.homEquiv M (L.obj M)
        (β.hom.app M)) ≫ (eqToIso (Sheaf.moduleDirectImage_comp_underlying φ)).hom.app (L.obj M))
        (φ.geometric.adj.homEquiv (U₀.obj M) _ (e.hom.app (U₀.obj M)))) →
  let r := W.e.trans Z.e.symm
  let hg := markedEquivalenceEtale (A := (sl(W)).X) (B := (sl(Z)).X) r
  let l₀ : r.hom ≫ Z.e.hom ≅ W.e.hom :=
    (α_ W.e.hom Z.e.inv Z.e.hom) ≪≫ Bicategory.whiskerLeftIso W.e.hom Z.e.counit ≪≫
      (ρ_ W.e.hom)
  let sq := (markedChartSquareEvaluation Z W Z.hM.1 W.hM.1 r hg R b φ e a he hb).choose
  let P := dmStackDerivedPullback Z.e.hom hX.1 Z.hM.1
  let Q := dmStackDerivedPullback W.e.hom hX.1 W.hM.1
  let G := Sheaf.ringedToposTotalLeftPullback ringF(Z) ringF(W) φ
  let θ := ringedToposDerivedPullbackSquareIso
    (inducedEtaleRingedToposMorphism r.hom Z.hM.1 W.hM.1) φ topos(Z) topos(W) sq
  let τ := (dmDerivedPullbackCompIso (X := X.X) (Y := (sl(Z)).X) (Z := (sl(W)).X)
      Z.e.hom r.hom hX.1 Z.hM.1 W.hM.1).symm ≪≫
    dmEtaleDerivedTwoMorphism (X := X.X) (Y := (sl(W)).X) (f := r.hom ≫ Z.e.hom)
      (g := W.e.hom) hX.1 W.hM.1 l₀
  let K₀ := cot(A,hX,hB)
  let M₀ := P ⋙ fl(Z)
  let N₀ := Q ⋙ fl(W)
  ∀ c : M₀ ⋙ G ≅ N₀,
    c.hom.app K₀ = θ.hom.app (P.obj K₀) ≫
      (fl(W)).map ((eqToIso (dmStackDerivedPullback_eq (X := (sl(Z)).X) (X' := (sl(W)).X)
        r.hom Z.hM.1 W.hM.1)).inv.app (P.obj K₀) ≫ τ.hom.app K₀) →
  letI := derived_monoidal_structure ringF(Z)
  letI := derived_monoidal_structure ringF(W)
  letI := derived_symmetric_monoidal_tensor ringF(Z)
  letI := derived_symmetric_monoidal_tensor ringF(W)
  letI := derivedSheafMonoidalClosedData ringF(Z)
  letI := derivedSheafMonoidalClosedData ringF(W)
  letI : G.Braided := Sheaf.pullback_symmetric_monoidal _ _ φ
  let D₀ := dx(Z,hX)
  let E₀ := dx(W,hX)
  let U := MonoidalClosed.internalHom.flip.obj (𝟙_ (DerivedCategory (mods(Z))))
  let V := MonoidalClosed.internalHom.flip.obj (𝟙_ (DerivedCategory (mods(W))))
  letI : (Sheaf.modulePullback ringF(Z) ringF(W) φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso ringF(Z) ringF(W) φ).choose
  ∀ (δ : G ≅ L.mapDerivedCategory) (i : D₀ ⋙ L.mapDerivedCategory ≅ E₀)
      (hD : D₀ = M₀.op ⋙ U) (hE : E₀ = N₀.op ⋙ V),
    (∀ K : CochainComplex (mods(Z)) ℤ, δ.hom.app (DerivedCategory.Q.obj K) =
      (Sheaf.ringedToposPullbackCochainComparison ringF(Z) ringF(W) φ).app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex β.hom (ComplexShape.up ℤ)).app K) ≫
          L.mapDerivedCategoryFactors.inv.app K) →
    i.hom.app (op K₀) ≫ (eqToIso hE).hom.app (op K₀) =
      δ.inv.app (D₀.obj (op K₀)) ≫ G.map ((eqToIso hD).hom.app (op K₀)) ≫
        monoidalInternalDualComparison G (M₀.obj K₀) ≫ V.map (c.inv.app K₀).op →
    let Y := (dx(Z,hX)).obj (op cot(A,hX,hB))
    let T := (dx(W,hX)).obj (op cot(A,hX,hB))
    let j : L.obj ((hOne(Z)).obj Y) ≅ (hOne(W)).obj T :=
      (L.mapDerivedCategoryCompHomologyFunctorIso 1).symm.app Y ≪≫
        (hOne(W)).mapIso (i.app (op cot(A,hX,hB)))
    ∀ (U P : Scheme.{0}) (l : (schemeStack U).toSchPseudofunctor ⟶ (sl(Z)).X.toSchPseudofunctor)
      (l' : (schemeStack U).toSchPseudofunctor ⟶ (sl(W)).X.toSchPseudofunctor)
      (e : IsRepresentableWith (HoldsViaSome @Etale) l) (e' : IsRepresentableWith (HoldsViaSome @Etale) l')
      (g : (schemeStack P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      (s : IsRepresentableWith (HoldsViaSome @Smooth) g) (m : U ⟶ P) [o : AlgebraicGeometry.IsClosedImmersion m]
      (d : ofPresheafHom (yoneda.map m) ≫ g ≅ l ≫ Z.e.hom ≫ p.left)
      (d' : ofPresheafHom (yoneda.map m) ≫ g ≅ l' ≫ W.e.hom ≫ p.left)
      (α : l ≫ Z.e.hom ≅ l' ≫ W.e.hom),
      Bicategory.whiskerRightIso α p.left ≪≫ ((α_ l' W.e.hom p.left) ≪≫ d'.symm) =
        (α_ l Z.e.hom p.left) ≪≫ d.symm →
    ∀ (D : Scheme.{0}) (t : D ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op m.conormal)).X.left),
      let c : chartOf(Z,p) := ⟨U,l,e,P,g,s,m,o,d⟩
      let c' : chartOf(W,p) := ⟨U,l',e',P,g,s,m,o,d'⟩
      ∀ (x : Σ T : C(Z), (out(Z,A,hX,hB)).obj (op T))
        (y : Σ T : C(W), (out(W,A,hX,hB)).obj (op T)),
      MarkedFlatChartSection hX hB p A Z M c D t x →
      MarkedFlatChartSection hX hB p A W N c' D t y →
      ∃ k : R.obj y.1 ≅ x.1,
        j.hom.val.app (op y.1) ((out(Z,A,hX,hB)).map k.hom.op x.2) = y.2 := by
  intro u L hL hs U₀ φ e β hφ he hβ r hg l₀ sq P Q G θ τ K₀ M₀ N₀ c hc
  intro D₀ E₀ U V δ i hD hE hδ hi Y T j
  intro A₀ P₀ l l' el el' g sm m o d d' α hα D t C₁ C₂ x y hx hy
  let η : R.op ⋙ out(Z,A,hX,hB) ⟶ out(W,A,hX,hB) :=
    (PresheafOfModules.toPresheaf (ringCatSheaf ringF(W)).obj).map j.hom.val
  refine markedFlatSectionAtImmersion hX hB p A Z W M N R η A₀ P₀ l l' el el' g sm m d d' ?_ D t x y hx hy
  exact markedFlatArrowComparison hX hB p A Z W M N R post dense b a hb φ e β hφ he hβ
    c hc δ i hD hE hδ hi A₀ P₀ l l' el el' g sm m d d'
    α hα

end HodgeAtoms.Stack
