module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex.eq_comp.api

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_image

public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_sections

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_value
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_membership
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_orbit
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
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
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_immersion
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section_on_chart.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.reindex.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.dual.compatibility
open CategoryTheory.Limits
attribute [local irreducible] CategoryTheory.Sheaf.modulePullback CategoryTheory.Sheaf.ringedToposTotalLeftPullback
attribute [local instance] _root_.Child1
attribute [local irreducible] CategoryTheory.Sheaf.moduleDirectImage CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction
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
variable {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))} {dim : ℤ}
  (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B dim)
  (p : StackOver.Hom X B)


attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

local notation "out(" Z "," A "," h "," g ")" =>
  ((hOne(Z)).obj ((dx(Z,h)).obj (op cot(A,h,g)))).val.presheaf
local notation "chartsOf(" Z "," p ")" =>
  CotangentNormalSheafCharts (X := (sl(Z)).X) (S := B.X) ((MarkedConeSlice.e Z).hom ≫ (p).left) (sl(Z)).toBase
local notation "chartOf(" Z "," p ")" =>
  RelativeConeEmbeddingChart (X := (sl(Z)).X) (S := B.X) ((MarkedConeSlice.e Z).hom ≫ (p).left)
local notation "values(" Z "," p "," A "," h "," g ")" =>
  ∀ c : RelativeConeEmbeddingChart (X := (sl(Z)).X) (S := B.X) (Z.e.hom ≫ p.left), ∀ T : Scheme.{0},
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


set_option cleanup.letToHave false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
local notation "reindex(" R "," Z "," W "," a ")" => SheafOfModules.pushforward.{1} (F := R) (R := ringCatSheaf ringF(Z)) (S := ringCatSheaf ringF(W))
  ⟨Functor.whiskerRight (a).inv (forget₂ CommRingCat RingCat.{1})⟩

/-- The comparison of the two flat ringed topoi, with normalized module and derived
pullbacks and their specified action on the dual of the cotangent complex. -/
inductive MarkedSignedReindexData (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B dim)
    (p : StackOver.Hom X B)
    (A : RelativeDmCotangentPresentation p.left)
    (Z W : MarkedConeSlice X)
    (R : C(W) ⥤ C(Z)) [R.IsEquivalence] [R.IsContinuous J(W) J(Z)]
    [R.IsCocontinuous J(W) J(Z)]
    (post : ∀ x, (Over.post (X := x) R).IsEquivalence)
    (dense : ∀ x, (Over.post (X := x) R).IsDenseSubsite (J(W).over x) (J(Z).over (R.obj x)))
    (b : u(W) ⋙ R ≅ Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z))
    (a : R.op ⋙ ringF(Z).obj ≅ ringF(W).obj)
    (hb : ∀ y, ∃ h : ringF(Z).obj.obj (op ((Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z)).obj y)) =
          ringF(W).obj.obj (op (u(W).obj y)),
        ringF(Z).obj.map (b.hom.app y).op ≫ a.hom.app (op (u(W).obj y)) = eqToHom h)
    [hL : (reindex(R,Z,W,a)).IsEquivalence] [hR : (R.sheafPushforwardContinuous (Type 1) J(W) J(Z)).IsEquivalence]
    (ι : (reindex(R,Z,W,a)).mapDerivedCategory.obj ((dx(Z,hX)).obj (op cot(A,hX,hB))) ⟶
      (dx(W,hX)).obj (op cot(A,hX,hB))) : Prop where
  | intro
    (φ : Sheaf.RingedToposMorphism ringF(Z) ringF(W))
    (e : φ.geometric.L ≅ R.sheafPushforwardContinuous (Type 1) J(W) J(Z))
    (β : Sheaf.modulePullback ringF(Z) ringF(W) φ ≅ reindex(R,Z,W,a))
    (hφ : IsIso φ.structureMap)
    (he : (∀ V z, φ.structureMap.hom.app V z =
          a.hom.app V ((e.hom.app ((sheafCompose J(Z) (forget CommRingCat.{1})).obj ringF(Z))).hom.app V z)))
    (hβ :
      let U₀ := SheafOfModules.toSheaf (ringCatSheaf ringF(Z)) ⋙ sheafCompose J(Z) (forget AddCommGrpCat.{1})
      (∀ (adj : Sheaf.modulePullback ringF(Z) ringF(W) φ ⊣ Sheaf.moduleDirectImage φ),
          adj = Sheaf.modulePullbackDirectImageAdjunction ringF(Z) ringF(W) φ → ∀ M,
          HEq (U₀.map (adj.homEquiv M ((reindex(R,Z,W,a)).obj M)
            (β.hom.app M)) ≫ (eqToIso (Sheaf.moduleDirectImage_comp_underlying φ)).hom.app ((reindex(R,Z,W,a)).obj M))
            (φ.geometric.adj.homEquiv (U₀.obj M) _ (e.hom.app (U₀.obj M)))))
    (δ : Sheaf.ringedToposTotalLeftPullback ringF(Z) ringF(W) φ ≅ (reindex(R,Z,W,a)).mapDerivedCategory)
    (hδ :
      letI : (Sheaf.modulePullback ringF(Z) ringF(W) φ).Additive :=
        (Sheaf.modulePullback_preserves_kflat_and_quasi_iso ringF(Z) ringF(W) φ).choose
      (∀ K : CochainComplex (mods(Z)) ℤ, δ.hom.app (DerivedCategory.Q.obj K) =
          (Sheaf.ringedToposPullbackCochainComparison ringF(Z) ringF(W) φ).app K ≫
            DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex β.hom (ComplexShape.up ℤ)).app K) ≫
              (reindex(R,Z,W,a)).mapDerivedCategoryFactors.inv.app K))
    (hι :
      letI : Abelian (mods(Z)) := inferInstance
      letI : Abelian (mods(W)) := inferInstance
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
      let τ₀ := (eqToIso (dmStackDerivedPullback_eq (X := (sl(Z)).X) (X' := (sl(W)).X)
          r.hom Z.hM.1 W.hM.1)).symm.app (P.obj K₀) ≪≫ τ.app K₀
      let ψ := (fl(W)).map τ₀.inv ≫ θ.inv.app (P.obj K₀)
      ι ≫ (eqToIso (DmStackDualComplex_eq_comp W.F W.hF W.hStk W.site
          W.hM.1 topos(W) (derivedSheafMonoidalClosedData ringF(W)))).hom.app (op (Q.obj K₀)) =
          δ.inv.app (D₀.obj (op K₀)) ≫ G.map ((eqToIso (DmStackDualComplex_eq_comp Z.F Z.hF Z.hStk
            Z.site Z.hM.1 topos(Z) (derivedSheafMonoidalClosedData ringF(Z)))).hom.app (op (P.obj K₀))) ≫
            monoidalInternalDualComparison (C := DerivedCategory (mods(Z))) (D := DerivedCategory (mods(W))) G (M₀.obj K₀) ≫ V.map ψ.op)

end HodgeAtoms.Stack
