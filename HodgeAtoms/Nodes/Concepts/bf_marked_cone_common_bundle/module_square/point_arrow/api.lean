module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.reindex.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_identity.api
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.reindex.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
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
/-- The chart arrow for the given two-cell induces the prescribed isomorphism
of its big flat points. -/
theorem markedChartPointArrow (Z W : MarkedConeSlice X)
      (U P : Scheme.{0}) (l : (schemeStack U).toSchPseudofunctor ⟶ (sl(Z)).X.toSchPseudofunctor)
      (l' : (schemeStack U).toSchPseudofunctor ⟶ (sl(W)).X.toSchPseudofunctor)
      (e : IsRepresentableWith (HoldsViaSome @Etale) l) (e' : IsRepresentableWith (HoldsViaSome @Etale) l')
      (g : (schemeStack P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      (s : IsRepresentableWith (HoldsViaSome @Smooth) g) (m : U ⟶ P) [o : AlgebraicGeometry.IsClosedImmersion m]
      (d : ofPresheafHom (yoneda.map m) ≫ g ≅ l ≫ Z.e.hom ≫ p.left)
      (d' : ofPresheafHom (yoneda.map m) ≫ g ≅ l' ≫ W.e.hom ≫ p.left)
      (α : l ≫ Z.e.hom ≅ l' ≫ W.e.hom)
      (hg : IsRepresentableWith (HoldsViaSome @Etale) (W.e.hom ≫ Z.e.inv)) :
    let c : chartOf(Z,p) := ⟨U,l,e,P,g,s,m,o,d⟩
    let c' : chartOf(W,p) := ⟨U,l',e',P,g,s,m,o,d'⟩
    let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
    let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (W.F.obj ⟨op T⟩) := fun T => W.hF (op T)
    let E := normalSheafChartEtaleObject c
    let E' := normalSheafChartEtaleObject c'
    let F := etalePostcompFunctor (X := (sl(Z)).X) (Y := (sl(W)).X) (W.e.hom ≫ Z.e.inv) hg
    let D := InducedCategory (AlgebraicSpaceEtaleObject (sl(Z)).X.toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (sl(Z)).X.toSchPseudofunctor => A.object)
    let qZ := schemeChartToBigFlat Z.F ⋙ (AsSmall.up : _ ⥤ C(Z))
    let α' : l' ≫ (W.e.hom ≫ Z.e.inv) ≅ l :=
      (α_ l' W.e.hom Z.e.inv).symm ≪≫ Bicategory.whiskerRightIso α.symm Z.e.inv ≪≫
        (α_ l Z.e.hom Z.e.inv) ≪≫ Bicategory.whiskerLeftIso l Z.e.unit.symm ≪≫ (ρ_ l)
    let τ := (markedChartPointIso p Z W U P l l' e e' g s m d d' α).val
    ∃ j : F.obj E'.object ≅ E.object, HEq j.hom.φ (𝟙 (AlgSpace.ofScheme.obj U)) ∧
      (∀ (T : Scheme.{0}ᵒᵖ) x (y : T.unop ⟶ U), HEq x y →
        HEq (j.hom.α T x).hom ((Pseudofunctor.StrongTrans.isoApp α' ⟨T⟩).hom.toNatTrans.app
          (ULift.up (Discrete.mk y)))) ∧
      ∀ (B : D) (cB : (F.obj E'.object).V ≅ AlgSpace.ofScheme.obj E'.U),
        HEq cB E'.chart → B = ⟨F.obj E'.object,E'.U,cB⟩ →
        ∃ b : B ⟶ (E : D), HEq b.hom j.hom ∧ HEq (qZ.map b) τ.hom := by
  intro c c' instZ instW E E' F D qZ α' τ
  obtain ⟨j,hj,ha,hq⟩ := markedChartIdentityIso Z.F U (AlgSpace.ofScheme.obj U) (Iso.refl _)
    l (l' ≫ (W.e.hom ≫ Z.e.inv)) e (F.obj E'.object).isEtale α'
  refine ⟨j,heq_of_eq hj,?_,?_⟩
  · intro T x y hx
    have h : x = y := eq_of_heq hx
    subst x
    exact ha T y
  intro B cB hc hb
  subst B
  have hc' : cB = Iso.refl _ := eq_of_heq hc
  subst cB
  refine ⟨InducedCategory.homMk j.hom, HEq.rfl, ?_⟩
  have hp := congrArg (fun t => (u(Z)).map t) hq
  refine (heq_of_eq hp).trans ?_
  unfold τ markedChartPointIso
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, eqToHom_refl, Category.comp_id,
    asIso_hom, Iso.symm_hom, Category.id_comp, eqToIso.inv, Iso.app_inv, Cat.Hom.toNatIso_inv]
  rfl

end HodgeAtoms.Stack
