module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.derived_square
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.site_reindex
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.site_modules
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.site_sheaves
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ring_at_point
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ringed_reindex
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_normalized
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.site_normalized
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {X : StackOver S} (hX : IsDeligneMumford X.X) (Z W : MarkedConeSlice X)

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
local notation "dm(" Z "," h ")" => dmStackDerivedPullback (MarkedConeSlice.e Z).hom h (MarkedConeSlice.hM Z).1
local notation "fl(" Z ")" => Sheaf.ringedToposTotalLeftPullback
  (structureSheafCommRing (sl(Z)).X.toSchPseudofunctor) ringF(Z) topos(Z)

local notation "du(" Z ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z)))
local notation "C(" Z ")" => AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck
local notation "J(" Z ")" => ((AsSmall.down : C(Z) ⥤ _).inducedTopology
  (@StackBigFlatSite.siteTopology _ (MarkedConeSlice.F Z) (fun T => MarkedConeSlice.hF Z (op T))
    (MarkedConeSlice.site Z)))

set_option backward.isDefEq.respectTransparency false in
/-- Equivalences of stacks are representable étale. -/
theorem markedEquivalenceEtale {A B : StackInGroupoids.{0}}
    (e : Bicategory.Equivalence A.toSchPseudofunctor B.toSchPseudofunctor) :
    IsRepresentableWith (HoldsViaSome @Etale) e.hom := by
  exact isRepresentableWith_holdsViaSome_of_app_isEquivalence A.isGroupoid B.isGroupoid
    e.hom (fun T => by rw [← e.appEquivalence_functor ⟨T⟩]; infer_instance) @Etale
    (fun _ => by infer_instance)

set_option backward.isDefEq.respectTransparency false in
/-- The exact equivalence on the two big flat module categories preserves
the linear markings and identifies the dual pullbacks naturally in every
derived object of the common stack. -/
theorem markedSliceComparison :
    ∃ (L : mods(Z) ⥤ mods(W)) (_ : L.IsEquivalence) (_ : L.Additive)
      (t : ∀ M : mods(Z), (pt(Z)).op ⋙ M.val.presheaf ≅ (pt(W)).op ⋙ (L.obj M).val.presheaf),
      (∀ (M N : mods(Z)) (f : M ⟶ N) (x : X.X.toSchPseudofunctor.CoGrothendieck)
          (m : M.val.obj (op ((pt(Z)).obj x))),
        (L.map f).val.app (op ((pt(W)).obj x)) ((t M).hom.app (op x) m) =
          (t N).hom.app (op x) (f.val.app (op ((pt(Z)).obj x)) m)) ∧
      (∀ (N : StackFiniteLocallyFreeModule X.X) (M : mods(Z)) s,
        IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e N M s →
          IsLinearFlatMarking W.F W.hF W.hStk W.site W.e N (L.obj M) (s ≪≫ t M)) ∧
      Nonempty (((dm(Z,hX)).op ⋙ du(Z)) ⋙ L.mapDerivedCategory ≅ (dm(W,hX)).op ⋙ du(W)) := by
  let r := W.e.trans Z.e.symm
  have hg := markedEquivalenceEtale (A := (sl(W)).X) (B := (sl(Z)).X) r
  let l : r.hom ≫ Z.e.hom ≅ W.e.hom :=
    (α_ W.e.hom Z.e.inv Z.e.hom) ≪≫ Bicategory.whiskerLeftIso W.e.hom Z.e.counit ≪≫
      (ρ_ W.e.hom)
  obtain ⟨R,j,i,a,hj,ha,hR,hc,hcc,_⟩ := markedSiteNormalized Z W
  have hs := markedSiteSheaves Z W R i
  let u : ringCatSheaf ringF(W) ⟶ (R.sheafPushforwardContinuous RingCat.{1} J(W) J(Z)).obj
      (ringCatSheaf ringF(Z)) := ⟨CategoryTheory.Functor.whiskerRight a.inv
        (forget₂ CommRingCat RingCat.{1})⟩
  let L := SheafOfModules.pushforward.{1} u
  let t : ∀ M : mods(Z), (pt(Z)).op ⋙ M.val.presheaf ≅ (pt(W)).op ⋙ (L.obj M).val.presheaf :=
    fun M => CategoryTheory.Functor.isoWhiskerRight (NatIso.op i) M.val.presheaf
  obtain ⟨hL,nat,lin⟩ := markedSiteModules Z W R i a ha
  have : L.IsEquivalence := hL
  refine ⟨L,hL,inferInstance,t,nat,lin,?_⟩
  obtain ⟨φ,e,b,_,he,hb,hd⟩ := markedRingedReindex ringF(Z) ringF(W) R a hL
  obtain ⟨sq⟩ := markedRingedSquare Z W Z.hM.1 W.hM.1 r hg R j φ e a he hj
  obtain ⟨w,hw⟩ := markedDerivedSquare hX Z W (W.e.hom ≫ Z.e.inv) l φ sq
  have hf := markedDualOnSitesNormalized Z.F W.F Z.hF W.hF Z.hStk W.hStk
    Z.site W.site Z.hM.1 W.hM.1 topos(Z) topos(W) φ L b dm(Z,hX) dm(W,hX) hd w
  exact ⟨hf.choose_spec.choose⟩

end HodgeAtoms.Stack
