module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_data
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_modules
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_assembly.api
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp.is_equivalence
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_reindex
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {X : StackOver S} (Z W : MarkedConeSlice X)

set_option quotPrecheck false
local notation "O(" Z ")" => (@StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} _ (MarkedConeSlice.F Z) (fun T => MarkedConeSlice.hF Z (op T)) (MarkedConeSlice.site Z))
local notation "A(" Z ")" => SheafOfModules.{1} (ringCatSheaf O(Z))
local notation "b(" Z ")" =>
  (Pseudofunctor.CoGrothendieck.map (MarkedConeSlice.e Z).inv ⋙
    sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
      (AsSmall.up : _ ⥤ AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck))
local notation "RX(" X ")" => ringCatSheaf (commRingSheafUniverseLift.{1, 0, 0, 1}
    (StackBigFlatSite.structureSheaf (StackOver.X X).toSchPseudofunctor (StackOver.X X).isGroupoid))
local notation "P(" X ", " Z ", " h ")" => (SheafOfModules.pushforward.{1}
    (F := b(Z)) (R := ringCatSheaf O(Z)) (S := RX(X)) ⟨eqToHom h⟩)

local notation "C(" Z ")" => AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck
local notation "J(" Z ")" => ((AsSmall.down : C(Z) ⥤ _).inducedTopology
  (@StackBigFlatSite.siteTopology _ (MarkedConeSlice.F Z) (fun T => MarkedConeSlice.hF Z (op T))
    (MarkedConeSlice.site Z)))

set_option backward.isDefEq.respectTransparency false in
/-- Module reindexing gives the prescribed comparison on represented points. -/
theorem markedSiteModules (R : C(W) ⥤ C(Z)) [R.IsContinuous J(W) J(Z)]
    (i : b(W) ⋙ R ≅ b(Z)) (a : R.op ⋙ O(Z).obj ≅ O(W).obj)
    (ha : ∀ x, a.hom.app (b(W).op.obj x) =
        O(Z).obj.map (i.inv.app x.unop).op ≫
        eqToHom (CategoryTheory.Functor.congr_obj
          ((pointsToBigFlat_ring_eq Z.F Z.hF Z.site (X := X.X) Z.e.inv).trans
          (pointsToBigFlat_ring_eq W.F W.hF W.site (X := X.X) W.e.inv).symm) x)) :
    let u : ringCatSheaf O(W) ⟶ (R.sheafPushforwardContinuous RingCat.{1} J(W) J(Z)).obj
        (ringCatSheaf O(Z)) := ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{1})⟩
    let L := SheafOfModules.pushforward.{1} u
    let t : ∀ M : A(Z), b(Z).op ⋙ M.val.presheaf ≅ b(W).op ⋙ (L.obj M).val.presheaf :=
      fun M => CategoryTheory.Functor.isoWhiskerRight (NatIso.op i) M.val.presheaf
    L.IsEquivalence ∧
    (∀ (M N : A(Z)) (f : M ⟶ N) (x : X.X.toSchPseudofunctor.CoGrothendieck)
      (m : M.val.obj (op (b(Z).obj x))),
      (L.map f).val.app (op (b(W).obj x)) ((t M).hom.app (op x) m) =
        (show (L.obj N).val.obj (op (b(W).obj x)) from
          (t N).hom.app (op x) (f.val.app (op (b(Z).obj x)) m))) ∧
    ∀ (N : StackFiniteLocallyFreeModule X.X) (M : A(Z))
      (s : N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ b(Z).op ⋙ M.val.presheaf),
      IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e N M s →
      IsLinearFlatMarking W.F W.hF W.hStk W.site W.e N (L.obj M) (s ≪≫ t M) := by
  intro u L t
  have hz : (Pseudofunctor.CoGrothendieck.map Z.e.inv).IsEquivalence :=
    coGrothendieckMap_isEquivalence Z.e.inv (fun a => by
      rw [← Z.e.appEquivalence_inverse a]
      infer_instance)
  have hw : (Pseudofunctor.CoGrothendieck.map W.e.inv).IsEquivalence :=
    coGrothendieckMap_isEquivalence W.e.inv (fun a => by
      rw [← W.e.appEquivalence_inverse a]
      infer_instance)
  have hdZ := pointsToBigFlat_isDenseSubsite Z.F Z.hF Z.site (X := X.X) Z.e.inv hz
  have hdW := pointsToBigFlat_isDenseSubsite W.F W.hF W.site (X := X.X) W.e.inv hw
  obtain ⟨p, hp⟩ := pointsToBigFlat_module_isEquivalence Z.F Z.hF Z.site (X := X.X) Z.e.inv hz
  obtain ⟨q, hq⟩ := pointsToBigFlat_module_isEquivalence W.F W.hF W.site (X := X.X) W.e.inv hw
  let f : RX(X) ⟶ (b(Z).sheafPushforwardContinuous RingCat.{1} _ J(Z)).obj
      (ringCatSheaf O(Z)) := ⟨eqToHom p⟩
  let g : RX(X) ⟶ (b(W).sheafPushforwardContinuous RingCat.{1} _ J(W)).obj
      (ringCatSheaf O(W)) := ⟨eqToHom q⟩
  let : (b(W) ⋙ R).IsContinuous ((Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology) J(Z) :=
    CategoryTheory.Functor.isContinuous_comp _ _ _ J(W) _
  have eq : f ≫ (CategoryTheory.Functor.sheafPushforwardContinuousNatTrans i.hom _ _ _).app
      (ringCatSheaf O(Z)) = g ≫ (b(W).sheafPushforwardContinuous RingCat.{1} _ J(W)).map u := by
    ext x : 3
    let V := forget₂ CommRingCat RingCat.{1}
    let w := b(W).op.obj x
    have ie : O(Z).obj.map (i.hom.app x.unop).op ≫ a.hom.app w =
        eqToHom (CategoryTheory.Functor.congr_obj
          ((pointsToBigFlat_ring_eq Z.F Z.hF Z.site (X := X.X) Z.e.inv).trans
          (pointsToBigFlat_ring_eq W.F W.hF W.site (X := X.X) W.e.inv).symm) x) := by
      dsimp only [w]
      rw [ha, ← Category.assoc, ← CategoryTheory.Functor.map_comp, ← op_comp,
        i.inv_hom_id_app, op_id, CategoryTheory.Functor.map_id, Category.id_comp]
    change (eqToHom p).app x ≫ V.map (O(Z).obj.map (i.hom.app x.unop).op) =
      (eqToHom q).app x ≫ V.map (a.inv.app w)
    erw [← cancel_mono (V.map (a.hom.app w)), Category.assoc, Category.assoc,
      ← V.map_comp, ← V.map_comp, ie, a.inv_hom_id_app, V.map_id, Category.comp_id,
      eqToHom_app, eqToHom_app, eqToHom_map, eqToHom_trans]
  let k : P(X, Z, p) ≅ L ⋙ P(X, W, q) :=
    SheafOfModules.pushforwardNatIso f i ≪≫ SheafOfModules.pushforwardCongr eq ≪≫
      (SheafOfModules.pushforwardComp g u).symm
  have : (L ⋙ P(X, W, q)).IsEquivalence := CategoryTheory.Functor.isEquivalence_of_iso k
  exact ⟨CategoryTheory.Functor.isEquivalence_of_comp_right L P(X, W, q),
    markedFlatReindexOfIso Z W p q L k⟩

end HodgeAtoms.Stack
