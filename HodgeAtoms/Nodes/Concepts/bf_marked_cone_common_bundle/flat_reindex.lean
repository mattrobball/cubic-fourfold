module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_data
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_modules
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_assembly.api
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp.is_equivalence
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Scalar transports through the same ring of test sections agree on both charts. -/
theorem markedFlatScalar {A B C : CommRingCat.{1}} {R : RingCat.{1}}
    (h : A = C) (k : B = C)
    (p : R = (forget₂ CommRingCat RingCat).obj A)
    (q : R = (forget₂ CommRingCat RingCat).obj B) (a : C) :
    ∃ r : R, eqToHom p r = (show (forget₂ CommRingCat RingCat).obj A from eqToHom h.symm a) ∧
      eqToHom q r = (show (forget₂ CommRingCat RingCat).obj B from eqToHom k.symm a) := by
  subst A B R
  exact ⟨a, rfl, rfl⟩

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

set_option backward.isDefEq.respectTransparency false in
/-- A module comparison on represented tests transports the given linear marking. -/
theorem markedFlatReindexOfIso
    [CategoryTheory.Functor.IsContinuous b(Z) ((Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology)
      ((AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _).inducedTopology (@StackBigFlatSite.siteTopology _ Z.F (fun T => Z.hF (op T)) Z.site))]
    [CategoryTheory.Functor.IsContinuous b(W) ((Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology)
      ((AsSmall.down : AsSmall.{1} W.F.CoGrothendieck ⥤ _).inducedTopology (@StackBigFlatSite.siteTopology _ W.F (fun T => W.hF (op T)) W.site))]
    (p : (RX(X)).obj = b(Z).op ⋙ (ringCatSheaf O(Z)).obj)
    (q : (RX(X)).obj = b(W).op ⋙ (ringCatSheaf O(W)).obj)
    (L : A(Z) ⥤ A(W)) (i : P(X, Z, p) ≅ L ⋙ P(X, W, q)) :
    let U := SheafOfModules.forget.{1} (RX(X)) ⋙ PresheafOfModules.toPresheaf (RX(X)).obj
    let t : ∀ M : A(Z), b(Z).op ⋙ M.val.presheaf ≅ b(W).op ⋙ (L.obj M).val.presheaf :=
      fun M => U.mapIso (i.app M)
    (∀ (M N : A(Z)) (f : M ⟶ N) (x : X.X.toSchPseudofunctor.CoGrothendieck)
      (m : M.val.obj (op (b(Z).obj x))),
      (L.map f).val.app (op (b(W).obj x)) ((t M).hom.app (op x) m) =
        (show (L.obj N).val.obj (op (b(W).obj x)) from
          (t N).hom.app (op x) (f.val.app (op (b(Z).obj x)) m))) ∧
    ∀ (N : StackFiniteLocallyFreeModule X.X) (M : A(Z))
      (s : N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ b(Z).op ⋙ M.val.presheaf),
      IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e N M s →
      IsLinearFlatMarking W.F W.hF W.hStk W.site W.e N (L.obj M) (s ≪≫ t M) := by
  intro U t
  constructor
  · intro M N f x m
    have e := congrArg U.map (i.hom.naturality f).symm
    rw [U.map_comp, U.map_comp] at e
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op x)) m
  intro N M s hs
  rw [IsLinearFlatMarking.iff] at hs ⊢
  intro _ x
  obtain ⟨h, hm⟩ := hs x
  have he := (pointsToBigFlat_ring_eq W.F W.hF W.site (X := X.X) W.e.inv).trans
    (pointsToBigFlat_ring_eq Z.F Z.hF Z.site (X := X.X) Z.e.inv).symm
  have k := (CategoryTheory.Functor.congr_obj he (op x)).trans h
  refine ⟨k, ?_⟩
  intro a m
  obtain ⟨r, hr, hr'⟩ := markedFlatScalar h k
    (CategoryTheory.Functor.congr_obj p (op x)) (CategoryTheory.Functor.congr_obj q (op x)) (ULift.up a)
  have hl := ((i.hom.app M).val.app (op x)).hom.map_smul r
    (show (P(X, Z, p).obj M).val.obj (op x) from s.hom.app (op x) (ULift.up m))
  change (t M).hom.app (op x)
      ((eqToHom p).app (op x) r • (show M.val.obj (op (b(Z).obj x)) from s.hom.app (op x) (ULift.up m))) =
    (show (ringCatSheaf O(W)).obj.obj (op (b(W).obj x)) from (eqToHom q).app (op x) r) •
      (show (L.obj M).val.obj (op (b(W).obj x)) from
        (t M).hom.app (op x) (s.hom.app (op x) (ULift.up m))) at hl
  rw [CategoryTheory.eqToHom_app, CategoryTheory.eqToHom_app] at hl
  have h₁ := congrArg (fun c : (ringCatSheaf O(Z)).obj.obj (op (b(Z).obj x)) =>
    c • (show M.val.obj (op (b(Z).obj x)) from s.hom.app (op x) (ULift.up m))) hr
  have h₂ := congrArg (fun c : (ringCatSheaf O(W)).obj.obj (op (b(W).obj x)) =>
    c • (show (L.obj M).val.obj (op (b(W).obj x)) from
      (t M).hom.app (op x) (s.hom.app (op x) (ULift.up m)))) hr'
  exact (congrArg (fun v : M.val.obj (op (b(Z).obj x)) => (t M).hom.app (op x) v)
    ((hm a m).trans h₁.symm)).trans (hl.trans h₂)


set_option backward.isDefEq.respectTransparency false in
/-- Flat module categories of two marked slices are equivalent with the same linear sections on represented tests. -/
theorem exists_markedFlatReindex :
    ∃ L : A(Z) ⥤ A(W), L.IsEquivalence ∧
      ∃ t : ∀ M : A(Z), b(Z).op ⋙ M.val.presheaf ≅ b(W).op ⋙ (L.obj M).val.presheaf,
    (∀ (M N : A(Z)) (f : M ⟶ N) (x : X.X.toSchPseudofunctor.CoGrothendieck)
      (m : M.val.obj (op (b(Z).obj x))),
      (L.map f).val.app (op (b(W).obj x)) ((t M).hom.app (op x) m) =
        (show (L.obj N).val.obj (op (b(W).obj x)) from
          (t N).hom.app (op x) (f.val.app (op (b(Z).obj x)) m))) ∧
    ∀ (N : StackFiniteLocallyFreeModule X.X) (M : A(Z))
      (s : N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ b(Z).op ⋙ M.val.presheaf),
      IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e N M s →
      IsLinearFlatMarking W.F W.hF W.hStk W.site W.e N (L.obj M) (s ≪≫ t M) := by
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
  let L := P(X, Z, p) ⋙ P(X, W, q).inv
  let i : P(X, Z, p) ≅ L ⋙ P(X, W, q) :=
    (CategoryTheory.Functor.rightUnitor _).symm ≪≫
      CategoryTheory.Functor.isoWhiskerLeft _ P(X, W, q).asEquivalence.counitIso.symm
  let U := SheafOfModules.forget.{1} (RX(X)) ⋙ PresheafOfModules.toPresheaf (RX(X)).obj
  exact ⟨L, inferInstance, fun M => U.mapIso (i.app M), markedFlatReindexOfIso Z W p q L i⟩

end HodgeAtoms.Stack
