module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_quotient_pullback_push_naturality
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public noncomputable section
open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack.CotangentLocal
universe w u v t
set_option backward.isDefEq.respectTransparency false

private theorem transportedFiberMap {A B C D : Cat.{w,t}}
    (L : A ⟶ B) (R : C ⟶ D) {F F' : A ⟶ C} {G G' : B ⟶ D}
    (h : F = F') (k : G = G') (i : L ≫ G' ≅ F' ≫ R)
    (x : B) (y : A) (f : x ⟶ L.toFunctor.obj y) :
    G.toFunctor.map f ≫
      (eqToIso (congrArg (fun T => L ≫ T) k) ≪≫ i ≪≫
        eqToIso (congrArg (fun T => T ≫ R) h.symm)).hom.toNatTrans.app y ≫
      R.toFunctor.map (eqToHom (congrArg (fun T => T.toFunctor.obj y) h)) =
    eqToHom (congrArg (fun T => T.toFunctor.obj x) k) ≫
      G'.toFunctor.map f ≫ i.hom.toNatTrans.app y := by
  subst F' G'
  simp

theorem modificationFiberNaturality {C : Type u} [Category.{v} C]
    {P Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,t}}
    {σ ρ : P ⟶ Q} (i : σ ⟶ ρ) {x y : P.CoGrothendieck} (f : x ⟶ y) :
    ((map σ).map f).fiber ≫ (Q.map f.base.op.toLoc).toFunctor.map
      ((i.as.app ⟨op y.base⟩).toNatTrans.app y.fiber) =
    (i.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫ ((map ρ).map f).fiber := by
  have h := congrArg (fun a => a.toNatTrans.app y.fiber) (i.as.naturality f.base.op.toLoc)
  change (i.as.app ⟨op x.base⟩).toNatTrans.app
    ((P.map f.base.op.toLoc).toFunctor.obj y.fiber) ≫
      (ρ.naturality f.base.op.toLoc).hom.toNatTrans.app y.fiber =
    (σ.naturality f.base.op.toLoc).hom.toNatTrans.app y.fiber ≫
      (Q.map f.base.op.toLoc).toFunctor.map ((i.as.app ⟨op y.base⟩).toNatTrans.app y.fiber) at h
  simp only [Pseudofunctor.CoGrothendieck.map_map_fiber, Category.assoc, ← h]
  rw [← Category.assoc, NatTrans.naturality, Category.assoc]

private theorem pushforwardGeneratorMap {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
    (l : A ⟶ A') (r : B ⟶ B') (h : d ≫ r = l ≫ d')
    {x y : QuotientObject J A B d} (f : x ⟶ y) (W : C) (p : x.torsor.sheaf.obj.obj (op W)) :
    ((QuotientObject.pushforward l r h).map f).toIso.hom.hom.hom.app (op W)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map l)).hom.app (op W) p) =
    (y.torsor.toMap ((abelianSheafToGrpSheaf J).map l)).hom.app (op W)
      (f.toIso.hom.hom.hom.app (op W) p) :=
  congrArg (fun k => k.hom.app (op W) p) (Sheaf.Torsor.toMap_mapLift _ _ :
    x.torsor.toMap ((abelianSheafToGrpSheaf J).map l) ≫
      ((QuotientObject.pushforward l r h).map f).toIso.hom.hom = _)

section
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
    (l : A' ⟶ A) (r : B' ⟶ B) (h : d' ≫ r = l ≫ d)
    {σ : abelianQuotientStack J A' B' d' ⟶ abelianQuotientStack J A B d}
    (M : QuotientObject.MonoidalStackMorphism J A' B' A B d' d
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
        (Classical.choose (abelianQuotientStack_picardStructure J A B d))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))))
    (i : σ ≅ M.trans l r h)
include i in
private theorem selectedPushforwardFiberSquare :
    ∃ s : ∀ x : ((abelianQuotientStack J A' B' d')).CoGrothendieck, ((map σ).obj x).fiber ≅ (QuotientObject.pushforward
            (J := J.over x.base)
  (d := (J.overPullback AddCommGrpCat.{w} x.base).map d')
  (d' := (J.overPullback AddCommGrpCat.{w} x.base).map d)
  ((J.overPullback AddCommGrpCat.{w} x.base).map l)
  ((J.overPullback AddCommGrpCat.{w} x.base).map r)
  ((J.overPullback AddCommGrpCat.{w} x.base).map_commSq (CommSq.mk h)).w).obj x.fiber,
      ∀ {x y : ((abelianQuotientStack J A' B' d')).CoGrothendieck} (f : x ⟶ y),
      ((map σ).map f).fiber ≫ (((abelianQuotientStack J A B d)).map f.base.op.toLoc).toFunctor.map (s y).hom =
        (s x).hom ≫ (QuotientObject.pushforward
            (J := J.over x.base)
  (d := (J.overPullback AddCommGrpCat.{w} x.base).map d')
  (d' := (J.overPullback AddCommGrpCat.{w} x.base).map d)
  ((J.overPullback AddCommGrpCat.{w} x.base).map l)
  ((J.overPullback AddCommGrpCat.{w} x.base).map r)
  ((J.overPullback AddCommGrpCat.{w} x.base).map_commSq (CommSq.mk h)).w).map f.fiber ≫
          (QuotientObject.restrictionPullbackComparison l r h f.base).hom.app y.fiber := by
  let E (x : ((abelianQuotientStack J A' B' d')).CoGrothendieck) := congrArg (fun T => T.toFunctor.obj x.fiber)
    (M.trans_app l r h x.base)
  have hi (x : ((abelianQuotientStack J A' B' d')).CoGrothendieck) : IsIso ((i.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) := by
    refine ⟨(i.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber, ?_, ?_⟩
    · exact congrArg (fun a => a.toNatTrans.app x.fiber)
        ((Pseudofunctor.StrongTrans.homCategory.ext_iff.mp i.hom_inv_id) ⟨op x.base⟩)
    · exact congrArg (fun a => a.toNatTrans.app x.fiber)
        ((Pseudofunctor.StrongTrans.homCategory.ext_iff.mp i.inv_hom_id) ⟨op x.base⟩)
  refine ⟨fun x => asIso ((i.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) ≪≫
    eqToIso (E x), ?_⟩
  intro x y f
  have sq := modificationFiberNaturality i.hom f
  have sq' : ((map (M.trans l r h)).map f).fiber ≫ (((abelianQuotientStack J A B d)).map f.base.op.toLoc).toFunctor.map (eqToHom (E y)) =
      eqToHom (E x) ≫ (QuotientObject.pushforward
            (J := J.over x.base)
  (d := (J.overPullback AddCommGrpCat.{w} x.base).map d')
  (d' := (J.overPullback AddCommGrpCat.{w} x.base).map d)
  ((J.overPullback AddCommGrpCat.{w} x.base).map l)
  ((J.overPullback AddCommGrpCat.{w} x.base).map r)
  ((J.overPullback AddCommGrpCat.{w} x.base).map_commSq (CommSq.mk h)).w).map f.fiber ≫
        (QuotientObject.restrictionPullbackComparison l r h f.base).hom.app y.fiber := by
    rw [Pseudofunctor.CoGrothendieck.map_map_fiber, M.trans_naturality, Category.assoc]
    exact transportedFiberMap (((abelianQuotientStack J A' B' d')).map f.base.op.toLoc) (((abelianQuotientStack J A B d)).map f.base.op.toLoc)
      (M.trans_app l r h y.base) (M.trans_app l r h x.base)
      (Cat.Hom.isoMk (QuotientObject.restrictionPullbackComparison l r h f.base))
      x.fiber y.fiber f.fiber
  simp only [Iso.trans_hom, asIso_hom, eqToIso.hom, Functor.map_comp]
  rw [← Category.assoc, sq, Category.assoc, sq', Category.assoc]

include i in
theorem selectedGeneratorSquare :
    ∃ s : ∀ x : ((abelianQuotientStack J A' B' d')).CoGrothendieck, ((map σ).obj x).fiber ≅ (QuotientObject.pushforward
            (J := J.over x.base)
  (d := (J.overPullback AddCommGrpCat.{w} x.base).map d')
  (d' := (J.overPullback AddCommGrpCat.{w} x.base).map d)
  ((J.overPullback AddCommGrpCat.{w} x.base).map l)
  ((J.overPullback AddCommGrpCat.{w} x.base).map r)
  ((J.overPullback AddCommGrpCat.{w} x.base).map_commSq (CommSq.mk h)).w).obj x.fiber,
      ∀ {x y : ((abelianQuotientStack J A' B' d')).CoGrothendieck} (f : x ⟶ y),
      ∀ (W : Over x.base) (p : x.fiber.torsor.sheaf.obj.obj (op W)),
        ((map σ).map f).fiber.toIso.hom.hom.hom.app (op W)
          ((s x).inv.toIso.hom.hom.hom.app (op W)
            ((x.fiber.torsor.toMap ((abelianSheafToGrpSheaf (J.over x.base)).map
              ((J.overPullback AddCommGrpCat.{w} x.base).map l))).hom.app (op W) p)) =
          (s y).inv.toIso.hom.hom.hom.app (op ((Over.map f.base).obj W))
            ((y.fiber.torsor.toMap ((abelianSheafToGrpSheaf (J.over y.base)).map
              ((J.overPullback AddCommGrpCat.{w} y.base).map l))).hom.app
              (op ((Over.map f.base).obj W)) (f.fiber.toIso.hom.hom.hom.app (op W) p)) := by
  obtain ⟨s, hs⟩ := selectedPushforwardFiberSquare l r h M i
  refine ⟨s, ?_⟩
  intro x y f W p
  let R := ((abelianQuotientStack J A B d).map f.base.op.toLoc).toFunctor
  have sq := hs f
  have sq' := congrArg (fun k => (s x).inv ≫ k ≫ R.map (s y).inv) sq
  simp only [Category.assoc, R, ← Functor.map_comp, Iso.hom_inv_id, Iso.inv_hom_id_assoc] at sq'
  let g := (x.fiber.torsor.toMap ((abelianSheafToGrpSheaf (J.over x.base)).map
    ((J.overPullback AddCommGrpCat.{w} x.base).map l))).hom.app (op W) p
  have q := congrArg (fun k => k.toIso.hom.hom.hom.app (op W) g) sq'
  refine q.trans ?_
  have hg := pushforwardGeneratorMap
    ((J.overPullback AddCommGrpCat.{w} x.base).map l)
    ((J.overPullback AddCommGrpCat.{w} x.base).map r)
    ((J.overPullback AddCommGrpCat.{w} x.base).map_commSq (CommSq.mk h)).w f.fiber W p
  have hr := QuotientObject.restrictionPullbackComparison_hom_app_toMap l r h f.base
    y.fiber W (f.fiber.toIso.hom.hom.hom.app (op W) p)
  exact congrArg ((s y).inv.toIso.hom.hom.hom.app (op ((Over.map f.base).obj W)))
    ((congrArg (((QuotientObject.restrictionPullbackComparison l r h f.base).hom.app
      y.fiber).toIso.hom.hom.hom.app (op W)) hg).trans hr)

end
end HodgeAtoms.Stack.CotangentLocal
