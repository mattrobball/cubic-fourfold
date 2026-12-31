module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPushGenerators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPushRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPushTransport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_quotient_pullback_push_naturality
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp

public noncomputable section
open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack.CotangentLocal
universe w u v t
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (j : V ⟶ U)
    [∀ X : Over U, HasWeakSheafify ((J.over U).over X) (Type w)]
    [∀ X : Over U, ((J.over U).over X).WEqualsLocallyBijective (Type w)]
    [∀ X : Over V, HasWeakSheafify ((J.over V).over X) (Type w)]
    [∀ X : Over V, ((J.over V).over X).WEqualsLocallyBijective (Type w)]
    {A B : Sheaf (J.over U) AddCommGrpCat.{w}} {d : A ⟶ B}
    {A' B' : Sheaf (J.over V) AddCommGrpCat.{w}} {d' : A' ⟶ B'}
    (l : A' ⟶ (J.overMapPullback AddCommGrpCat.{w} j).obj A)
    (r : B' ⟶ (J.overMapPullback AddCommGrpCat.{w} j).obj B)
    (h : d' ≫ r = l ≫ (J.overMapPullback AddCommGrpCat.{w} j).map d)
    (τ : abelianQuotientStack (J.over V) A' B' d' ⟶
      (Over.map j).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) A B d))
    (i : τ ≫ abelianQuotientStackOverMapRestriction J j A B d ≅
      selectedPushforwardStackCoherence J V d' ((J.overMapPullback AddCommGrpCat.{w} j).map d) l r h)

include i in
theorem transposedGeneratorNaturality :
    ∃ s : ∀ x : ((abelianQuotientStack (J.over V) A' B' d')).CoGrothendieck, (overmapFunctor J j A B d x.base).obj ((map τ).obj x).fiber ≅ (QuotientObject.pushforward
            (J := (J.over V).over x.base)
  (d := ((J.over V).overPullback AddCommGrpCat.{w} x.base).map d')
  (d' := ((J.over V).overPullback AddCommGrpCat.{w} x.base).map ((J.overMapPullback AddCommGrpCat.{w} j).map d))
  (((J.over V).overPullback AddCommGrpCat.{w} x.base).map l)
  (((J.over V).overPullback AddCommGrpCat.{w} x.base).map r)
  (((J.over V).overPullback AddCommGrpCat.{w} x.base).map_commSq (CommSq.mk h)).w).obj x.fiber,
      ∀ {x y : ((abelianQuotientStack (J.over V) A' B' d')).CoGrothendieck} (f : x ⟶ y),
      ∀ (W : Over x.base) (p : x.fiber.torsor.sheaf.obj.obj (op W)),
        ((map τ).map f).fiber.toIso.hom.hom.hom.app (op ((overMapSliceForward j x.base).obj W))
          (overmapSection J j A B d x.base ((map τ).obj x).fiber W
          ((s x).inv.toIso.hom.hom.hom.app (op W)
            ((x.fiber.torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over x.base)).map
              (((J.over V).overPullback AddCommGrpCat.{w} x.base).map l))).hom.app (op W) p))) =
          overmapSection J j A B d y.base ((map τ).obj y).fiber ((Over.map f.base).obj W) (
          (s y).inv.toIso.hom.hom.hom.app (op ((Over.map f.base).obj W))
            ((y.fiber.torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over y.base)).map
              (((J.over V).overPullback AddCommGrpCat.{w} y.base).map l))).hom.app
              (op ((Over.map f.base).obj W)) (f.fiber.toIso.hom.hom.hom.app (op W) p))) := by

  let R := abelianQuotientStackOverMapRestriction J j A B d
  obtain ⟨M, hM⟩ := selectedAssignmentEq J l r h
  have im : τ ≫ R ≅ M.trans l r h := i ≪≫ eqToIso hM
  obtain ⟨s, hs⟩ := selectedGeneratorSquare (σ := τ ≫ R) (J := J.over V)
    (d := (J.overMapPullback AddCommGrpCat.{w} j).map d) (d' := d') l r h M im
  let E (x : (abelianQuotientStack (J.over V) A' B' d').CoGrothendieck) :
      ((map (τ ≫ R)).obj x).fiber =
        (overmapFunctor J j A B d x.base).obj ((map τ).obj x).fiber :=
    congrArg (fun F => F.obj ((map τ).obj x).fiber)
      (abelianQuotientStackOverMapRestriction_app_toFunctor J j A B d x.base)
  refine ⟨fun x => (eqToIso (E x)).symm ≪≫ s x, ?_⟩
  intro x y f W p
  have h₁ := hs f W p
  rw [mapCompositionFiber] at h₁
  let g := (s x).inv.toIso.hom.hom.hom.app (op W)
    ((x.fiber.torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over x.base)).map
      (((J.over V).overPullback AddCommGrpCat.{w} x.base).map l))).hom.app (op W) p)
  refine (restrictedTotalSectionMap J j ((map τ).map f) W g).trans ?_
  exact congrArg (fun a => overmapSection J j A B d y.base ((map τ).obj y).fiber
    ((Over.map f.base).obj W) ((eqToHom (E y)).toIso.hom.hom.hom.app
      (op ((Over.map f.base).obj W)) a)) h₁

end
end HodgeAtoms.Stack.CotangentLocal

