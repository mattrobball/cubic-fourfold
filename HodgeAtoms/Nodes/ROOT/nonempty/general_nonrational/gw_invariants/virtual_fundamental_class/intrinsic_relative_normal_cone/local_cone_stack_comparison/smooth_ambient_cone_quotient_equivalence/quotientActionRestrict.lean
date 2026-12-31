module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionClauseGeneric

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones CategoricalPullback
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-- A map of tests over `X` is, up to the spelling of its source, the map from the test with
structure map `f.left ≫ T.hom`. -/
private lemma over_hom_elim {T T' : Over X} (f : T' ⟶ T)
    (motive : ∀ W : Over X, (W ⟶ T) → Prop)
    (h : motive (Over.mk (f.left ≫ T.hom)) (Over.homMk f.left rfl)) : motive T' f := by
  obtain ⟨U', ⟨⟨⟩⟩, g'⟩ := T'
  obtain ⟨fL, ⟨⟨⟨⟩⟩⟩, hf⟩ := f
  change U' ⟶ X at g'
  change U' ⟶ T.left at fL
  obtain rfl : fL ≫ T.hom = g' := hf.trans (Category.comp_id _)
  exact h

private lemma restrict_hD {T T' : Over X} (f : T' ⟶ T) :
    (S.Q.obj ⟨op (Over.mk (f.left ≫ T.hom))⟩ : Type _) = (S.Q.obj ⟨op T'⟩ : Type _) :=
  over_hom_elim f (fun W _ => (S.Q.obj ⟨op (Over.mk (f.left ≫ T.hom))⟩ : Type _) =
    (S.Q.obj ⟨op W⟩ : Type _)) rfl

private lemma restrict_hiD {T T' : Over X} (f : T' ⟶ T) :
    HEq (S.Q.obj ⟨op (Over.mk (f.left ≫ T.hom))⟩).str (S.Q.obj ⟨op T'⟩).str :=
  over_hom_elim f (fun W _ => HEq (S.Q.obj ⟨op (Over.mk (f.left ≫ T.hom))⟩).str
    (S.Q.obj ⟨op W⟩).str) HEq.rfl

private lemma restrict_hF (T : Over X) : HEq (S.fibT T.left T.hom) (S.fibFunctor T) :=
  heq_of_eq (S.fibT_eq T.left T.hom)

private lemma restrict_hF₂ {T T' : Over X} (f : T' ⟶ T) :
    HEq (S.fibT T'.left (f.left ≫ T.hom)) (S.fibFunctor T') :=
  (heq_of_eq (S.fibT_eq T'.left (f.left ≫ T.hom))).trans
    (over_hom_elim f (fun W _ => HEq (S.fibFunctor (Over.mk (f.left ≫ T.hom))) (S.fibFunctor W))
      HEq.rfl)

private lemma restrict_hu {T T' : Over X} (f : T' ⟶ T) :
    HEq (S.Q.map (Over.homMk f.left rfl : Over.mk (f.left ≫ T.hom) ⟶ Over.mk T.hom).op.toLoc).toFunctor
      (S.Q.map f.op.toLoc).toFunctor :=
  over_hom_elim f (fun _ g => HEq
    (S.Q.map (Over.homMk f.left rfl : Over.mk (f.left ≫ T.hom) ⟶ Over.mk T.hom).op.toLoc).toFunctor
    (S.Q.map g.op.toLoc).toFunctor) HEq.rfl

private lemma restrict_hQ (T : Over X) (r : Γ(T.left, ⊤)) :
    HEq (S.scaleQ (Over.mk T.hom) r) (S.scaleQ T r) :=
  HEq.rfl

private lemma restrict_hQ₂ {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤)) :
    HEq (S.scaleQ (Over.mk (f.left ≫ T.hom)) (f.left.appTop r)) (S.scaleQ T' (f.left.appTop r)) :=
  over_hom_elim f (fun W g => HEq (S.scaleQ (Over.mk (f.left ≫ T.hom)) (f.left.appTop r))
    (S.scaleQ W (g.left.appTop r))) HEq.rfl

private lemma restrict_hρ {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤))
    (x : S.Q.obj ⟨op T⟩) :
    HEq (S.restrictT f.left T.hom r x) ((S.scaleQRestrictIso f r).hom.app x) :=
  (S.restrictT_heq f.left T.hom r x).trans
    (over_hom_elim f (fun _ g => HEq
      ((S.scaleQRestrictIso (Over.homMk f.left rfl : Over.mk (f.left ≫ T.hom) ⟶ Over.mk T.hom)
        r).hom.app x)
      ((S.scaleQRestrictIso g r).hom.app x)) HEq.rfl)

private lemma restrict_hp {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤))
    (x : S.Q.obj ⟨op T⟩) :
    HEq (Cones.scalarActionPullbackAt S.Z.toBase (schemeStackMap (𝟙 X)) S.actionTrans f.left r
        (restrictSectionOfStackOver S.Z f.left r) ((S.fibT T.left T.hom).obj x))
      (Cones.scalarActionPullbackAt S.Z.toBase (schemeStackMap (𝟙 X)) S.quotientAction.action
        f.left r (S.quotientAction.restrictSection f.left r) ((S.fibFunctor T).obj x)) :=
  pullAt_congr _ _ _ _ S.quotientAction_action.symm f.left r _ _
    (S.quotientAction_restrictSection f.left r).symm
    (congrArg (fun F : S.Q.obj ⟨op (Over.mk T.hom)⟩ ⥤ S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩ =>
      F.obj x) (S.fibT_eq T.left T.hom))

private lemma restrict_hK (T : Over X) (r : Γ(T.left, ⊤)) (x : S.Q.obj ⟨op T⟩) :
    HEq (S.scalarIsoT T.left r T.hom x).hom ((S.quotientCompare T r).hom.app x) :=
  (S.scalarIsoT_hom_heq T.left r T.hom x).trans (S.quotientCompare_hom_heq T r x).symm

private lemma restrict_hK₂ {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤))
    (x : S.Q.obj ⟨op T⟩) :
    HEq (S.scalarIsoT T'.left (f.left.appTop r) (f.left ≫ T.hom)
        ((S.Q.map (Over.homMk f.left rfl : Over.mk (f.left ≫ T.hom) ⟶ Over.mk T.hom).op.toLoc).toFunctor.obj
          x)).hom
      ((S.quotientCompare T' (f.left.appTop r)).hom.app ((S.Q.map f.op.toLoc).toFunctor.obj x)) :=
  (S.scalarIsoT_hom_heq T'.left (f.left.appTop r) (f.left ≫ T.hom) _).trans
    ((S.quotientCompare_hom_heq (Over.mk (f.left ≫ T.hom)) (f.left.appTop r) _).symm.trans
      (over_hom_elim f (fun W g => HEq
        ((S.quotientCompare (Over.mk (f.left ≫ T.hom)) (f.left.appTop r)).hom.app
          ((S.Q.map (Over.homMk f.left rfl : Over.mk (f.left ≫ T.hom) ⟶ Over.mk T.hom).op.toLoc).toFunctor.obj
            x))
        ((S.quotientCompare W (g.left.appTop r)).hom.app
          ((S.Q.map g.op.toLoc).toFunctor.obj x))) HEq.rfl))

/-- The restriction comparison of `quotientAction` is that of scalar pushforward. -/
lemma quotientAction_restrict_app {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤))
    (x : S.Q.obj ⟨op T⟩) :
    Cones.scalarActionPullbackAt S.Z.toBase (schemeStackMap (𝟙 X)) S.quotientAction.action
        f.left r (S.quotientAction.restrictSection f.left r) ((S.fibFunctor T).obj x) ≫
      (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.map
        ((S.quotientCompare T r).hom.app x) ≫
      eqToHom (S.pull_obj_fibOver f ((S.scaleQ T r).obj x)) =
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T'.left (f.left.appTop r) ⋙
      (S.quotientAction.action.app ⟨op T'.left⟩).toFunctor).map (eqToHom (S.pull_obj_fibOver f x)) ≫
      (S.quotientCompare T' (f.left.appTop r)).hom.app ((S.Q.map f.op.toLoc).toFunctor.obj x) ≫
      (S.fibFunctor T').map ((S.scaleQRestrictIso f r).hom.app x) :=
  restrict_move (S.pullAt_fibT f.left r T.hom x)
    (e₁ := S.pull_obj_fibT f.left T.hom ((S.scaleQ (Over.mk T.hom) r).obj x))
    (e₂ := S.pull_obj_fibT f.left T.hom x)
    (G := (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor)
    (F := S.fibT T.left T.hom) (F₂ := S.fibT T'.left (f.left ≫ T.hom))
    (u := (S.Q.map (Over.homMk f.left rfl : Over.mk (f.left ≫ T.hom) ⟶ Over.mk T.hom).op.toLoc).toFunctor)
    (Q := S.scaleQ (Over.mk T.hom) r)
    (Q₂ := S.scaleQ (Over.mk (f.left ≫ T.hom)) (f.left.appTop r))
    (ρ := S.restrictT f.left T.hom r x)
    (N := (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T.left r ⋙
      (S.actionTrans.app ⟨op T.left⟩).toFunctor))
    (M := (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T'.left (f.left.appTop r) ⋙
      (S.actionTrans.app ⟨op T'.left⟩).toFunctor))
    (x := x) (c := S.scalarIsoT T.left r T.hom x)
    (cT := S.scalarIsoT T'.left (f.left.appTop r) (f.left ≫ T.hom)
      ((S.Q.map (Over.homMk f.left rfl : Over.mk (f.left ≫ T.hom) ⟶ Over.mk T.hom).op.toLoc).toFunctor.obj x))
    (p := Cones.scalarActionPullbackAt S.Z.toBase (schemeStackMap (𝟙 X)) S.actionTrans f.left r
      (restrictSectionOfStackOver S.Z f.left r) ((S.fibT T.left T.hom).obj x))
    (C' := S.Q.obj ⟨op T⟩) (iC' := (S.Q.obj ⟨op T⟩).str)
    (D' := S.Q.obj ⟨op T'⟩) (iD' := (S.Q.obj ⟨op T'⟩).str) rfl HEq.rfl
    (S.restrict_hD f) (S.restrict_hiD f)
    (F' := S.fibFunctor T) (S.restrict_hF T) (F₂' := S.fibFunctor T') (S.restrict_hF₂ f)
    (u' := (S.Q.map f.op.toLoc).toFunctor) (S.restrict_hu f)
    (Q' := S.scaleQ T r) (S.restrict_hQ T r) (Q₂' := S.scaleQ T' (f.left.appTop r))
    (S.restrict_hQ₂ f r)
    (R' := S.scaleQRestrictIso f r) (x' := x) (S.restrict_hρ f r x) HEq.rfl
    (S.quotientAction_scalarAction T.left r)
    (S.quotientAction_scalarAction T'.left (f.left.appTop r))
    (e₂' := S.pull_obj_fibOver f x) (e₁' := S.pull_obj_fibOver f ((S.scaleQ T r).obj x))
    (p' := Cones.scalarActionPullbackAt S.Z.toBase (schemeStackMap (𝟙 X))
      S.quotientAction.action f.left r (S.quotientAction.restrictSection f.left r)
      ((S.fibFunctor T).obj x))
    (S.restrict_hp f r x)
    (K := S.quotientCompare T r) (S.restrict_hK T r x)
    (K₂ := S.quotientCompare T' (f.left.appTop r)) (S.restrict_hK₂ f r x)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
