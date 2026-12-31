module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphismOn
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_hom_amalgamation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Let `x` be an object lying below two objects of the form `iM u` and `iM u'`, by morphisms that
differ by `iM α`. Then the two composites through a natural family `p (iM u) ⟶ iB (p₀ u)` and a
natural family `b (iB w) ⟶ w` differ by `p₀ α`. -/
theorem map_comp_app_eq_of_comp_map {A E B' B₀ : Type*} [Category* A] [Category* E]
    [Category* B'] [Category* B₀] (iM : A ⥤ E) (p : E ⥤ B') (p₀ : A ⥤ B₀) (iB : B₀ ⥤ B')
    (b : B' ⥤ B₀) (ip : ∀ u, p.obj (iM.obj u) ⟶ iB.obj (p₀.obj u))
    (hip : ∀ {u u'} (α : u ⟶ u'), p.map (iM.map α) ≫ ip u' = ip u ≫ iB.map (p₀.map α))
    (ib : ∀ w, b.obj (iB.obj w) ⟶ w)
    (hib : ∀ {w w'} (f : w ⟶ w'), b.map (iB.map f) ≫ ib w' = ib w ≫ f) {y : B'} {x : E}
    (q : y ⟶ p.obj x) {u u' : A} (e : x ⟶ iM.obj u) (e' : x ⟶ iM.obj u') (α : u ⟶ u')
    (hα : e ≫ iM.map α = e') :
    b.map (q ≫ p.map e' ≫ ip u') ≫ ib (p₀.obj u') =
      (b.map (q ≫ p.map e ≫ ip u) ≫ ib (p₀.obj u)) ≫ p₀.map α := by
  subst hα
  have h : q ≫ p.map (e ≫ iM.map α) ≫ ip u' = (q ≫ p.map e ≫ ip u) ≫ iB.map (p₀.map α) := by
    rw [p.map_comp, Category.assoc, hip]
    simp only [Category.assoc]
  rw [h, b.map_comp, Category.assoc, hib, Category.assoc]

variable {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
  (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
  (p₀ : P.fullsubcategory ⟶ prestableCurveStack n S)
  (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P)

/-- The map to `Y` carried by a marked map `u`, read on the total space of the family which the
small model of the forgetful morphism attaches to `u`. -/
def smallCurveMap {s : LocallyDiscrete (Over S)ᵒᵖ} (u : P.fullsubcategory.obj s) :
    (MarkedCurveSections.familyOf (T := s.as.unop.left)
      ((p₀.app s).toFunctor.obj u)).space.left.obj ⟶ yoneda.obj Y :=
  (((mp.hom.as.app s).toNatTrans.app u).hom.iso.hom).1.left.hom ≫
    yoneda.map (u.obj.of.obj.map ≫ pullback.fst sY s.as.unop.hom)

theorem smallCurveMap_def {s : LocallyDiscrete (Over S)ᵒᵖ} (u : P.fullsubcategory.obj s) :
    smallCurveMap P p₀ mp u =
      (((mp.hom.as.app s).toNatTrans.app u).hom.iso.hom).1.left.hom ≫
        yoneda.map (u.obj.of.obj.map ≫ pullback.fst sY s.as.unop.hom) := by
  unfold smallCurveMap
  rfl

/-- The map carried by a marked map is compatible with morphisms of marked maps. -/
theorem familyHom_comp_smallCurveMap {s : LocallyDiscrete (Over S)ᵒᵖ}
    {u u' : P.fullsubcategory.obj s} (α : u ⟶ u') :
    (MarkedCurveSections.familyHom (T := s.as.unop.left)
      ((p₀.app s).toFunctor.map α)).left.hom ≫ smallCurveMap P p₀ mp u' =
      smallCurveMap P p₀ mp u := by
  have h := (mp.hom.as.app s).toNatTrans.naturality (ULift.up α)
  have h1 : (MarkedCurveSections.familyHom (T := s.as.unop.left)
        ((p₀.app s).toFunctor.map α)).left.hom ≫
      (((mp.hom.as.app s).toNatTrans.app u').hom.iso.hom).1.left.hom =
      (((mp.hom.as.app s).toNatTrans.app u).hom.iso.hom).1.left.hom ≫
        yoneda.map α.hom.iso.hom.hom.curve.hom :=
    congrArg (fun φ => φ.hom.iso.hom.1.left.hom) h
  have h2 : α.hom.iso.hom.hom.curve.hom ≫ u'.obj.of.obj.map = u.obj.of.obj.map :=
    α.hom.iso.hom.hom.hom_comp_map
  rw [smallCurveMap_def, smallCurveMap_def]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  exact (yoneda.map_comp _ _).symm.trans
    (congrArg yoneda.map ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h2)))

/-- The naturality square of the forgetful morphism in the large families category, read through
the small model, is the naturality square of the small model. -/
theorem lift_comp_naturality_app {s s' : LocallyDiscrete (Over S)ᵒᵖ} (f : s ⟶ s')
    (u : P.fullsubcategory.obj s) :
    ((liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S).naturality f).hom.toNatTrans.app
        u =
      (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
        ((Over.forget S).op.toPseudofunctor.obj s'))).map
        ((p₀.naturality f).hom.toNatTrans.app u) := by
  have h := congrArg (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
    ((Over.forget S).op.toPseudofunctor.obj s'))).map (liftStrongTrans_naturality_hom_down p₀ f u)
  refine Eq.trans ?_ h
  refine (Pseudofunctor.StrongTrans.comp_naturality_hom_app (liftStrongTrans.{1} p₀)
    (markedCurveStackLiftToFamilies n S) f u).trans ?_
  exact Category.comp_id _

/-- The curve map of a pulled-back marked map, on total spaces: the comparison of the forgetful
morphism at the restriction of `u`, followed by the first projection, is the restriction of the
comparison at `u`. -/
theorem forgetful_comparison_pull {s s' : LocallyDiscrete (Over S)ᵒᵖ} (f : s ⟶ s')
    (u : P.fullsubcategory.obj s) :
    (((mp.hom.as.app s').toNatTrans.app
        ((P.fullsubcategory.map f).toFunctor.obj u)).hom.iso.hom).1.left.hom ≫
      yoneda.map (pullback.fst u.obj.of.obj.curve.toBase f.as.unop.left) =
      (MarkedCurveSections.familyHom (T := s'.as.unop.left)
        ((p₀.naturality f).hom.toNatTrans.app u)).left.hom ≫
        pullback.fst (MarkedCurveSections.familyOf (T := s.as.unop.left)
          ((p₀.app s).toFunctor.obj u)).space.hom.hom (yoneda.map f.as.unop.left) ≫
        (((mp.hom.as.app s).toNatTrans.app u).hom.iso.hom).1.left.hom := by
  have h := congrArg (fun m => m.toNatTrans.app u) (mp.hom.as.naturality f)
  have h' : (mp.hom.as.app s').toNatTrans.app ((P.fullsubcategory.map f).toFunctor.obj u) ≫
      ((forgetfulMorphismOn P).naturality f).hom.toNatTrans.app u =
      ((liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S).naturality
        f).hom.toNatTrans.app u ≫
      (((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)).map
        f).toFunctor.map ((mp.hom.as.app s).toNatTrans.app u) := h
  rw [lift_comp_naturality_app] at h'
  have h1 : (((mp.hom.as.app s').toNatTrans.app
        ((P.fullsubcategory.map f).toFunctor.obj u)).hom.iso.hom).1.left.hom ≫
      (PreservesPullback.iso yoneda u.obj.of.obj.curve.toBase f.as.unop.left).hom =
      (MarkedCurveSections.familyHom (T := s'.as.unop.left)
        ((p₀.naturality f).hom.toNatTrans.app u)).left.hom ≫
      pullback.map (MarkedCurveSections.familyOf (T := s.as.unop.left)
          ((p₀.app s).toFunctor.obj u)).space.hom.hom (yoneda.map f.as.unop.left)
        (yoneda.map u.obj.of.obj.curve.toBase) (yoneda.map f.as.unop.left)
        (((mp.hom.as.app s).toNatTrans.app u).hom.iso.hom).1.left.hom (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans
          (congrArg (·.hom) (Over.w (((mp.hom.as.app s).toNatTrans.app u).hom.iso.hom).1)).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) :=
    congrArg (fun φ => φ.hom.iso.hom.1.left.hom) h'
  have h2 := congrArg (· ≫ pullback.fst (yoneda.map u.obj.of.obj.curve.toBase)
    (yoneda.map f.as.unop.left)) h1
  refine Eq.trans ?_ (h2.trans ?_)
  · exact ((Category.assoc _ _ _).trans
      (congrArg (fun m => (((mp.hom.as.app s').toNatTrans.app
        ((P.fullsubcategory.map f).toFunctor.obj u)).hom.iso.hom).1.left.hom ≫ m)
        (PreservesPullback.iso_hom_fst yoneda u.obj.of.obj.curve.toBase
          f.as.unop.left))).symm
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))

/-- The map of the restriction of a marked map along `f`, followed by the projection to the
target. -/
theorem restrict_map_fst {s s' : LocallyDiscrete (Over S)ᵒᵖ} (f : s ⟶ s')
    (u : P.fullsubcategory.obj s) :
    ((P.fullsubcategory.map f).toFunctor.obj u).obj.of.obj.map ≫
        pullback.fst sY s'.as.unop.hom =
      pullback.fst u.obj.of.obj.curve.toBase f.as.unop.left ≫
        u.obj.of.obj.map ≫ pullback.fst sY s.as.unop.hom := by
  have h : ((P.fullsubcategory.map f).toFunctor.obj u).obj.of.obj.map =
      ((u.obj.of.obj.pullback f.as.unop.left).postcomp
        (pullback.map (pullback.snd sY s.as.unop.hom) f.as.unop.left sY s'.as.unop.hom
          (pullback.fst sY s.as.unop.hom) (𝟙 _) s.as.unop.hom
          (by simp [pullback.condition]) (by simp))
        (by simp)).map := rfl
  refine (congrArg (· ≫ pullback.fst sY s'.as.unop.hom) h).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((u.obj.of.obj.pullback f.as.unop.left).map ≫ ·)
    (pullback.lift_fst _ _ _)).trans ?_
  exact PrestableMap.pullback_map_fst_assoc _ _ _

/-- The map carried by the restriction of a marked map along `f` is the restriction of the map it
carries. -/
theorem smallCurveMap_map {s s' : LocallyDiscrete (Over S)ᵒᵖ} (f : s ⟶ s')
    (u : P.fullsubcategory.obj s) :
    smallCurveMap P p₀ mp ((P.fullsubcategory.map f).toFunctor.obj u) =
      (MarkedCurveSections.familyHom (T := s'.as.unop.left)
        ((p₀.naturality f).hom.toNatTrans.app u)).left.hom ≫
        pullback.fst (MarkedCurveSections.familyOf (T := s.as.unop.left)
          ((p₀.app s).toFunctor.obj u)).space.hom.hom (yoneda.map f.as.unop.left) ≫
        smallCurveMap P p₀ mp u := by
  rw [smallCurveMap_def, smallCurveMap_def]
  refine (congrArg (fun m => _ ≫ yoneda.map m) (restrict_map_fst P f u)).trans ?_
  refine (congrArg (_ ≫ ·) (yoneda.map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (forgetful_comparison_pull P p₀ mp f u)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

end HodgeAtoms.Stack
