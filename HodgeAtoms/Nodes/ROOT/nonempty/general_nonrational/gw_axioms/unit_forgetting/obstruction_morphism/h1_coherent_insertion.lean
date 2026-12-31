module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_compare_projections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_insertion_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_insertion_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_insertion_target_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_marked_projection_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_insertion_projections_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_first_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.prestable_extra_mark_api.api

public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option backward.isDefEq.respectTransparency false in
/-- The insertion comparison is an isomorphism over the selected stabilization
contraction, with the very same natural contraction on the prestable side. -/
theorem forgettingInsertionIsoOver
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let S := Spec (.of ℂ)
    let M := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    let s := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1}
      (degreeForgetfulMorphism Y n β)
      (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S) ≫
        markedCurveStackLiftToFamilies n S)
    let E := unliftStrongTrans.{1} (d.2.2.1 ≫ s)
    ∀ (i : (universalPrestableCurve.{0} n).over S ⟶ prestableCurveStack (n+1) S),
      IsPrestableExtraMarkMorphism i →
      ∀ (p : M ⟶ prestableCurveStack (n+1) S)
      (mp : liftStrongTrans.{1} p ≫ markedCurveStackLiftToFamilies (n+1) S ≅
        degreeForgetfulMorphism Y (n+1) β),
      (∀ U : (Over S)ᵒᵖ, IsGroupoid ((prestableCurveStack (n+1) S).obj ⟨U⟩)) →
    let C := (universalPrestableCurve.{0} n).over S
    let oldFamily (T : Over S) (x : C.obj ⟨op T⟩) :=
      MarkedCurveSections.familyOf x.obj
    let newFamily (T : Over S) (x : C.obj ⟨op T⟩) :=
      MarkedCurveSections.familyOf ((i.app ⟨op T⟩).toFunctor.obj x)
    ∃ r : ∀ (T : Over S) (x : C.obj ⟨op T⟩),
        (newFamily T x).space ⟶ (oldFamily T x).space,
      (∀ (T : Over S) (x y : C.obj ⟨op T⟩) (a : x ⟶ y),
        MarkedCurveSections.familyHom ((i.app ⟨op T⟩).toFunctor.map a) ≫ r T y =
          r T x ≫ MarkedCurveSections.familyHom a.hom) ∧
      (∀ (T U : Over S) (f : U ⟶ T) (x : C.obj ⟨op T⟩),
        let z := (C.map f.op.toLoc).toFunctor.obj x
        let a := (i.naturality f.op.toLoc).inv.toNatTrans.app x
        (MarkedCurveSections.familyHom a).left.hom ≫ (r U z).left.hom ≫
            pullback.fst (oldFamily T x).space.hom.hom (yoneda.map f.left) =
          pullback.fst (newFamily T x).space.hom.hom (yoneda.map f.left) ≫
            (r T x).left.hom) ∧
      ∃ (θ : d.2.2.1 ≫ (tautologicalCurve Y n β).2 ≅ liftStrongTrans.{1} d.1)
        (e : p ≅ E ≫ i), ∀ T (a : M.obj ⟨op T⟩),
        let y := (d.2.2.1.app ⟨op T⟩).toFunctor.obj a
        let l := ((θ.hom.as.app ⟨op T⟩).toNatTrans.app a).down.hom.iso.hom.hom.curve.hom
        let b := ((mp.hom.as.app ⟨op T⟩).toNatTrans.app a).hom.iso.hom.1.left.hom
        (familyHom ((e.hom.as.app ⟨op T⟩).toNatTrans.app a)).left.hom ≫
          (r T y.snd).left.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom ≫ yoneda.map l =
            b ≫ yoneda.map (d.2.2.2 T a) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  have := degreeStableMapProperty_isClosed Y (n+1-1) β
  intro S M d s E i hi p mp hB C oldFamily newFamily
  obtain ⟨r, hv, hp, hloc⟩ := hi.exists_witness
  obtain ⟨θ, hθ⟩ := forgettingFirstSectionEquation Y n β hStable
  obtain ⟨hFib, hBC⟩ := actualStabilizationStableRange_naturality Y n β hStable
  let y (T : Over S) (a : M.obj ⟨op T⟩) := (d.2.2.1.app ⟨op T⟩).toFunctor.obj a
  let G (T : Over S) (a : M.obj ⟨op T⟩) := ((d.1.app ⟨op T⟩).toFunctor.obj a).obj.of.obj.curve
  let W (T : Over S) (a : M.obj ⟨op T⟩) := yoneda.obj (G T a).total
  let q (T : Over S) (a : M.obj ⟨op T⟩) := yoneda.map (G T a).toBase
  let l (T : Over S) (a : M.obj ⟨op T⟩) :=
    ((θ.hom.as.app ⟨op T⟩).toNatTrans.app a).down.hom.iso.hom.hom.curve
  let b (T : Over S) (a : M.obj ⟨op T⟩) :=
    ((mp.hom.as.app ⟨op T⟩).toNatTrans.app a).hom.iso
  let R (T : Over S) (a : M.obj ⟨op T⟩) :=
    (b T a).hom.1.left.hom ≫ yoneda.map (d.2.2.2 T a)
  let D (T : Over S) (a : M.obj ⟨op T⟩) :=
    (r T (y T a).snd).left.hom ≫ (y T a).iso.inv.hom.iso.hom.1.left.hom ≫ yoneda.map (l T a).hom
  refine ⟨r, hv, hp, θ, forgettingComparisonIsoOfProjections p (E ≫ i) hB W q R D ?_ ?_ ?_ ?_ ?_⟩
  · intro T a
    obtain ⟨hb, _⟩ := hFib.fiber T a
    have hb' : d.2.2.2 T a ≫ (G T a).toBase = a.obj.of.obj.curve.toBase := hb
    dsimp only [R, q]
    rw [Category.assoc, ← yoneda.map_comp, hb']
    exact congrArg InducedCategory.Hom.hom (b T a).hom.1.w
  · intro T a
    have hl : (l T a).hom ≫ (G T a).toBase = (y T a).fst.obj.of.obj.curve.toBase :=
      (l T a).hom_comp_toBase
    dsimp only [D, q]
    rw [Category.assoc, Category.assoc, ← yoneda.map_comp, hl]
    have he := congrArg InducedCategory.Hom.hom (y T a).iso.inv.hom.iso.hom.1.w
    rw [show (y T a).iso.inv.hom.iso.hom.1.left.hom ≫
        yoneda.map (y T a).fst.obj.of.obj.curve.toBase =
        (familyOf (y T a).snd.obj).space.hom.hom from he]
    exact congrArg InducedCategory.Hom.hom (r T (y T a).snd).w
  · intro T a
    have : IsGroupoid (Family (n+1) ((Over.forget S).obj (unop (op T)))) := hB (op T)
    have h := forgettingInsertionPoint Y n β hStable i θ T a (r T (y T a).snd)
      (hθ T a) (hloc T (y T a).snd).2.2
    exact forgettingFamilyHomTransport (b T a) _ _ h
  · intro T a a' φ
    let w := ((d.1.app ⟨op T⟩).toFunctor.map φ).hom.iso.hom.hom.curve.hom
    refine ⟨yoneda.map w, ?_, forgettingInsertionProjectionsVertical Y n β hStable i p mp θ
      T (r T) (hv T) a a' φ (hFib.naturality T φ)⟩
    dsimp only [w]
    infer_instance
  · intro T U f a a'
    let w := ((d.1.naturality f.op.toLoc).hom.toNatTrans.app a).hom.iso.hom.hom.curve
    let t := w.hom ≫ pullback.fst (G T a).toBase f.left
    refine ⟨yoneda.map t, ?_, ?_, ?_⟩
    · have h : IsPullback w.hom (G U a').toBase (pullback.snd (G T a).toBase f.left) (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact w.hom_comp_toBase⟩
      have hh := h.paste_horiz (IsPullback.of_hasPullback (G T a).toBase f.left)
      rw [Category.id_comp] at hh
      exact hh.map yoneda
    · have h := forgettingMarkedProjectionPullback Y (n+1) β p mp T U f a
      have hf := (hBC.compatible_iff T U f (Cat.Hom.toNatIso (d.1.naturality f.op.toLoc))).2 rfl a
      have he := congrArg (· ≫ pullback.fst (G T a).toBase f.left) hf
      simp only [Category.assoc] at he
      dsimp only [pullback.map] at he
      rw [pullback.lift_fst] at he
      dsimp only [R]
      rw [← Category.assoc _ _ (yoneda.map (d.2.2.2 T a)), ← Category.assoc, h,
        Category.assoc, Category.assoc, ← yoneda.map_comp, ← yoneda.map_comp]
      exact congrArg (fun u => (b U a').hom.1.left.hom ≫ yoneda.map u) he.symm
    · have h := forgettingInsertionRestriction E i r hv hp T U f a
      have he := forgettingInsertionTargetPullback Y n β hStable θ f.op.toLoc a
      dsimp only [D]
      have hcomp := congrArg (fun u => u ≫ (y T a).iso.inv.hom.iso.hom.1.left.hom ≫ yoneda.map (l T a).hom) h
      simp only [Category.assoc] at hcomp
      refine hcomp.trans ?_
      simp only [Category.assoc]
      have hn : (E.naturality f.op.toLoc).hom.toNatTrans.app a =
          ((d.2.2.1.naturality f.op.toLoc).hom.toNatTrans.app a).snd.down := by
        dsimp only [E]
        rw [unliftStrongTrans_naturality_hom_app, Pseudofunctor.StrongTrans.comp_naturality_hom_app]
        have hs : (s.naturality f.op.toLoc).hom.toNatTrans.app (y T a) = 𝟙 _ := rfl
        erw [hs, Category.comp_id]
        rfl
      rw [hn]
      exact congrArg (fun u => (r U (y U a').snd).left.hom ≫ u) he

set_option backward.isDefEq.respectTransparency false in
/-- Inserting the extra section recovers the new marked curve presentation. -/
theorem forgettingCoherentInsertion
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let S := Spec (.of ℂ)
    let M := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    let s := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1}
      (degreeForgetfulMorphism Y n β)
      (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S) ≫
        markedCurveStackLiftToFamilies n S)
    let E := unliftStrongTrans.{1} (d.2.2.1 ≫ s)
    ∀ (i : (universalPrestableCurve.{0} n).over S ⟶ prestableCurveStack (n+1) S),
      IsPrestableExtraMarkMorphism i →
      ∀ (p : M ⟶ prestableCurveStack (n+1) S)
      (_mp : liftStrongTrans.{1} p ≫ markedCurveStackLiftToFamilies (n+1) S ≅
        degreeForgetfulMorphism Y (n+1) β),
      (∀ U : (Over S)ᵒᵖ, IsGroupoid ((prestableCurveStack (n+1) S).obj ⟨U⟩)) →
      Nonempty (E ≫ i ≅ p) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro S M d s E i hi p mp hB
  obtain ⟨_, _, _, _, e, _⟩ := forgettingInsertionIsoOver Y n β hStable i hi p mp hB
  exact ⟨e.symm⟩

end HodgeAtoms.Stack
