module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.q_slice_components
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A comparison over the specified slice map carries its markings and target map,
and on every test section is given by the assigned family contraction. -/
structure FirstMarkSliceCurveComparisonData
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n)
    [h1 : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    [h2 : (degreeStableMapProperty Y (n - 1) β).IsClosedUnderMapObj]
    (qSlice : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (degreeStableMapProperty Y (n - 1) β).fullsubcategory)
    (rContraction : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶
        ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total)
    (ρ : (universalCurveEvaluationsAndForgetting Y n β).1.1 ⟶
        ((universalCurveEvaluationsAndForgetting Y (n - 1) β).1).1)
    (θρ : ρ ≫ (universalCurveEvaluationsAndForgetting Y (n - 1) β).1.2 ≅
        (universalCurveEvaluationsAndForgetting Y n β).1.2 ≫ liftStrongTrans.{1} qSlice) : Prop where
  markings : ∀ i : Fin (n - 1),
    Nonempty (((universalCurveEvaluationsAndForgetting Y n β).2.2.1 (Fin.cast (by omega) i.succ)) ≫ ρ ≅
      liftStrongTrans.{1} qSlice ≫ (universalCurveEvaluationsAndForgetting Y (n - 1) β).2.2.1 i)
  target : Nonempty (ρ ≫ (universalCurveEvaluationsAndForgetting Y (n - 1) β).2.1 ≅
        (universalCurveEvaluationsAndForgetting Y n β).2.1)
  sections : ∀ (T : Over (Spec (.of ℂ)))
      (x : (universalCurveEvaluationsAndForgetting Y n β).1.1.obj ⟨op T⟩),
      let y := (ρ.app ⟨op T⟩).toFunctor.obj x
      let secX : T.left ⟶ x.fst.obj.of.obj.curve.total :=
        yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
      let secY : T.left ⟶ y.fst.obj.of.obj.curve.total :=
        yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
      let θρCurve : y.fst.obj.of.obj.curve.total ⟶
          ((qSlice.app ⟨op T⟩).toFunctor.obj x.fst).obj.of.obj.curve.total :=
        ((θρ.hom.as.app ⟨op T⟩).toNatTrans.app x).down.hom.iso.hom.hom.curve.hom
      secY ≫ θρCurve = secX ≫ rContraction T x.fst

set_option backward.isDefEq.respectTransparency false in
/-- The section of a tautological-curve object transported to the underlying stable map is
over the base, and is transported along morphisms by the first-component curve map. -/
theorem firstMarkSliceSectionTransport
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ)
    [ (degreeStableMapProperty Y n β).IsClosedUnderMapObj ] :
    ∀ (T : Over (Spec (.of ℂ)))
      (x : (universalCurveEvaluationsAndForgetting Y n β).1.1.obj ⟨op T⟩),
      yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
          x.fst.obj.of.obj.curve.toBase = 𝟙 T.left ∧
      ∀ {y : (universalCurveEvaluationsAndForgetting Y n β).1.1.obj ⟨op T⟩} (φ : x ⟶ y),
        yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
            φ.fst.down.hom.iso.hom.hom.curve.hom =
          yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom) := by
  intro T x
  refine ⟨?_, ?_⟩
  · apply yoneda.map_injective
    simp only [yoneda.map_comp, yoneda.map_preimage]
    have hid := congrArg InducedCategory.Hom.hom x.snd.val.id
    have hw := congrArg InducedCategory.Hom.hom x.iso.inv.hom.iso.hom.1.w
    rw [Category.assoc]
    rw [show x.iso.inv.hom.iso.hom.1.left.hom ≫
        yoneda.map x.fst.obj.of.obj.curve.toBase =
        (MarkedCurveSections.familyOf x.snd.obj).space.hom.hom from hw]
    exact hid
  · intro y φ
    apply yoneda.map_injective
    simp only [yoneda.map_comp, yoneda.map_preimage]
    let qT := ((degreeForgetfulMorphism Y n β).app ⟨op T⟩).toFunctor
    let piT := ((Pseudofunctor.StrongTrans.vcomp
      (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))))
      (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))).app ⟨op T⟩).toFunctor
    have hw := φ.w'
    have hq : (qT.map φ.fst).hom.iso.hom.1.left.hom =
        yoneda.map φ.fst.down.hom.iso.hom.hom.curve.hom := rfl
    have hL : ((piT.map φ.snd ≫ y.iso.inv).hom.iso.hom).1.left.hom =
        (piT.map φ.snd).hom.iso.hom.1.left.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom := by
      have hc : ((piT.map φ.snd ≫ y.iso.inv).hom.iso.hom).1.left.hom =
          ((piT.map φ.snd).hom.iso.hom ≫ y.iso.inv.hom.iso.hom).1.left.hom := rfl
      rw [hc, MarkedCurveFamily.comp_left_hom]
    have hR : ((x.iso.inv ≫ qT.map φ.fst).hom.iso.hom).1.left.hom =
        x.iso.inv.hom.iso.hom.1.left.hom ≫ (qT.map φ.fst).hom.iso.hom.1.left.hom := by
      have hc : ((x.iso.inv ≫ qT.map φ.fst).hom.iso.hom).1.left.hom =
          (x.iso.inv.hom.iso.hom ≫ (qT.map φ.fst).hom.iso.hom).1.left.hom := rfl
      rw [hc, MarkedCurveFamily.comp_left_hom]
    have hw' : (piT.map φ.snd).hom.iso.hom.1.left.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom =
        x.iso.inv.hom.iso.hom.1.left.hom ≫ yoneda.map φ.fst.down.hom.iso.hom.hom.curve.hom := by
      rw [← hL, ← hq, ← hR, hw]
    have hval := φ.snd.down.map_val
    have hsecAlg : y.snd.val.section_ =
        x.snd.val.section_ ≫
          (MarkedCurveSections.familyHom φ.snd.down.hom).left :=
      congrArg SplitEpi.section_ hval.symm
    have hsec0 :
        y.snd.val.section_.hom =
          x.snd.val.section_.hom ≫
            (MarkedCurveSections.familyHom φ.snd.down.hom).left.hom := by
      rw [hsecAlg, CategoryTheory.InducedCategory.comp_hom]
    have hsec : y.snd.val.section_.hom =
        x.snd.val.section_.hom ≫ (MarkedCurveSections.familyHom φ.snd.down.hom).left.hom := hsec0
    have hfam : (MarkedCurveSections.familyHom φ.snd.down.hom).left.hom =
        (piT.map φ.snd).hom.iso.hom.1.left.hom := rfl
    rw [hsec, hfam]
    conv_rhs => rw [Category.assoc, hw']
    rw [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Base-change compatibility of the transported section defining the second component:
transporting the section s' composed with the contraction along the composite family
comparison gives the pulled-back section. -/
private theorem firstMarkSliceSndSectionEq
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n)
    [ (degreeStableMapProperty Y n β).IsClosedUnderMapObj ]
    [ (degreeStableMapProperty Y (n - 1) β).IsClosedUnderMapObj ]
    (qSlice : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (degreeStableMapProperty Y (n - 1) β).fullsubcategory)
    (rContraction : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶
        ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total)
    (hFibers : FirstMarkSliceQSliceFibers Y β n hn
      (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction)
    (hBaseChange : FirstMarkSliceQSliceBaseChange Y β n hn
      (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction hFibers
      (fun _ _ a => Cat.Hom.toNatIso (qSlice.naturality a.op.toLoc)))
    {T T' : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : T ⟶ T')
    (x : (tautologicalCurve Y n β).1.obj T) :
    ∀ (sIn : yoneda.obj T'.as.unop.left ⟶
      yoneda.obj ((qSlice.app T').toFunctor.obj
        (((tautologicalCurve Y n β).1.map f).toFunctor.obj x).fst).obj.of.obj.curve.total)
    (s2 : yoneda.obj T'.as.unop.left ⟶
      pullback (yoneda.map ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.curve.toBase)
        (yoneda.map f.as.unop.left))
    (hs1 : sIn = yoneda.map
      (yoneda.preimage ((((tautologicalCurve Y n β).1.map f).toFunctor.obj x).snd.val.section_.hom ≫
        (((tautologicalCurve Y n β).1.map f).toFunctor.obj x).iso.inv.hom.iso.hom.1.left.hom) ≫
      rContraction T'.as.unop (((tautologicalCurve Y n β).1.map f).toFunctor.obj x).fst))
    (hs2fst : s2 ≫
        pullback.fst (yoneda.map ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.curve.toBase)
          (yoneda.map f.as.unop.left) =
      yoneda.map f.as.unop.left ≫ yoneda.map
        (yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
          rContraction T.as.unop x.fst))
    (hs2snd : s2 ≫
        pullback.snd (yoneda.map ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.curve.toBase)
          (yoneda.map f.as.unop.left) = 𝟙 _),
    sIn ≫ (MarkedCurveSections.familyHom ((ShrinkHoms.functor ((markedCurveFamilies (n - 1)).obj ⟨op T'.as.unop.left⟩)).mapIso
          ((((degreeForgetfulMorphism Y (n - 1) β).app T').toFunctor.mapIso
              ((ULiftHom.up.{0, 1, 1} (C := ↑((degreeStableMapProperty Y (n - 1) β).fullsubcategory.obj T'))).mapIso
                ((Cat.Hom.toNatIso (qSlice.naturality f)).app x.fst))) ≪≫
            ((Cat.Hom.toNatIso ((degreeForgetfulMorphism Y (n - 1) β).naturality f)).app
              (((liftStrongTrans.{1} qSlice).app T).toFunctor.obj x.fst)))).hom).left.hom =
      s2 := by
    intro sIn s2 hs1 hs2fst hs2snd
    let x' := ((tautologicalCurve Y n β).1.map f).toFunctor.obj x
    set Fiso := (ShrinkHoms.functor ((markedCurveFamilies (n - 1)).obj ⟨op T'.as.unop.left⟩)).mapIso
        ((((degreeForgetfulMorphism Y (n - 1) β).app T').toFunctor.mapIso
            ((ULiftHom.up.{0, 1, 1} (C := ↑((degreeStableMapProperty Y (n - 1) β).fullsubcategory.obj T'))).mapIso
              ((Cat.Hom.toNatIso (qSlice.naturality f)).app x.fst))) ≪≫
          ((Cat.Hom.toNatIso ((degreeForgetfulMorphism Y (n - 1) β).naturality f)).app
            (((liftStrongTrans.{1} qSlice).app T).toFunctor.obj x.fst))) with hFiso
    set αc := ((Cat.Hom.toNatIso (qSlice.naturality f)).app x.fst).hom.hom.iso.hom.hom.curve.hom with hαc
    have hsection : yoneda.preimage (x'.snd.val.section_.hom ≫ x'.iso.inv.hom.iso.hom.1.left.hom) ≫
          pullback.fst x.fst.obj.of.obj.curve.toBase f.as.unop.left =
        f.as.unop.left ≫ yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) := by
      apply yoneda.map_injective
      simp only [yoneda.map_comp, yoneda.map_preimage, Category.assoc]
      let ξ := x.fst.obj.of.obj
      let q := degreeForgetfulMorphism Y n β
      let π := Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))))
        (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))
      let G := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)
      have hα : x'.iso.inv =
          (π.naturality f).hom.toNatTrans.app x.snd ≫ (G.map f).toFunctor.map x.iso.inv ≫
            (q.naturality f).inv.toNatTrans.app x.fst := by
        change ((TauCeti.Stack.twoFiberProduct.map q π f.as).obj x).iso.inv = _
        rfl
      have hπ : ((π.naturality f).hom.toNatTrans.app x.snd).hom.iso.hom.1.left.hom =
          𝟙 _ := by
        let S := Spec (.of ℂ)
        let C := universalPrestableCurve.{0} n
        let ρ := C.projectionOver S
        let ι := markedCurveStackLiftToFamilies n S
        have hρ : (ρ.naturality f).hom = 𝟙 _ := rfl
        have hLeft : (catULift.{1}.mapComp ((C.over S).map f) (ρ.app T')).inv = 𝟙 _ := rfl
        have hRight : (catULift.{1}.mapComp (ρ.app T)
            (((Over.forget S).op.toPseudofunctor.comp (markedCurveStack.{0} n)).map f)).hom =
            𝟙 _ := rfl
        have hLift : ((liftStrongTrans.{1} ρ).naturality f).hom = 𝟙 _ := by
          simp only [liftStrongTrans, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
            hρ, PrelaxFunctor.map₂_id, hLeft, hRight, Category.id_comp]
          exact Category.id_comp _
        change ((((liftStrongTrans.{1} ρ) ≫ ι).naturality f).hom.toNatTrans.app
          x.snd).hom.iso.hom.1.left.hom = _
        rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, hLift, Cat.Hom₂.id_app,
          (ι.app T').toFunctor.map_id, Category.id_comp]
        rfl
      have hq : ((q.naturality f).inv.toNatTrans.app x.fst).hom.iso.hom.1.left.hom ≫
          yoneda.map (pullback.fst ξ.curve.toBase f.as.unop.left) =
          pullback.fst (yoneda.map ξ.curve.toBase) (yoneda.map f.as.unop.left) :=
        ((Iso.inv_comp_eq (PreservesPullback.iso yoneda ξ.curve.toBase f.as.unop.left)).2
          (PreservesPullback.iso_hom_fst yoneda ξ.curve.toBase f.as.unop.left).symm)
      let η := MarkedCurveSections.familyOf (n := n) (T := T.as.unop.left) x.snd.obj
      have hsec : x'.snd.val.section_.hom ≫ pullback.fst η.space.hom.hom
          (yoneda.map f.as.unop.left) =
          yoneda.map f.as.unop.left ≫ x.snd.val.section_.hom :=
        SplitEpi.pullback_section_fst _ _
      have hpull : ((G.map f).toFunctor.map x.iso.inv).hom.iso.hom.1.left.hom ≫
          pullback.fst (yoneda.map ξ.curve.toBase) (yoneda.map f.as.unop.left) =
          pullback.fst η.space.hom.hom (yoneda.map f.as.unop.left) ≫
            x.iso.inv.hom.iso.hom.1.left.hom :=
        pullback.lift_fst _ _ _
      have hαUnderlying : x'.iso.inv.hom.iso.hom.1.left.hom =
          ((π.naturality f).hom.toNatTrans.app x.snd).hom.iso.hom.1.left.hom ≫
            ((G.map f).toFunctor.map x.iso.inv).hom.iso.hom.1.left.hom ≫
            ((q.naturality f).inv.toNatTrans.app x.fst).hom.iso.hom.1.left.hom := by
        rw [hα]
        rfl
      have hsection0 : x'.snd.val.section_.hom ≫ x'.iso.inv.hom.iso.hom.1.left.hom ≫
          yoneda.map (pullback.fst ξ.curve.toBase f.as.unop.left) =
          yoneda.map f.as.unop.left ≫ x.snd.val.section_.hom ≫
            x.iso.inv.hom.iso.hom.1.left.hom := by
        simp only [hαUnderlying, hπ, Category.id_comp, Category.assoc, hq,
          hpull, reassoc_of% hsec]
      exact hsection0
    have hαfst : rContraction T'.as.unop x'.fst ≫ αc ≫
          pullback.fst ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.curve.toBase f.as.unop.left =
        pullback.fst x.fst.obj.of.obj.curve.toBase f.as.unop.left ≫ rContraction T.as.unop x.fst := by
      have hcompat := (hBaseChange.compatible_iff T.as.unop T'.as.unop f.as.unop
        (Cat.Hom.toNatIso (qSlice.naturality f))).2 rfl x.fst
      have hcomp := congrArg (· ≫ pullback.fst
        ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.curve.toBase f.as.unop.left) hcompat
      simp only [Category.assoc] at hcomp
      dsimp only [pullback.map] at hcomp
      rw [pullback.lift_fst] at hcomp
      exact hcomp
    have hαbase : αc ≫ pullback.snd ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.curve.toBase f.as.unop.left =
          ((qSlice.app T').toFunctor.obj x'.fst).obj.of.obj.curve.toBase := by
      exact (((Cat.Hom.toNatIso (qSlice.naturality f)).app x.fst).hom.hom.iso.hom.hom.curve).hom_comp_toBase
    have hsecbase : yoneda.preimage (x'.snd.val.section_.hom ≫ x'.iso.inv.hom.iso.hom.1.left.hom) ≫
          rContraction T'.as.unop x'.fst ≫
            ((qSlice.app T').toFunctor.obj x'.fst).obj.of.obj.curve.toBase = 𝟙 T'.as.unop.left := by
      obtain ⟨hbase, -, -⟩ := hFibers.fiber T'.as.unop x'.fst
      rw [hbase]
      exact (firstMarkSliceSectionTransport Y β n T'.as.unop x').1
    have hFamFst : (MarkedCurveSections.familyHom Fiso.hom).left.hom ≫
          pullback.fst (yoneda.map ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.curve.toBase)
            (yoneda.map f.as.unop.left) =
        yoneda.map (αc ≫ pullback.fst ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.curve.toBase f.as.unop.left) := by
      have hleft : (MarkedCurveSections.familyHom Fiso.hom).left.hom =
          yoneda.map αc ≫ (PreservesPullback.iso yoneda
            ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.curve.toBase f.as.unop.left).hom := by
        simp only [hFiso, CategoryTheory.Functor.mapIso_hom, Iso.trans_hom,
          MarkedCurveSections.familyHom, shrinkHoms_inverse_map_functor_map,
          CategoryTheory.Functor.map_comp, liftStrongTrans_app]
        rfl
      rw [hleft, Category.assoc, PreservesPullback.iso_hom_fst, ← yoneda.map_comp]
    have hFamSnd : (MarkedCurveSections.familyHom Fiso.hom).left.hom ≫
          pullback.snd (yoneda.map ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.curve.toBase)
            (yoneda.map f.as.unop.left) =
        yoneda.map (αc ≫ pullback.snd ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.curve.toBase f.as.unop.left) := by
      have hleft : (MarkedCurveSections.familyHom Fiso.hom).left.hom =
          yoneda.map αc ≫ (PreservesPullback.iso yoneda
            ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.curve.toBase f.as.unop.left).hom := by
        simp only [hFiso, CategoryTheory.Functor.mapIso_hom, Iso.trans_hom,
          MarkedCurveSections.familyHom, shrinkHoms_inverse_map_functor_map,
          CategoryTheory.Functor.map_comp, liftStrongTrans_app]
        rfl
      rw [hleft, Category.assoc, PreservesPullback.iso_hom_snd, ← yoneda.map_comp]
    have keyFst : (sIn ≫ (MarkedCurveSections.familyHom Fiso.hom).left.hom) ≫
          pullback.fst (yoneda.map ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.curve.toBase)
            (yoneda.map f.as.unop.left) =
        yoneda.map f.as.unop.left ≫ yoneda.map
          (yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
            rContraction T.as.unop x.fst) := by
      rw [Category.assoc, hFamFst, hs1]
      simp only [← yoneda.map_comp]
      apply congrArg yoneda.map
      simp only [Category.assoc]
      have step1 : yoneda.preimage (x'.snd.val.section_.hom ≫
            x'.iso.inv.hom.iso.hom.1.left.hom) ≫
          rContraction T'.as.unop x'.fst ≫ αc ≫
            pullback.fst ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.curve.toBase
              f.as.unop.left =
          yoneda.preimage (x'.snd.val.section_.hom ≫
            x'.iso.inv.hom.iso.hom.1.left.hom) ≫
            pullback.fst x.fst.obj.of.obj.curve.toBase f.as.unop.left ≫
              rContraction T.as.unop x.fst := by
        rw [hαfst]
      have step2 : yoneda.preimage (x'.snd.val.section_.hom ≫
            x'.iso.inv.hom.iso.hom.1.left.hom) ≫
          pullback.fst x.fst.obj.of.obj.curve.toBase f.as.unop.left ≫
            rContraction T.as.unop x.fst =
          f.as.unop.left ≫
            yoneda.preimage (x.snd.val.section_.hom ≫
              x.iso.inv.hom.iso.hom.1.left.hom) ≫ rContraction T.as.unop x.fst := by
        conv_lhs => rw [← Category.assoc, hsection]
        rw [Category.assoc]
      exact step1.trans step2
    have keySnd : (sIn ≫ (MarkedCurveSections.familyHom Fiso.hom).left.hom) ≫
          pullback.snd (yoneda.map ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.curve.toBase)
            (yoneda.map f.as.unop.left) = 𝟙 _ := by
      rw [Category.assoc, hFamSnd, hs1]
      simp only [← yoneda.map_comp, Category.assoc]
      have step : yoneda.preimage (x'.snd.val.section_.hom ≫
            x'.iso.inv.hom.iso.hom.1.left.hom) ≫
          rContraction T'.as.unop x'.fst ≫ αc ≫
            pullback.snd ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.curve.toBase
              f.as.unop.left = 𝟙 T'.as.unop.left := by
        rw [hαbase]
        exact hsecbase
      have hmapstep : yoneda.map (yoneda.preimage (x'.snd.val.section_.hom ≫
            x'.iso.inv.hom.iso.hom.1.left.hom) ≫
          rContraction T'.as.unop x'.fst ≫ αc ≫
            pullback.snd ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.curve.toBase
              f.as.unop.left) = 𝟙 (yoneda.obj T'.as.unop.left) := by
        rw [← yoneda.map_id]
        exact congrArg yoneda.map step
      exact hmapstep
    apply pullback.hom_ext
    · exact keyFst.trans hs2fst.symm
    · exact keySnd.trans hs2snd.symm


set_option backward.isDefEq.respectTransparency false in
/-- The fibre functor of the second component of the induced universal-curve transformation:
over a fixed base, a tautological object maps to the stabilized stable map's curve with the
transported section composed with the family contraction. -/
private noncomputable def firstMarkSliceSndApp
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n)
    [ (degreeStableMapProperty Y n β).IsClosedUnderMapObj ]
    [ (degreeStableMapProperty Y (n - 1) β).IsClosedUnderMapObj ]
    (qSlice : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (degreeStableMapProperty Y (n - 1) β).fullsubcategory)
    (rContraction : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶
        ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total)
    (hFibers : FirstMarkSliceQSliceFibers Y β n hn
      (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction)
    (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) :
    (tautologicalCurve Y n β).1.obj T ⟶
      (((universalPrestableCurve.{0} (n - 1)).over (Spec (.of ℂ))).comp catULift.{1}).obj T :=
    Functor.toCatHom
    { obj := fun x =>
        ULiftHom.up.obj (Functor.elementsMk (MarkedCurveSections.sections (n - 1) T.as.unop.left)
          ((ShrinkHoms.functor ((markedCurveFamilies (n - 1)).obj ⟨op T.as.unop.left⟩)).obj
            (((degreeForgetfulMorphism Y (n - 1) β).app T).toFunctor.obj
              (ULiftHom.up.obj ((qSlice.app T).toFunctor.obj x.fst))))
          { section_ := InducedCategory.Hom.mk
              (yoneda.map (yoneda.preimage
                  (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
                rContraction T.as.unop x.fst))
            id := by
              obtain ⟨hbase, -, -⟩ := hFibers.fiber T.as.unop x.fst
              apply InducedCategory.hom_ext
              change yoneda.map (yoneda.preimage
                    (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
                  rContraction T.as.unop x.fst) ≫
                yoneda.map ((qSlice.app T).toFunctor.obj
                  x.fst).obj.of.obj.curve.toBase = 𝟙 _
              rw [← yoneda.map_comp, ← yoneda.map_id]
              apply congrArg yoneda.map
              rw [Category.assoc, hbase]
              exact (firstMarkSliceSectionTransport Y β n T.as.unop x).1 })
      map := fun {x y} φ =>
        ULiftHom.up.map ⟨(ShrinkHoms.functor.{0} ((markedCurveFamilies (n - 1)).obj ⟨op T.as.unop.left⟩)).map
          (((degreeForgetfulMorphism Y (n - 1) β).app T).toFunctor.map
            (((liftStrongTrans.{1} qSlice).app T).toFunctor.map φ.fst)), by
          apply SplitEpi.ext
          apply InducedCategory.hom_ext
          change yoneda.map (yoneda.preimage
                (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
              rContraction T.as.unop x.fst) ≫
            (MarkedCurveSections.familyHom ((ShrinkHoms.functor
              ((markedCurveFamilies (n - 1)).obj ⟨op T.as.unop.left⟩)).map
              (((degreeForgetfulMorphism Y (n - 1) β).app T).toFunctor.map
                (((liftStrongTrans.{1} qSlice).app T).toFunctor.map φ.fst)))).left.hom =
            yoneda.map (yoneda.preimage
                (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom) ≫
              rContraction T.as.unop y.fst)
          have htop : (MarkedCurveSections.familyHom ((ShrinkHoms.functor
                ((markedCurveFamilies (n - 1)).obj ⟨op T.as.unop.left⟩)).map
                (((degreeForgetfulMorphism Y (n - 1) β).app T).toFunctor.map
                  (((liftStrongTrans.{1} qSlice).app T).toFunctor.map φ.fst)))).left.hom =
              yoneda.map (((qSlice.app T).toFunctor.map φ.fst.down).hom.iso.hom.hom.curve.hom) := by
            simp only [MarkedCurveSections.familyHom, shrinkHoms_inverse_map_functor_map,
              liftStrongTrans_app, catULift_map_map]
            rfl
          rw [htop, ← yoneda.map_comp]
          apply congrArg yoneda.map
          calc yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
                rContraction T.as.unop x.fst ≫
              ((qSlice.app T).toFunctor.map φ.fst.down).hom.iso.hom.hom.curve.hom
              = yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
                (φ.fst.down.hom.iso.hom.hom.curve.hom ≫ rContraction T.as.unop y.fst) :=
              congrArg _ (hFibers.naturality T.as.unop φ.fst.down)
            _ = (yoneda.preimage
                  (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
                φ.fst.down.hom.iso.hom.hom.curve.hom) ≫ rContraction T.as.unop y.fst :=
              (Category.assoc _ _ _).symm
            _ = yoneda.preimage
                  (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom) ≫
                rContraction T.as.unop y.fst :=
              congrArg (· ≫ rContraction T.as.unop y.fst)
                ((firstMarkSliceSectionTransport Y β n T.as.unop x).2 φ)⟩
      map_id := by
        intro x
        apply ULift.ext
        apply Functor.Elements.hom_ext
        simp only [CategoricalPullback.id_fst]
        change (ShrinkHoms.functor ((markedCurveFamilies (n - 1)).obj ⟨op T.as.unop.left⟩)).map
            (((degreeForgetfulMorphism Y (n - 1) β).app T).toFunctor.map
              (((liftStrongTrans.{1} qSlice).app T).toFunctor.map (𝟙 x.fst))) = 𝟙 _
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      map_comp := by
        intro x y z φ ψ
        apply ULift.ext
        apply Functor.Elements.hom_ext
        simp only [CategoricalPullback.comp_fst, Functor.map_comp]
        change (ShrinkHoms.functor ((markedCurveFamilies (n - 1)).obj ⟨op T.as.unop.left⟩)).map
              (((degreeForgetfulMorphism Y (n - 1) β).app T).toFunctor.map
                (((liftStrongTrans.{1} qSlice).app T).toFunctor.map φ.fst)) ≫
            (ShrinkHoms.functor ((markedCurveFamilies (n - 1)).obj ⟨op T.as.unop.left⟩)).map
              (((degreeForgetfulMorphism Y (n - 1) β).app T).toFunctor.map
                (((liftStrongTrans.{1} qSlice).app T).toFunctor.map ψ.fst)) =
          (ShrinkHoms.functor ((markedCurveFamilies (n - 1)).obj ⟨op T.as.unop.left⟩)).map
              (((degreeForgetfulMorphism Y (n - 1) β).app T).toFunctor.map
                (((liftStrongTrans.{1} qSlice).app T).toFunctor.map φ.fst)) ≫
            (ShrinkHoms.functor ((markedCurveFamilies (n - 1)).obj ⟨op T.as.unop.left⟩)).map
              (((degreeForgetfulMorphism Y (n - 1) β).app T).toFunctor.map
                (((liftStrongTrans.{1} qSlice).app T).toFunctor.map ψ.fst))
        rfl }

set_option backward.isDefEq.respectTransparency false in
/-- The base-change component of the second component of the induced universal-curve
transformation: pulling a tautological object back and then applying the fibre functor
agrees, via the composite qSlice and degree-forgetful comparison, with applying the
fibre functor and then restricting the pointed curve. -/
private noncomputable def firstMarkSliceSndComponent
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n)
    [ (degreeStableMapProperty Y n β).IsClosedUnderMapObj ]
    [ (degreeStableMapProperty Y (n - 1) β).IsClosedUnderMapObj ]
    (qSlice : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (degreeStableMapProperty Y (n - 1) β).fullsubcategory)
    (rContraction : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶
        ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total)
    (hFibers : FirstMarkSliceQSliceFibers Y β n hn
      (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction)
    (hBaseChange : FirstMarkSliceQSliceBaseChange Y β n hn
      (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction hFibers
      (fun _ _ a => Cat.Hom.toNatIso (qSlice.naturality a.op.toLoc)))
    {T T' : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : T ⟶ T')
    (x : (tautologicalCurve Y n β).1.obj T) :
    ((firstMarkSliceSndApp Y β n hn qSlice rContraction hFibers T').toFunctor.obj
        (((tautologicalCurve Y n β).1.map f).toFunctor.obj x)) ≅
      ULiftHom.up.obj ((MarkedCurveSections.restrictCurve
        (Quiver.Hom.op f.as.unop.left) (n - 1)).obj
          (ULiftHom.objDown ((firstMarkSliceSndApp Y β n hn qSlice rContraction hFibers T).toFunctor.obj x))) := by
  refine ULiftHom.up.mapIso (Functor.Elements.isoMk
    ((ShrinkHoms.functor ((markedCurveFamilies (n - 1)).obj ⟨op T'.as.unop.left⟩)).mapIso
      ((((degreeForgetfulMorphism Y (n - 1) β).app T').toFunctor.mapIso
          ((ULiftHom.up.{0, 1, 1} (C := ↑((degreeStableMapProperty Y (n - 1) β).fullsubcategory.obj T'))).mapIso
            ((Cat.Hom.toNatIso (qSlice.naturality f)).app x.fst))) ≪≫
        ((Cat.Hom.toNatIso ((degreeForgetfulMorphism Y (n - 1) β).naturality f)).app
          (((liftStrongTrans.{1} qSlice).app T).toFunctor.obj x.fst)))) ?_)
  apply SplitEpi.ext
  apply InducedCategory.hom_ext
  change _ ≫ (MarkedCurveSections.familyHom _).left.hom = _
  exact firstMarkSliceSndSectionEq Y β n hn qSlice rContraction hFibers hBaseChange f x _ _
    rfl (SplitEpi.pullback_section_fst _ _) (SplitEpi.pullback _ _).id

set_option backward.isDefEq.respectTransparency false in
/-- The second component of the induced universal-curve transformation, as a strong
transformation: fibrewise firstMarkSliceSndApp, with base-change components
firstMarkSliceSndComponent. -/
private noncomputable def firstMarkSliceSndTrans
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n)
    [ (degreeStableMapProperty Y n β).IsClosedUnderMapObj ]
    [ (degreeStableMapProperty Y (n - 1) β).IsClosedUnderMapObj ]
    (qSlice : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (degreeStableMapProperty Y (n - 1) β).fullsubcategory)
    (rContraction : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶
        ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total)
    (hFibers : FirstMarkSliceQSliceFibers Y β n hn
      (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction)
    (hBaseChange : FirstMarkSliceQSliceBaseChange Y β n hn
      (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction hFibers
      (fun _ _ a => Cat.Hom.toNatIso (qSlice.naturality a.op.toLoc))) :
    (tautologicalCurve Y n β).1 ⟶
      (((universalPrestableCurve.{0} (n - 1)).over (Spec (.of ℂ))).comp catULift.{1}) where
  app T := firstMarkSliceSndApp Y β n hn qSlice rContraction hFibers T
  naturality {T T'} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => firstMarkSliceSndComponent.{1} Y β n hn qSlice rContraction hFibers hBaseChange f x)
    (by
      intro x y φ
      apply ULift.ext
      apply Functor.Elements.hom_ext
      let Sh' := ShrinkHoms.functor ((markedCurveFamilies (n - 1)).obj ⟨op T'.as.unop.left⟩)
      let Sh := ShrinkHoms.functor ((markedCurveFamilies (n - 1)).obj ⟨op T.as.unop.left⟩)
      let D' := ((degreeForgetfulMorphism Y (n - 1) β).app T').toFunctor
      let D := ((degreeForgetfulMorphism Y (n - 1) β).app T).toFunctor
      let LQ := ((liftStrongTrans.{1} qSlice).app T).toFunctor
      let cq := Cat.Hom.toNatIso (qSlice.naturality f)
      let cd := Cat.Hom.toNatIso ((degreeForgetfulMorphism Y (n - 1) β).naturality f)
      let Rf := ((markedCurveFamilies (n - 1)).map
        (Quiver.Hom.op f.as.unop.left).toLoc).toFunctor
      let A := (qSlice.app T').toFunctor.map
        (((degreeStableMapProperty Y n β).fullsubcategory.map f).toFunctor.map φ.fst.down)
      let Bq := (qSlice.app T).toFunctor.map φ.fst.down
      let C := fun z : (tautologicalCurve Y n β).1.obj T =>
        (D'.mapIso ((ULiftHom.up.{0, 1, 1} (C := ↑((degreeStableMapProperty Y (n - 1) β).fullsubcategory.obj T'))).mapIso
          (cq.app z.fst)) ≪≫ cd.app (LQ.obj z.fst)).hom
      have hq : A ≫ cq.hom.app y.fst =
          cq.hom.app x.fst ≫ ((degreeStableMapProperty Y (n - 1) β).fullsubcategory.map f).toFunctor.map Bq :=
        cq.hom.naturality φ.fst.down
      have hd : D'.map (ULiftHom.up.map
            (((degreeStableMapProperty Y (n - 1) β).fullsubcategory.map f).toFunctor.map Bq)) ≫
          cd.hom.app (LQ.obj y.fst) =
          cd.hom.app (LQ.obj x.fst) ≫ Rf.map (D.map (LQ.map φ.fst)) :=
        cd.hom.naturality (LQ.map φ.fst)
      have key : D'.map (ULiftHom.up.map A) ≫ C y = C x ≫ Rf.map (D.map (LQ.map φ.fst)) := by
        simp only [C, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
        rw [← Category.assoc, ← D'.map_comp, ← Functor.map_comp, hq, Functor.map_comp,
          D'.map_comp, Category.assoc, hd, Category.assoc]
      change Sh'.map (D'.map (ULiftHom.up.map A)) ≫ Sh'.map (C y) =
        Sh'.map (C x) ≫ Sh'.map (Rf.map ((ShrinkHoms.inverse _).map (Sh.map (D.map (LQ.map φ.fst)))))
      rw [shrinkHoms_inverse_map_functor_map, ← Functor.map_comp, ← Functor.map_comp, key]))
  naturality_naturality := by
    intro a b f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    simp
  naturality_id := by
    intro a
    apply Cat.Hom₂.ext
    ext x
    apply ULift.ext
    apply Functor.Elements.hom_ext
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app,
      Cat.rightUnitor_inv_app, Cat.Hom.isoMk_hom]
    let Fam := markedCurveFamilies.{0} (n - 1)
    let G := (Functor.toPseudofunctor (Functor.op (Over.forget (Spec (.of ℂ))))).comp Fam
    let Sh := ShrinkHoms.functor (Fam.obj ⟨op a.as.unop.left⟩)
    let D := ((degreeForgetfulMorphism Y (n - 1) β).app a).toFunctor
    let LQ := ((liftStrongTrans.{1} qSlice).app a).toFunctor
    let w := D.obj (LQ.obj x.fst)
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n - 1) β).fullsubcategory
    let MnL := Mn.comp catULift.{1}
    let Mn1L := Mn1.comp catULift.{1}
    let U1 := ULiftHom.up.{0, 1, 1} (C := ↑(Mn1.obj a))
    let qa := (qSlice.app a).toFunctor
    let cq := Cat.Hom.toNatIso (qSlice.naturality (𝟙 a))
    let cd := Cat.Hom.toNatIso ((degreeForgetfulMorphism Y (n - 1) β).naturality (𝟙 a))
    let m := (Fam.mapId ⟨op a.as.unop.left⟩).hom.toNatTrans.app w
    let C := (D.mapIso (U1.mapIso (cq.app x.fst)) ≪≫ cd.app (LQ.obj x.fst)).hom
    let ψ := ((tautologicalCurve Y n β).1.mapId a).hom.toNatTrans.app x
    have E : ∀ y : ↑(MnL.obj a),
        (D.mapIso (U1.mapIso (cq.app y)) ≪≫ cd.app (LQ.obj y)).hom ≫
            (G.mapId a).hom.toNatTrans.app (D.obj (LQ.obj y)) =
          D.map (LQ.map ((MnL.mapId a).hom.toNatTrans.app y)) := by
      intro y
      have hcq : cq.hom.app y = qa.map ((Mn.mapId a).hom.toNatTrans.app y) ≫
          (Mn1.mapId a).inv.toNatTrans.app (qa.obj y) :=
        Pseudofunctor.StrongTrans.naturality_id_hom_app qSlice a y
      have hcd : cd.hom.app (LQ.obj y) =
          D.map ((Mn1L.mapId a).hom.toNatTrans.app (LQ.obj y)) ≫
            (G.mapId a).inv.toNatTrans.app (D.obj (LQ.obj y)) :=
        Pseudofunctor.StrongTrans.naturality_id_hom_app (degreeForgetfulMorphism Y (n - 1) β) a
          (LQ.obj y)
      have hMn1L : (Mn1L.mapId a).hom.toNatTrans.app (LQ.obj y) =
          U1.map ((Mn1.mapId a).hom.toNatTrans.app (qa.obj y)) := by
        simp only [Mn1L, Pseudofunctor.comp_mapId, Iso.trans_hom, Cat.Hom₂.comp_app,
          PrelaxFunctor.map₂Iso_hom, catULift_map₂_app]
        exact Category.comp_id _
      have hMnL : (MnL.mapId a).hom.toNatTrans.app y =
          ULiftHom.up.map ((Mn.mapId a).hom.toNatTrans.app y) := by
        simp only [MnL, Pseudofunctor.comp_mapId, Iso.trans_hom, Cat.Hom₂.comp_app,
          PrelaxFunctor.map₂Iso_hom, catULift_map₂_app]
        exact Category.comp_id _
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc, hcd,
        Cat.Hom.inv_hom_id_toNatTrans_app, hMn1L, hcq, hMnL]
      erw [Category.comp_id]
      rw [← D.map_comp, ← U1.map_comp, Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
      erw [Category.comp_id]
      rfl
    have hψ : ψ.fst = (MnL.mapId a).hom.toNatTrans.app x.fst := by
      have h : ψ.fst = (MnL.mapId' (𝟙 a) rfl).hom.toNatTrans.app x.fst := rfl
      rw [Pseudofunctor.mapId'_eq_mapId] at h
      exact h
    change Sh.map C ≫ ((𝟙 _ ≫ Sh.map m) ≫ 𝟙 _) =
      Sh.map (D.map (LQ.map ψ.fst)) ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp, Category.comp_id, Category.comp_id,
      ← Functor.map_comp, hψ]
    exact congrArg Sh.map (E x.fst)
  naturality_comp := by
    intro a b c f g
    apply Cat.Hom₂.ext
    ext x
    apply ULift.ext
    apply Functor.Elements.hom_ext
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app,
      Cat.Hom.isoMk_hom]
    let Fam := markedCurveFamilies.{0} (n - 1)
    let G := (Functor.toPseudofunctor (Functor.op (Over.forget (Spec (.of ℂ))))).comp Fam
    let Shb := ShrinkHoms.functor (Fam.obj ⟨op b.as.unop.left⟩)
    let Shc := ShrinkHoms.functor (Fam.obj ⟨op c.as.unop.left⟩)
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n - 1) β).fullsubcategory
    let MnL := Mn.comp catULift.{1}
    let Mn1L := Mn1.comp catULift.{1}
    let DD := degreeForgetfulMorphism Y (n - 1) β
    let LL := liftStrongTrans.{1} qSlice
    let U1b := ULiftHom.up.{0, 1, 1} (C := ↑(Mn1.obj b))
    let U1c := ULiftHom.up.{0, 1, 1} (C := ↑(Mn1.obj c))
    let cqf := Cat.Hom.toNatIso (qSlice.naturality f)
    let cqg := Cat.Hom.toNatIso (qSlice.naturality g)
    let cqfg := Cat.Hom.toNatIso (qSlice.naturality (f ≫ g))
    let cdf := Cat.Hom.toNatIso (DD.naturality f)
    let cdg := Cat.Hom.toNatIso (DD.naturality g)
    let cdfg := Cat.Hom.toNatIso (DD.naturality (f ≫ g))
    let Cf := fun y : ↑(MnL.obj a) =>
      ((DD.app b).toFunctor.mapIso (U1b.mapIso (cqf.app y)) ≪≫
        cdf.app ((LL.app a).toFunctor.obj y)).hom
    let Cg := fun y : ↑(MnL.obj b) =>
      ((DD.app c).toFunctor.mapIso (U1c.mapIso (cqg.app y)) ≪≫
        cdg.app ((LL.app b).toFunctor.obj y)).hom
    let Cfg := fun y : ↑(MnL.obj a) =>
      ((DD.app c).toFunctor.mapIso (U1c.mapIso (cqfg.app y)) ≪≫
        cdfg.app ((LL.app a).toFunctor.obj y)).hom
    let w := (DD.app a).toFunctor.obj ((LL.app a).toFunctor.obj x.fst)
    let ψ := ((tautologicalCurve Y n β).1.mapComp f g).hom.toNatTrans.app x
    have E : ∀ y : ↑(MnL.obj a),
        Cfg y ≫ (G.mapComp f g).hom.toNatTrans.app ((DD.app a).toFunctor.obj ((LL.app a).toFunctor.obj y)) =
          (DD.app c).toFunctor.map ((LL.app c).toFunctor.map ((MnL.mapComp f g).hom.toNatTrans.app y)) ≫
            Cg ((MnL.map f).toFunctor.obj y) ≫ (G.map g).toFunctor.map (Cf y) := by
      intro y
      let qa := (qSlice.app a).toFunctor
      have hq : cqfg.hom.app y =
          (qSlice.app c).toFunctor.map ((Mn.mapComp f g).hom.toNatTrans.app y) ≫
            cqg.hom.app ((Mn.map f).toFunctor.obj y) ≫
              (Mn1.map g).toFunctor.map (cqf.hom.app y) ≫
                (Mn1.mapComp f g).inv.toNatTrans.app (qa.obj y) :=
        Pseudofunctor.StrongTrans.naturality_comp_hom_app qSlice f g y
      have hd : cdfg.hom.app ((LL.app a).toFunctor.obj y) =
          (DD.app c).toFunctor.map ((Mn1L.mapComp f g).hom.toNatTrans.app ((LL.app a).toFunctor.obj y)) ≫
            cdg.hom.app ((Mn1L.map f).toFunctor.obj ((LL.app a).toFunctor.obj y)) ≫
              (G.map g).toFunctor.map (cdf.hom.app ((LL.app a).toFunctor.obj y)) ≫
                (G.mapComp f g).inv.toNatTrans.app ((DD.app a).toFunctor.obj ((LL.app a).toFunctor.obj y)) :=
        Pseudofunctor.StrongTrans.naturality_comp_hom_app DD f g ((LL.app a).toFunctor.obj y)
      have hMn1L : (Mn1L.mapComp f g).hom.toNatTrans.app ((LL.app a).toFunctor.obj y) =
          U1c.map ((Mn1.mapComp f g).hom.toNatTrans.app (qa.obj y)) := by
        simp only [Mn1L, Pseudofunctor.comp_mapComp, Iso.trans_hom, Cat.Hom₂.comp_app,
          PrelaxFunctor.map₂Iso_hom, catULift_map₂_app, catULift_mapComp_hom_app]
        exact Category.comp_id _
      have hMnL : (MnL.mapComp f g).hom.toNatTrans.app y =
          ULiftHom.up.map ((Mn.mapComp f g).hom.toNatTrans.app y) := by
        simp only [MnL, Pseudofunctor.comp_mapComp, Iso.trans_hom, Cat.Hom₂.comp_app,
          PrelaxFunctor.map₂Iso_hom, catULift_map₂_app, catULift_mapComp_hom_app]
        exact Category.comp_id _
      have hcancel : ∀ {Z} (k : _ ⟶ Z),
          (DD.app c).toFunctor.map (U1c.map ((Mn1.mapComp f g).inv.toNatTrans.app (qa.obj y))) ≫
            (DD.app c).toFunctor.map (U1c.map ((Mn1.mapComp f g).hom.toNatTrans.app (qa.obj y))) ≫ k = k := by
        intro Z k
        rw [← Functor.map_comp_assoc, ← U1c.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app,
          U1c.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
      have hnat : ∀ {Z} (k : _ ⟶ Z),
          (DD.app c).toFunctor.map (U1c.map ((Mn1.map g).toFunctor.map (cqf.hom.app y))) ≫
              cdg.hom.app ((Mn1L.map f).toFunctor.obj ((LL.app a).toFunctor.obj y)) ≫ k =
            cdg.hom.app ((LL.app b).toFunctor.obj ((MnL.map f).toFunctor.obj y)) ≫
              (G.map g).toFunctor.map ((DD.app b).toFunctor.map (U1b.map (cqf.hom.app y))) ≫ k := by
        intro Z k
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        exact cdg.hom.naturality (U1b.map (cqf.hom.app y))
      simp only [Cfg, Cg, Cf, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc,
        hd, Cat.Hom.inv_hom_id_toNatTrans_app, hMn1L, hq, hMnL,
        Functor.map_comp]
      rw [hcancel, hnat]
      erw [Category.comp_id]
      rfl
    have hψ : ψ.fst = (MnL.mapComp f g).hom.toNatTrans.app x.fst := by
      have h : ψ.fst = (MnL.mapComp' f g (f ≫ g) rfl).hom.toNatTrans.app x.fst := rfl
      rw [Pseudofunctor.mapComp'_eq_mapComp] at h
      exact h
    change Shc.map (Cfg x.fst) ≫ ((𝟙 _ ≫ Shc.map ((G.mapComp f g).hom.toNatTrans.app w)) ≫ 𝟙 _) =
      Shc.map ((DD.app c).toFunctor.map ((LL.app c).toFunctor.map ψ.fst)) ≫ 𝟙 _ ≫
        Shc.map (Cg ((MnL.map f).toFunctor.obj x.fst)) ≫ 𝟙 _ ≫
          Shc.map ((G.map g).toFunctor.map ((ShrinkHoms.inverse (Fam.obj ⟨op b.as.unop.left⟩)).map (Shb.map (Cf x.fst)))) ≫ 𝟙 _
    rw [shrinkHoms_inverse_map_functor_map]
    simp only [Category.id_comp, Category.comp_id]
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hψ]
    exact congrArg Shc.map (E x.fst)

set_option backward.isDefEq.respectTransparency false in
/-- The compatibility of the two components of the induced universal-curve transformation:
forgetting the stabilized stable map agrees with projecting the second component, with
identity components. -/
private noncomputable def firstMarkSliceCurveCompat
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n)
    [ (degreeStableMapProperty Y n β).IsClosedUnderMapObj ]
    [ (degreeStableMapProperty Y (n - 1) β).IsClosedUnderMapObj ]
    (qSlice : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (degreeStableMapProperty Y (n - 1) β).fullsubcategory)
    (rContraction : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶
        ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total)
    (hFibers : FirstMarkSliceQSliceFibers Y β n hn
      (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction)
    (hBaseChange : FirstMarkSliceQSliceBaseChange Y β n hn
      (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction hFibers
      (fun _ _ a => Cat.Hom.toNatIso (qSlice.naturality a.op.toLoc))) :
    ((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} qSlice) ≫
        degreeForgetfulMorphism Y (n - 1) β ≅
      firstMarkSliceSndTrans Y β n hn qSlice rContraction hFibers hBaseChange ≫
        Pseudofunctor.StrongTrans.vcomp
          (liftStrongTrans.{1} ((universalPrestableCurve.{0} (n - 1)).projectionOver
            (Spec (.of ℂ))))
          (markedCurveStackLiftToFamilies (n - 1) (Spec (.of ℂ))) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun T => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro x y φ
      change ((degreeForgetfulMorphism Y (n - 1) β).app T).toFunctor.map
            (((liftStrongTrans.{1} qSlice).app T).toFunctor.map φ.fst) ≫ 𝟙 _ =
        𝟙 _ ≫ (ShrinkHoms.inverse ((markedCurveFamilies (n - 1)).obj ⟨op T.as.unop.left⟩)).map
          ((ShrinkHoms.functor.{0} ((markedCurveFamilies (n - 1)).obj ⟨op T.as.unop.left⟩)).map
          (((degreeForgetfulMorphism Y (n - 1) β).app T).toFunctor.map
            (((liftStrongTrans.{1} qSlice).app T).toFunctor.map φ.fst)))
      rw [shrinkHoms_inverse_map_functor_map, Category.comp_id, Category.id_comp])))
    (by
      intro T T' f
      apply Cat.Hom₂.ext
      ext x
      let Sh' := ShrinkHoms.functor.{0} ((markedCurveFamilies (n - 1)).obj ⟨op T'.as.unop.left⟩)
      let D' := ((degreeForgetfulMorphism Y (n - 1) β).app T').toFunctor
      let LQ := ((liftStrongTrans.{1} qSlice).app T).toFunctor
      let cq := Cat.Hom.toNatIso (qSlice.naturality f)
      let cd := Cat.Hom.toNatIso ((degreeForgetfulMorphism Y (n - 1) β).naturality f)
      let C := (D'.mapIso ((ULiftHom.up.{0, 1, 1}
          (C := ↑((degreeStableMapProperty Y (n - 1) β).fullsubcategory.obj T'))).mapIso
            (cq.app x.fst)) ≪≫ cd.app (LQ.obj x.fst)).hom
      let a := (tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} qSlice
      let b := firstMarkSliceSndTrans Y β n hn qSlice rContraction hFibers hBaseChange
      let ρ := (universalPrestableCurve.{0} (n - 1)).projectionOver (Spec (.of ℂ))
      let ι := markedCurveStackLiftToFamilies (n - 1) (Spec (.of ℂ))
      let π' := Pseudofunctor.StrongTrans.vcomp (liftStrongTrans.{1} ρ) ι
      have hLQ : ((liftStrongTrans.{1} qSlice).naturality f).hom.toNatTrans.app x.fst =
          (ULiftHom.up.{0, 1, 1}
            (C := ↑((degreeStableMapProperty Y (n - 1) β).fullsubcategory.obj T'))).map
              (cq.hom.app x.fst) := by
        rw [liftStrongTrans_naturality]
        simp only [Iso.trans_hom, Iso.symm_hom, Cat.Hom₂.comp_app, catULift_mapComp_inv_app,
          catULift_mapComp_hom_app, PrelaxFunctor.map₂Iso_hom, catULift_map₂_app]
        erw [Category.id_comp, Category.comp_id]
        rfl
      have hA : ((a ≫ degreeForgetfulMorphism Y (n - 1) β).naturality f).hom.toNatTrans.app x =
          C := by
        rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
        have ha : (a.naturality f).hom.toNatTrans.app x =
            ((liftStrongTrans.{1} qSlice).app T').toFunctor.map
              (((tautologicalCurve Y n β).2.naturality f).hom.toNatTrans.app x) ≫
            ((liftStrongTrans.{1} qSlice).naturality f).hom.toNatTrans.app x.fst :=
          Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ _ _
        have hfst : ((tautologicalCurve Y n β).2.naturality f).hom = 𝟙 _ := rfl
        rw [ha, hfst, Cat.Hom₂.id_app, CategoryTheory.Functor.map_id, Category.id_comp, hLQ]
        rfl
      have hπ : ∀ z, (π'.naturality f).hom.toNatTrans.app z = 𝟙 _ := by
        intro z
        have hρ : (ρ.naturality f).hom = 𝟙 _ := rfl
        have hLeft : (catULift.{1}.mapComp
            (((universalPrestableCurve.{0} (n - 1)).over (Spec (.of ℂ))).map f) (ρ.app T')).inv =
            𝟙 _ := rfl
        have hRight : (catULift.{1}.mapComp (ρ.app T)
            (((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
              (markedCurveStack.{0} (n - 1))).map f)).hom = 𝟙 _ := rfl
        have hLift : ((liftStrongTrans.{1} ρ).naturality f).hom = 𝟙 _ := by
          simp only [liftStrongTrans, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
            hρ, PrelaxFunctor.map₂_id, hLeft, hRight, Category.id_comp]
          exact Category.id_comp _
        change (((liftStrongTrans.{1} ρ) ≫ ι).naturality f).hom.toNatTrans.app z = _
        rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, hLift, Cat.Hom₂.id_app,
          (ι.app T').toFunctor.map_id, Category.id_comp]
        rfl
      have hB : ((b ≫ π').naturality f).hom.toNatTrans.app x = C := by
        rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, hπ]
        erw [Category.comp_id]
        change (ShrinkHoms.inverse ((markedCurveFamilies (n - 1)).obj ⟨op T'.as.unop.left⟩)).map
          (Sh'.map C) = C
        rw [shrinkHoms_inverse_map_functor_map]
      change 𝟙 _ ≫ ((b ≫ π').naturality f).hom.toNatTrans.app x =
        ((a ≫ degreeForgetfulMorphism Y (n - 1) β).naturality f).hom.toNatTrans.app x ≫
          (((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
            (markedCurveFamilies (n - 1))).map f).toFunctor.map (𝟙 _)
      rw [hA, hB, CategoryTheory.Functor.map_id]
      erw [Category.comp_id, Category.id_comp])

set_option backward.isDefEq.respectTransparency false in
/-- The induced universal-curve transformation carries the marking sections of index i + 1
to the marking sections of index i after stabilization: on each stable map, both sides give
the stabilized stable map with its curve, the extra section being the image of marking i + 1
under the contraction on one side and marking i on the other; these agree by the marking law
of the contraction. -/
private theorem firstMarkSliceCurveMarkings
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n)
    [ (degreeStableMapProperty Y n β).IsClosedUnderMapObj ]
    [ (degreeStableMapProperty Y (n - 1) β).IsClosedUnderMapObj ]
    (qSlice : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (degreeStableMapProperty Y (n - 1) β).fullsubcategory)
    (rContraction : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶
        ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total)
    (hFibers : FirstMarkSliceQSliceFibers Y β n hn
      (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction)
    (hBaseChange : FirstMarkSliceQSliceBaseChange Y β n hn
      (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction hFibers
      (fun _ _ a => Cat.Hom.toNatIso (qSlice.naturality a.op.toLoc)))
    (i : Fin (n - 1)) :
    Nonempty (universalSections Y n β (Fin.cast (by omega) i.succ) ≫
        (TauCeti.Stack.twoFiberProduct.lift _ _ _ _
          (firstMarkSliceCurveCompat Y β n hn qSlice rContraction hFibers hBaseChange) :
          (tautologicalCurve Y n β).1 ⟶ (tautologicalCurve Y (n - 1) β).1) ≅
      liftStrongTrans.{1} qSlice ≫ universalSections Y (n - 1) β i) := by
  let U := tautologicalCurve Y n β
  let U' := tautologicalCurve Y (n - 1) β
  let M := (degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}
  let M' := (degreeStableMapProperty Y (n - 1) β).fullsubcategory.comp catULift.{1}
  let q' := degreeForgetfulMorphism Y (n - 1) β
  let π' := Pseudofunctor.StrongTrans.vcomp
    (liftStrongTrans.{1} ((universalPrestableCurve.{0} (n - 1)).projectionOver (Spec (.of ℂ))))
    (markedCurveStackLiftToFamilies (n - 1) (Spec (.of ℂ)))
  let ρ : U.1 ⟶ U'.1 := TauCeti.Stack.twoFiberProduct.lift _ _ _ _
      (firstMarkSliceCurveCompat Y β n hn qSlice rContraction hFibers hBaseChange)
  let j : Fin n := Fin.cast (by omega) i.succ
  let σ := universalSections Y n β j
  let σ' := universalSections Y (n - 1) β i
  let LQ := liftStrongTrans.{1} qSlice
  let P : σ ≫ U.2 ≅ 𝟙 M := eqToIso (universalSections_comp_proj Y n β j)
  let P' : σ' ≫ U'.2 ≅ 𝟙 M' := eqToIso (universalSections_comp_proj Y (n - 1) β i)
  -- Components of the identifications of the sections followed by the projections.
  let pT : ∀ (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) (ξ : M.obj T),
      ((σ ≫ U.2).app T).toFunctor.obj ξ ≅ ((𝟙 M : M ⟶ M).app T).toFunctor.obj ξ :=
    fun T ξ =>
      { hom := (P.hom.as.app T).toNatTrans.app ξ
        inv := (P.inv.as.app T).toNatTrans.app ξ
        hom_inv_id := congrArg (fun m => (m.as.app T).toNatTrans.app ξ) P.hom_inv_id
        inv_hom_id := congrArg (fun m => (m.as.app T).toNatTrans.app ξ) P.inv_hom_id }
  let pT' : ∀ (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) (ξ : M'.obj T),
      ((σ' ≫ U'.2).app T).toFunctor.obj ξ ≅ ((𝟙 M' : M' ⟶ M').app T).toFunctor.obj ξ :=
    fun T ξ =>
      { hom := (P'.hom.as.app T).toNatTrans.app ξ
        inv := (P'.inv.as.app T).toNatTrans.app ξ
        hom_inv_id := congrArg (fun m => (m.as.app T).toNatTrans.app ξ) P'.hom_inv_id
        inv_hom_id := congrArg (fun m => (m.as.app T).toNatTrans.app ξ) P'.inv_hom_id }
  -- Arrows of the (n - 1)-pointed tautological curve are determined by their first component.
  have extU : ∀ (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) {X Z : U'.1.obj T} {f g : X ⟶ Z},
      f.fst = g.fst → f = g := by
    intro T X Z f g h
    apply CategoricalPullback.hom_ext h
    have w : X.iso.hom ≫ (π'.app T).toFunctor.map f.snd =
        X.iso.hom ≫ (π'.app T).toFunctor.map g.snd := by
      rw [← f.w, ← g.w, h]
    have h' := (cancel_epi X.iso.hom).mp w
    apply ULift.ext
    apply Functor.Elements.hom_ext
    exact (ShrinkHoms.inverse ((markedCurveFamilies.{0} (n - 1)).obj ⟨op T.as.unop.left⟩)).map_injective h'
  -- An isomorphism of first components carrying the transported sections lifts.
  let liftU : ∀ (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) (X Z : U'.1.obj T) (g : X.fst ≅ Z.fst),
      yoneda.preimage (X.snd.val.section_.hom ≫ X.iso.inv.hom.iso.hom.1.left.hom) ≫
          g.hom.down.hom.iso.hom.hom.curve.hom =
        yoneda.preimage (Z.snd.val.section_.hom ≫ Z.iso.inv.hom.iso.hom.1.left.hom) →
      (X ≅ Z) := fun T X Z g hg =>
    let m := X.iso.inv ≫ (q'.app T).toFunctor.map g.hom ≫ Z.iso.hom
    let Sh := ShrinkHoms.functor.{0} ((markedCurveFamilies.{0} (n - 1)).obj ⟨op T.as.unop.left⟩)
    CategoricalPullback.mkIso g
      (ULiftHom.up.mapIso (Functor.Elements.isoMk
        (x := (X.snd : MarkedCurveSections.Curve (n - 1) T.as.unop.left))
        (y := (Z.snd : MarkedCurveSections.Curve (n - 1) T.as.unop.left))
        (Sh.mapIso (X.iso.symm ≪≫ (q'.app T).toFunctor.mapIso g ≪≫ Z.iso)) (by
          apply SplitEpi.ext
          apply InducedCategory.hom_ext
          have hfam : (MarkedCurveSections.familyHom (Sh.map m)).left.hom =
              X.iso.inv.hom.iso.hom.1.left.hom ≫
                yoneda.map g.hom.down.hom.iso.hom.hom.curve.hom ≫
                  Z.iso.hom.hom.iso.hom.1.left.hom := by
            have h1 : (MarkedCurveSections.familyHom (Sh.map m)).left.hom =
                (m.hom.iso.hom).1.left.hom := by
              change ((ShrinkHoms.inverse ((markedCurveFamilies.{0} (n - 1)).obj
                ⟨op T.as.unop.left⟩)).map (Sh.map m)).hom.iso.hom.1.left.hom = _
              rw [shrinkHoms_inverse_map_functor_map]
            have h2 : (m.hom.iso.hom).1.left.hom =
                (X.iso.inv.hom.iso.hom ≫ ((q'.app T).toFunctor.map g.hom).hom.iso.hom ≫
                  Z.iso.hom.hom.iso.hom).1.left.hom := rfl
            rw [h1, h2, MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.comp_left_hom]
            rfl
          have hZ : Z.iso.inv.hom.iso.hom.1.left.hom ≫ Z.iso.hom.hom.iso.hom.1.left.hom = 𝟙 _ := by
            have h := congrArg (fun k => k.hom.iso.hom.1.left.hom) Z.iso.inv_hom_id
            have hc : (Z.iso.inv ≫ Z.iso.hom).hom.iso.hom.1.left.hom =
                (Z.iso.inv.hom.iso.hom ≫ Z.iso.hom.hom.iso.hom).1.left.hom := rfl
            rw [← MarkedCurveFamily.comp_left_hom, ← hc]
            exact h
          have hg' := congrArg yoneda.map hg
          simp only [yoneda.map_comp, yoneda.map_preimage] at hg'
          change X.snd.val.section_.hom ≫ (MarkedCurveSections.familyHom (Sh.map m)).left.hom =
            Z.snd.val.section_.hom
          rw [hfam, ← Category.assoc, ← Category.assoc, hg', Category.assoc, hZ]
          erw [Category.comp_id])))
      (by
        change (q'.app T).toFunctor.map g.hom ≫ Z.iso.hom =
          X.iso.hom ≫ (ShrinkHoms.inverse ((markedCurveFamilies.{0} (n - 1)).obj
            ⟨op T.as.unop.left⟩)).map (Sh.map m)
        rw [shrinkHoms_inverse_map_functor_map]
        simp only [m, Iso.hom_inv_id_assoc])
  -- The transported section of the image of a test object is its section followed by r.
  have hsecρ : ∀ (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) (x : U.1.obj T),
      yoneda.preimage (((ρ.app T).toFunctor.obj x).snd.val.section_.hom ≫
          ((ρ.app T).toFunctor.obj x).iso.inv.hom.iso.hom.1.left.hom) =
        yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
          rContraction T.as.unop x.fst := by
    intro T x
    have hsec : ((ρ.app T).toFunctor.obj x).snd.val.section_.hom =
        yoneda.map (yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
          rContraction T.as.unop x.fst) := rfl
    have hiso : ((ρ.app T).toFunctor.obj x).iso.inv.hom.iso.hom.1.left.hom = 𝟙 _ := rfl
    rw [hsec, hiso]
    erw [Category.comp_id]
    exact yoneda.preimage_map _
  let gT : ∀ (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) (ξ : M.obj T),
      ((ρ.app T).toFunctor.obj ((σ.app T).toFunctor.obj ξ)).fst ≅
        ((σ'.app T).toFunctor.obj ((LQ.app T).toFunctor.obj ξ)).fst :=
    fun T ξ => (LQ.app T).toFunctor.mapIso (pT T ξ) ≪≫
      (pT' T ((LQ.app T).toFunctor.obj ξ)).symm
  have hsecg : ∀ (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) (ξ : M.obj T),
      yoneda.preimage (((ρ.app T).toFunctor.obj ((σ.app T).toFunctor.obj ξ)).snd.val.section_.hom ≫
          ((ρ.app T).toFunctor.obj ((σ.app T).toFunctor.obj ξ)).iso.inv.hom.iso.hom.1.left.hom) ≫
          (gT T ξ).hom.down.hom.iso.hom.hom.curve.hom =
        yoneda.preimage (((σ'.app T).toFunctor.obj ((LQ.app T).toFunctor.obj ξ)).snd.val.section_.hom ≫
          ((σ'.app T).toFunctor.obj ((LQ.app T).toFunctor.obj ξ)).iso.inv.hom.iso.hom.1.left.hom) := by
    intro T ξ
    let z := (LQ.app T).toFunctor.obj ξ
    have hg : (gT T ξ).hom.down.hom.iso.hom.hom.curve.hom =
        ((qSlice.app T).toFunctor.map (pT T ξ).hom.down).hom.iso.hom.hom.curve.hom ≫
          (pT' T z).inv.down.hom.iso.hom.hom.curve.hom := rfl
    obtain ⟨-, -, hmark, -⟩ := hFibers.fiber T.as.unop ξ
    have hnat : rContraction T.as.unop ((σ.app T).toFunctor.obj ξ).fst ≫
          ((qSlice.app T).toFunctor.map (pT T ξ).hom.down).hom.iso.hom.hom.curve.hom =
        (pT T ξ).hom.down.hom.iso.hom.hom.curve.hom ≫ rContraction T.as.unop ξ :=
      hFibers.naturality T.as.unop (pT T ξ).hom.down
    have hm1 : ((σ.app T).toFunctor.obj ξ).fst.obj.of.obj.curve.marking j ≫
          (pT T ξ).hom.down.hom.iso.hom.hom.curve.hom = ξ.obj.of.obj.curve.marking j :=
      (pT T ξ).hom.down.hom.iso.hom.hom.curve.marking_comp_hom j
    have hm2 : ((qSlice.app T).toFunctor.obj ξ).obj.of.obj.curve.marking i ≫
          (pT' T z).inv.down.hom.iso.hom.hom.curve.hom =
        ((σ'.app T).toFunctor.obj z).fst.obj.of.obj.curve.marking i :=
      (pT' T z).inv.down.hom.iso.hom.hom.curve.marking_comp_hom i
    have hmk : ξ.obj.of.obj.curve.marking j ≫ rContraction T.as.unop ξ =
        ((qSlice.app T).toFunctor.obj ξ).obj.of.obj.curve.marking i := hmark i
    rw [hsecρ, universalSections_extraSection_eq_marking Y n β j T.as.unop ξ, hg]
    calc _ = ((σ.app T).toFunctor.obj ξ).fst.obj.of.obj.curve.marking j ≫
            (rContraction T.as.unop ((σ.app T).toFunctor.obj ξ).fst ≫
              ((qSlice.app T).toFunctor.map (pT T ξ).hom.down).hom.iso.hom.hom.curve.hom) ≫
            (pT' T z).inv.down.hom.iso.hom.hom.curve.hom := by
          simp only [Category.assoc]
          rfl
      _ = (((σ.app T).toFunctor.obj ξ).fst.obj.of.obj.curve.marking j ≫
            (pT T ξ).hom.down.hom.iso.hom.hom.curve.hom) ≫ rContraction T.as.unop ξ ≫
            (pT' T z).inv.down.hom.iso.hom.hom.curve.hom := by
          rw [hnat]
          simp only [Category.assoc]
      _ = (ξ.obj.of.obj.curve.marking j ≫ rContraction T.as.unop ξ) ≫
            (pT' T z).inv.down.hom.iso.hom.hom.curve.hom := by
          rw [hm1, Category.assoc]
      _ = ((σ'.app T).toFunctor.obj z).fst.obj.of.obj.curve.marking i := by
          rw [hmk, hm2]
      _ = _ := (universalSections_extraSection_eq_marking Y (n - 1) β i T.as.unop z).symm
  let compIso : ∀ (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) (ξ : M.obj T),
      (ρ.app T).toFunctor.obj ((σ.app T).toFunctor.obj ξ) ≅
        (σ'.app T).toFunctor.obj ((LQ.app T).toFunctor.obj ξ) :=
    fun T ξ => liftU T _ _ (gT T ξ) (hsecg T ξ)
  have natComp : ∀ (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) {ξ ξ' : M.obj T} (φ : ξ ⟶ ξ'),
      (ρ.app T).toFunctor.map ((σ.app T).toFunctor.map φ) ≫ (compIso T ξ').hom =
        (compIso T ξ).hom ≫ (σ'.app T).toFunctor.map ((LQ.app T).toFunctor.map φ) := by
    intro T ξ ξ' φ
    apply extU T
    let LQT := (LQ.app T).toFunctor
    have nP : ((σ.app T).toFunctor.map φ).fst ≫ (pT T ξ').hom = (pT T ξ).hom ≫ φ :=
      (P.hom.as.app T).toNatTrans.naturality φ
    have nP' : LQT.map φ ≫ (pT' T (LQT.obj ξ')).inv =
        (pT' T (LQT.obj ξ)).inv ≫ ((σ'.app T).toFunctor.map (LQT.map φ)).fst :=
      (P'.inv.as.app T).toNatTrans.naturality (LQT.map φ)
    change LQT.map ((σ.app T).toFunctor.map φ).fst ≫
        (LQT.map (pT T ξ').hom ≫ (pT' T (LQT.obj ξ')).inv) =
      (LQT.map (pT T ξ).hom ≫ (pT' T (LQT.obj ξ)).inv) ≫
        ((σ'.app T).toFunctor.map (LQT.map φ)).fst
    rw [← Category.assoc, ← Functor.map_comp, nP, Functor.map_comp, Category.assoc, nP',
      Category.assoc]
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun T => Cat.Hom.isoMk (NatIso.ofComponents (compIso T) (fun φ => natComp T φ))) ?_⟩
  intro T T' f
  apply Cat.Hom₂.ext
  ext ξ
  let LQT := (LQ.app T).toFunctor
  let LQT' := (LQ.app T').toFunctor
  let Mf := (M.map f).toFunctor
  let Mf' := (M'.map f).toFunctor
  let t := (σ.app T).toFunctor.obj ξ
  let z := LQT.obj ξ
  let ψ := (LQ.naturality f).hom.toNatTrans.app ξ
  let sn := ((σ.naturality f).hom.toNatTrans.app ξ).fst
  let sn' := ((σ'.naturality f).hom.toNatTrans.app z).fst
  have hψ : ((LQ ≫ σ').naturality f).hom.toNatTrans.app ξ =
      (σ'.app T').toFunctor.map ψ ≫ (σ'.naturality f).hom.toNatTrans.app z :=
    Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ _ _
  have hφ : ((σ ≫ ρ).naturality f).hom.toNatTrans.app ξ =
      (ρ.app T').toFunctor.map ((σ.naturality f).hom.toNatTrans.app ξ) ≫
        (ρ.naturality f).hom.toNatTrans.app t :=
    Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ _ _
  change (compIso T' (Mf.obj ξ)).hom ≫ ((LQ ≫ σ').naturality f).hom.toNatTrans.app ξ =
    ((σ ≫ ρ).naturality f).hom.toNatTrans.app ξ ≫ (U'.1.map f).toFunctor.map (compIso T ξ).hom
  rw [hψ, hφ]
  apply extU T'
  -- The first-component cell of the induced transformation is the lifted q-cell.
  have hfst : (U.2.naturality f).hom = 𝟙 _ := rfl
  have ha : ((U.2 ≫ LQ).naturality f).hom.toNatTrans.app t =
      (LQ.naturality f).hom.toNatTrans.app t.fst := by
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, hfst, Cat.Hom₂.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  change (LQT'.map (pT T' (Mf.obj ξ)).hom ≫ (pT' T' (LQT'.obj (Mf.obj ξ))).inv) ≫
      ((σ'.app T').toFunctor.map ψ).fst ≫ sn' =
    (LQT'.map sn ≫ ((U.2 ≫ LQ).naturality f).hom.toNatTrans.app t) ≫
      Mf'.map (LQT.map (pT T ξ).hom ≫ (pT' T z).inv)
  rw [ha]
  -- The modification laws of the two section identifications.
  have hσU : ((σ ≫ U.2).naturality f).hom.toNatTrans.app ξ = sn := by
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, hfst, Cat.Hom₂.id_app]
    erw [Category.comp_id]
    rfl
  have hfst' : (U'.2.naturality f).hom = 𝟙 _ := rfl
  have hσU' : ((σ' ≫ U'.2).naturality f).hom.toNatTrans.app z = sn' := by
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, hfst', Cat.Hom₂.id_app]
    erw [Category.comp_id]
    rfl
  have hid : ((𝟙 M : M ⟶ M).naturality f).hom.toNatTrans.app ξ = 𝟙 _ := by
    rw [Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom, Cat.Hom₂.comp_app,
      Cat.rightUnitor_hom_app, Cat.leftUnitor_inv_app, eqToHom_trans, eqToHom_refl]
  have hid' : ((𝟙 M' : M' ⟶ M').naturality f).hom.toNatTrans.app z = 𝟙 _ := by
    rw [Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom, Cat.Hom₂.comp_app,
      Cat.rightUnitor_hom_app, Cat.leftUnitor_inv_app, eqToHom_trans, eqToHom_refl]
  have hPm0 := congrArg (fun m => m.toNatTrans.app ξ) (P.hom.as.naturality f)
  have hP'm0 := congrArg (fun m => m.toNatTrans.app z) (P'.hom.as.naturality f)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hPm0 hP'm0
  rw [hid, hσU] at hPm0
  rw [hid', hσU'] at hP'm0
  erw [Category.comp_id] at hPm0 hP'm0
  have hPm : (pT T' (Mf.obj ξ)).hom = sn ≫ Mf.map (pT T ξ).hom := hPm0
  have hP'm : (pT' T' (Mf'.obj z)).hom = sn' ≫ Mf'.map (pT' T z).hom := hP'm0
  have hc : (pT' T' (Mf'.obj z)).inv ≫ sn' = Mf'.map (pT' T z).inv := by
    rw [Iso.inv_comp_eq, hP'm, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  have hP'n : ψ ≫ (pT' T' (Mf'.obj z)).inv =
      (pT' T' (LQT'.obj (Mf.obj ξ))).inv ≫ ((σ'.app T').toFunctor.map ψ).fst :=
    (P'.inv.as.app T').toNatTrans.naturality ψ
  have hLQn : LQT'.map (Mf.map (pT T ξ).hom) ≫ ψ =
      (LQ.naturality f).hom.toNatTrans.app t.fst ≫ Mf'.map (LQT.map (pT T ξ).hom) :=
    (LQ.naturality f).hom.toNatTrans.naturality (pT T ξ).hom
  rw [hPm, Functor.map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% hP'n, hc, reassoc_of% hLQn, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The universal-curve transformation induced by the familywise stabilizations. -/
@[blueprint "first_mark_slice_contraction.curve_comparison"]
theorem firstMarkSliceCurveComparison
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n) (hβn : β ≠ 0 ∨ 4 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n - 1) β
    let B := Over (Spec (.of ℂ))
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n - 1) β).fullsubcategory
    let Un := (universalCurveEvaluationsAndForgetting Y n β).1
    let Un1 := (universalCurveEvaluationsAndForgetting Y (n - 1) β).1
    ∀ (qSlice : Mn ⟶ Mn1)
      (rContraction : ∀ (S : B) (η : Mn.obj ⟨op S⟩),
        η.obj.of.obj.curve.total ⟶
          ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total)
      (hFibers : FirstMarkSliceQSliceFibers Y β n hn
        (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction),
      FirstMarkSliceQSliceBaseChange Y β n hn
        (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction hFibers
        (fun _ _ a => Cat.Hom.toNatIso (qSlice.naturality a.op.toLoc)) →
      ∃ (ρ : Un.1 ⟶ Un1.1)
        (θρ : ρ ≫ Un1.2 ≅ Un.2 ≫ liftStrongTrans.{1} qSlice),
        FirstMarkSliceCurveComparisonData Y β n hn qSlice rContraction ρ θρ := by
  intro B Mn Mn1 Un Un1 qSlice rContraction hFibers hBaseChange
  let _ := degreeStableMapProperty_isClosed Y n β
  let _ := degreeStableMapProperty_isClosed Y (n - 1) β
  let e := firstMarkSliceCurveCompat Y β n hn qSlice rContraction hFibers hBaseChange
  let ρ : Un.1 ⟶ Un1.1 := TauCeti.Stack.twoFiberProduct.lift _ _ _ _ e
  -- The section of the image of a test object is its section followed by the contraction.
  have hsecρ : ∀ (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) (x : Un.1.obj T),
      yoneda.preimage (((ρ.app T).toFunctor.obj x).snd.val.section_.hom ≫
          ((ρ.app T).toFunctor.obj x).iso.inv.hom.iso.hom.1.left.hom) =
        yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
          rContraction T.as.unop x.fst := by
    intro T x
    have hsec : ((ρ.app T).toFunctor.obj x).snd.val.section_.hom =
        yoneda.map (yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
          rContraction T.as.unop x.fst) := rfl
    have hiso : ((ρ.app T).toFunctor.obj x).iso.inv.hom.iso.hom.1.left.hom = 𝟙 _ := rfl
    rw [hsec, hiso]
    erw [Category.comp_id]
    exact yoneda.preimage_map _
  refine ⟨ρ, TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ e, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · exact fun i => firstMarkSliceCurveMarkings Y β n hn qSlice rContraction hFibers hBaseChange i
  · refine ⟨Pseudofunctor.StrongTrans.isoMk (fun T => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => eqToIso (by
        apply ULift.ext
        apply Discrete.ext
        obtain ⟨-, hmap, -⟩ := hFibers.fiber T.as.unop x.fst
        change yoneda.preimage (((ρ.app T).toFunctor.obj x).snd.val.section_.hom ≫
              ((ρ.app T).toFunctor.obj x).iso.inv.hom.iso.hom.1.left.hom) ≫
            ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.map ≫
              pullback.fst Y.structureMap T.as.unop.hom =
          yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
            x.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap T.as.unop.hom
        have hpt : (yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
              rContraction T.as.unop x.fst) ≫
            ((qSlice.app T).toFunctor.obj x.fst).obj.of.obj.map ≫
              pullback.fst Y.structureMap T.as.unop.hom =
            yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
              x.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap T.as.unop.hom := by
          rw [Category.assoc, reassoc_of% hmap]
        rw [hsecρ]
        exact hpt))
      (by
        intros
        apply ULift.ext
        exact Discrete.hom_eq)))
      (by
        intros
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext x
        apply ULift.ext
        exact Discrete.hom_eq)⟩
  · intro T x y secX secY θρCurve
    have hθ : θρCurve = 𝟙 _ := rfl
    have hY : secY = secX ≫ rContraction T x.fst := hsecρ ⟨op T⟩ x
    rw [hθ, hY]
    erw [Category.comp_id]

end HodgeAtoms.Stack
