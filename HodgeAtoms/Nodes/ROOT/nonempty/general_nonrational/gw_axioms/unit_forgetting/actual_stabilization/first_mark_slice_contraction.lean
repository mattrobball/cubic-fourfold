module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.q_slice_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.section_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.curve_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The coherent first-mark contraction on the complex slice, with its universal curves
and geometric fiber description. -/
@[blueprint "first_mark_slice_contraction"]
theorem firstMarkSliceContraction
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n) (hβn : β ≠ 0 ∨ 4 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n - 1) β
    let B := Over (Spec (.of ℂ))
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n - 1) β).fullsubcategory
    let MnLift := Mn.comp catULift.{1}
    let Un := (universalCurveEvaluationsAndForgetting Y n β).1
    let Un1 := (universalCurveEvaluationsAndForgetting Y (n - 1) β).1
    let Fn := (universalCurveEvaluationsAndForgetting Y n β).2.1
    let Fn1 := (universalCurveEvaluationsAndForgetting Y (n - 1) β).2.1
    let σn := (universalCurveEvaluationsAndForgetting Y n β).2.2.1
    let σn1 := (universalCurveEvaluationsAndForgetting Y (n - 1) β).2.2.1
    ∃ (qSlice : Mn ⟶ Mn1)
        (e : MnLift ⟶ Un1.1)
        (ρ : Un.1 ⟶ Un1.1)
        (θe : e ≫ Un1.2 ≅ liftStrongTrans.{1} qSlice)
        (θρ : ρ ≫ Un1.2 ≅ Un.2 ≫ liftStrongTrans.{1} qSlice)
        (rContraction : ∀ (S : B) (η : Mn.obj ⟨op S⟩),
          η.obj.of.obj.curve.total ⟶
            ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total),
      (∀ S : B, (e.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
      Nonempty (e ≅ σn (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) ≫ ρ) ∧
      (∀ i : Fin (n - 1),
        Nonempty (σn (Fin.cast (by omega) i.succ) ≫ ρ ≅ liftStrongTrans.{1} qSlice ≫ σn1 i)) ∧
      (∀ (S : B) (η : Mn.obj ⟨op S⟩),
        let y := (e.app ⟨op S⟩).toFunctor.obj η
        let secY : S.left ⟶ y.fst.obj.of.obj.curve.total :=
          yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
        let θeCurve : y.fst.obj.of.obj.curve.total ⟶
            ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total :=
          ((θe.hom.as.app ⟨op S⟩).toNatTrans.app η).down.hom.iso.hom.hom.curve.hom
        secY ≫ θeCurve =
          η.obj.of.obj.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) ≫
            rContraction S η) ∧
      -- Universal stabilization contraction `ρ : C' ⟶ C` over `q` with `f' = f ∘ ρ`,
      -- whose component on every `T`-point is `rContraction`.
      Nonempty (ρ ≫ Fn1 ≅ Fn) ∧
      (∀ (T : B) (x : Un.1.obj ⟨op T⟩),
        let y := (ρ.app ⟨op T⟩).toFunctor.obj x
        let secX : T.left ⟶ x.fst.obj.of.obj.curve.total :=
          yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
        let secY : T.left ⟶ y.fst.obj.of.obj.curve.total :=
          yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
        let θρCurve : y.fst.obj.of.obj.curve.total ⟶
            ((qSlice.app ⟨op T⟩).toFunctor.obj x.fst).obj.of.obj.curve.total :=
          ((θρ.hom.as.app ⟨op T⟩).toNatTrans.app x).down.hom.iso.hom.hom.curve.hom
        secY ≫ θρCurve = secX ≫ rContraction T x.fst) ∧
      (∀ (S : B) (η : Mn.obj ⟨op S⟩),
        let ξ := (qSlice.app ⟨op S⟩).toFunctor.obj η
        let F := η.obj.of.obj
        let G := ξ.obj.of.obj
        let r := rContraction S η
        ∃ (hbase : r ≫ G.curve.toBase = F.curve.toBase),
          r ≫ G.map = F.map ∧
          (∀ i : Fin (n - 1),
            F.curve.marking (Fin.cast (by omega) i.succ) ≫ r = G.curve.marking i) ∧
          extraMarkFiberDescription hn F G (Iso.refl _) r hbase
            (F.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) ≫ r)
            (by rw [Category.assoc, hbase, F.curve.marking_comp_toBase])) := by
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y (n - 1) β
  obtain ⟨qSlice, rContraction, hFibers, hBaseChange⟩ :=
    firstMarkSliceQSliceData Y β n hn hβn
  obtain ⟨ρ, θρ, hCurve⟩ :=
    firstMarkSliceCurveComparison Y β n hn hβn qSlice rContraction hFibers hBaseChange
  obtain ⟨e, θe, hEquiv, hFirst, hSection⟩ :=
    firstMarkSliceSectionEquivalence Y β n hn hβn qSlice rContraction hFibers hBaseChange ρ θρ hCurve
  obtain ⟨μ, _⟩ := hFirst
  exact ⟨qSlice, e, ρ, θe, θρ, rContraction,
    hEquiv, ⟨μ⟩, hCurve.markings, hSection, hCurve.target, hCurve.sections, hFibers.fiber⟩

end HodgeAtoms.Stack
