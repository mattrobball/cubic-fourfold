module

public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection_public.actualStabilizationWithSpec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.q_slice_components
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.ActualStabilizationData

/-- The familywise contraction of an actual first-mark stabilization datum lies over the base,
preserves the map to `Y`, sends the retained markings in order, and has the geometric fibre
description with the image of the first marking as distinguished section. -/
@[blueprint "HodgeAtoms.Stack.ActualStabilizationData.contraction_fiber"]
theorem contraction_fiber
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hβ : β ≠ 0} (data : ActualStabilizationData Y n β hβ) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    letI : (degreeStableMapProperty Y (n + 1 - 1) β).IsClosedUnderMapObj :=
      degreeStableMapProperty_isClosed Y n β
    let qSlice := data.val.1
    let rContraction := data.val.2.2.2
    ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y (n + 1) β).fullsubcategory.obj ⟨op S⟩),
      let F := η.obj.of.obj
      let G := ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj
      ∃ (hbase : rContraction S η ≫ G.curve.toBase = F.curve.toBase),
        rContraction S η ≫ G.map = F.map ∧
        (∀ i : Fin (n + 1 - 1),
          F.curve.marking (Fin.cast (by omega) i.succ) ≫ rContraction S η =
            G.curve.marking i) ∧
        extraMarkFiberDescription (Nat.le_add_left 1 n) F G (Iso.refl _)
          (rContraction S η) hbase
          (F.curve.marking (Fin.cast (by omega) (0 : Fin (n + 1 - 1 + 1))) ≫ rContraction S η)
          (by rw [Category.assoc, hbase, F.curve.marking_comp_toBase]) := by
  rcases data with ⟨⟨qSlice, q, e, rContraction⟩, hAct⟩
  unfold actualStabilizationWithSpec actualStabilizationStableRangeSpec project7Spec at hAct
  rcases hAct with ⟨_, _, _, hBody⟩
  have hFiber := hBody.2.2.2.2.2.2.2.2.2.2.2.2
  have finCastIrrel {a b : ℕ} (h1 h2 : a = b) (i : Fin a) :
      Fin.cast h1 i = Fin.cast h2 i := by
    subst h1
    simp
  dsimp only
  intro S η
  let F := η.obj.of.obj
  let G := ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj
  let rC := rContraction S η
  have hS := hFiber S η
  dsimp only at hS
  obtain ⟨hbase, hmap, hmark, hdesc⟩ := hS
  refine ⟨hbase, hmap, ?_, ?_⟩
  · intro i
    have hc : (n + 1 - 1 + 1) = n + 1 := by omega
    have hmi := hmark i
    rw [finCastIrrel _ hc i.succ] at hmi ⊢
    exact hmi
  · have move0 {h1 h2 : (n + 1 - 1 + 1) = n + 1}
        {hδ1 : (F.curve.marking (Fin.cast h1 (0 : Fin (n + 1 - 1 + 1))) ≫ rC) ≫
            G.curve.toBase = 𝟙 S.left}
        (h1desc : extraMarkFiberDescription (Nat.le_add_left 1 n) F G (Iso.refl _) rC hbase
          (F.curve.marking (Fin.cast h1 (0 : Fin (n + 1 - 1 + 1))) ≫ rC) hδ1)
        {hδ2 : (F.curve.marking (Fin.cast h2 (0 : Fin (n + 1 - 1 + 1))) ≫ rC) ≫
            G.curve.toBase = 𝟙 S.left} :
        extraMarkFiberDescription (Nat.le_add_left 1 n) F G (Iso.refl _) rC hbase
          (F.curve.marking (Fin.cast h2 (0 : Fin (n + 1 - 1 + 1))) ≫ rC) hδ2 := by
      let motive (j : Fin (n + 1)) : Prop :=
        ∃ hδ : (F.curve.marking j ≫ rC) ≫ G.curve.toBase = 𝟙 S.left,
          extraMarkFiberDescription (Nat.le_add_left 1 n) F G (Iso.refl _) rC hbase
            (F.curve.marking j ≫ rC) hδ
      have hAt1 : motive (Fin.cast h1 (0 : Fin (n + 1 - 1 + 1))) := ⟨hδ1, h1desc⟩
      have hidx := finCastIrrel h1 h2 (0 : Fin (n + 1 - 1 + 1))
      have hAt2 : motive (Fin.cast h2 (0 : Fin (n + 1 - 1 + 1))) := hidx ▸ hAt1
      obtain ⟨hδ1', hdesc2⟩ := hAt2
      rwa [proof_irrel hδ1' hδ2] at hdesc2
    exact move0 hdesc

/-- The curve-comparison components of an actual first-mark stabilization datum: the
coherent slice comparison, the fibre equivalence of `e`, its comparison `θe` and section
identity, the identification of `e` with the first section followed by `ρ`, and the
compatibility of `ρ` with the universal target maps. -/
@[blueprint "HodgeAtoms.Stack.ActualStabilizationData.curve_comparison_components"]
theorem curve_comparison_components
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hβ : β ≠ 0} (data : ActualStabilizationData Y n β hβ) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let B := Over (Spec (.of ℂ))
    let Mn1 := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let Un := (universalCurveEvaluationsAndForgetting Y n β).1
    let Un1 := (universalCurveEvaluationsAndForgetting Y (n + 1) β).1
    let Fn := (universalCurveEvaluationsAndForgetting Y n β).2.1
    let Fn1 := (universalCurveEvaluationsAndForgetting Y (n + 1) β).2.1
    let σn1 := (universalCurveEvaluationsAndForgetting Y (n + 1) β).2.2.1
    let qSlice := data.val.1
    let q := data.val.2.1
    let e := data.val.2.2.1
    let rContraction := data.val.2.2.2
    ∃ (ρ : Un1.1 ⟶ Un.1) (θe : e ≫ Un.2 ≅ liftStrongTrans.{1} qSlice),
      IsCoherentSliceComparison
        (degreeForgetfulMorphism_realization Y (n + 1) β)
        (degreeForgetfulMorphism_realization Y n β) qSlice q.left ∧
      (∀ S : B, (e.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
      (∀ (S : B) (η : Mn1.obj ⟨op S⟩),
        let y := (e.app ⟨op S⟩).toFunctor.obj η
        let secY : S.left ⟶ y.fst.obj.of.obj.curve.total :=
          yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
        let θeCurve : y.fst.obj.of.obj.curve.total ⟶
            ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total :=
          ((θe.hom.as.app ⟨op S⟩).toNatTrans.app η).down.hom.iso.hom.hom.curve.hom
        secY ≫ θeCurve =
          η.obj.of.obj.curve.marking (Fin.cast (by omega) (0 : Fin (n + 1 - 1 + 1))) ≫
            rContraction S η) ∧
      Nonempty (e ≅ σn1 (Fin.cast (by omega) (0 : Fin (n + 1 - 1 + 1))) ≫ ρ) ∧
      Nonempty (ρ ≫ Fn ≅ Fn1) := by
  rcases data with ⟨⟨qSlice, q, e, rContraction⟩, hAct⟩
  unfold actualStabilizationWithSpec actualStabilizationStableRangeSpec project7Spec at hAct
  rcases hAct with ⟨ρ, θe, _, hBody⟩
  obtain ⟨_, _, hCoh⟩ := hBody.1
  exact ⟨ρ, θe, hCoh, hBody.2.1, hBody.2.2.2.2.1,
    hBody.2.2.1, hBody.2.2.2.2.2.1⟩

end HodgeAtoms.Stack.ActualStabilizationData
