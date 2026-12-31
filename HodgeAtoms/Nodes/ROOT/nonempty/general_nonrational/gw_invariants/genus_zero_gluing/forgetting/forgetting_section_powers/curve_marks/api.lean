module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

/-- A single stabilization contraction acts on points by the family's contraction
and intertwines every surviving marking with its stabilized section. -/
theorem actualStabilizationStableRange_curveAndMarks
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let B := Over (Spec (.of ℂ))
    let U := (universalCurveEvaluationsAndForgetting Y n β).1
    let U' := (universalCurveEvaluationsAndForgetting Y (n + 1) β).1
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    ∃ (ρ : U'.1 ⟶ U.1)
      (θρ : ρ ≫ U.2 ≅ U'.2 ≫ liftStrongTrans.{1} d.1),
      (∀ j : Fin n, Nonempty (universalSections Y (n + 1) β j.succ ≫ ρ ≅
        liftStrongTrans.{1} d.1 ≫ universalSections Y n β j)) ∧
      ∀ (T : B) (x : U'.1.obj ⟨op T⟩),
        let y := (ρ.app ⟨op T⟩).toFunctor.obj x
        let secX : T.left ⟶ x.fst.obj.of.obj.curve.total :=
          yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
        let secY : T.left ⟶ y.fst.obj.of.obj.curve.total :=
          yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
        let θρCurve : y.fst.obj.of.obj.curve.total ⟶
            ((d.1.app ⟨op T⟩).toFunctor.obj x.fst).obj.of.obj.curve.total :=
          ((θρ.hom.as.app ⟨op T⟩).toNatTrans.app x).down.hom.iso.hom.hom.curve.hom
        secY ≫ θρCurve = secX ≫ d.2.2.2 T x.fst := by
  intro B U U'
  have spec := (actualStabilizationStableRange Y n β hStable).2.property
  generalize (actualStabilizationStableRange Y n β hStable).2.val = d at spec ⊢
  rw [actualStabilizationStableRange_spec] at spec
  unfold actualStabilizationStableRangeSpec project7Spec at spec
  obtain ⟨ρ, _, θρ, h⟩ := spec
  exact ⟨ρ, θρ, h.2.2.2.1, h.2.2.2.2.2.2.1⟩

end HodgeAtoms.Stack
