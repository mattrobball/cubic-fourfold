module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.q_slice_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.q_slice_coherence

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The stabilized-map slice transformation and its familywise contractions. -/
@[blueprint "first_mark_slice_contraction.q_slice_data"]
theorem firstMarkSliceQSliceData
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n) (hβn : β ≠ 0 ∨ 4 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n - 1) β
    let B := Over (Spec (.of ℂ))
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n - 1) β).fullsubcategory
    ∃ (qSlice : Mn ⟶ Mn1)
        (rContraction : ∀ (S : B) (η : Mn.obj ⟨op S⟩),
          η.obj.of.obj.curve.total ⟶
            ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total)
        (hFibers : FirstMarkSliceQSliceFibers Y β n hn
          (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction),
      FirstMarkSliceQSliceBaseChange Y β n hn
        (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction hFibers
        (fun _ _ a => Cat.Hom.toNatIso (qSlice.naturality a.op.toLoc)) := by
  obtain ⟨qComponents, rContraction, hData, c, hBaseChange⟩ :=
    firstMarkSliceComponents Y β n hn hβn
  obtain ⟨qSlice, hApp, hCell⟩ :=
    firstMarkSliceCoherence Y β n hn hβn qComponents rContraction hData c hBaseChange
  subst qComponents
  have hc := eq_of_heq hCell
  subst c
  exact ⟨qSlice, rContraction, hData, hBaseChange⟩

end HodgeAtoms.Stack
