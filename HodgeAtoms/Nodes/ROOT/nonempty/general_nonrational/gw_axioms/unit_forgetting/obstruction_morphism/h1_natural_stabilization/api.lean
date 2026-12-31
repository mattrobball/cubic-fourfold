module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.q_slice_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.q_slice_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.section_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.curve_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_dm_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection

public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- The projected stable-range specification admits a witness whose contraction
is natural both in isomorphisms of families and under arbitrary base change. -/
theorem forgettingNaturalStabilization
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y (n + 1 - 1) β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let projected := project7Spec (actualStabilizationCore Y β (n + 1) (Nat.le_add_left 1 n)
      (hStable.imp_right (fun h => by omega)))
    ∃ d : Subtype projected.1,
      ∃ hFibers : FirstMarkSliceQSliceFibers Y β (n+1) (Nat.le_add_left 1 n)
          (fun S => (d.val.1.app ⟨op S⟩).toFunctor) d.val.2.2.2,
        FirstMarkSliceQSliceBaseChange Y β (n+1) (Nat.le_add_left 1 n)
          (fun S => (d.val.1.app ⟨op S⟩).toFunctor) d.val.2.2.2 hFibers
          (fun _ _ a => Cat.Hom.toNatIso (d.val.1.naturality a.op.toLoc)) := by
  let := degreeStableMapProperty_isClosed Y (n + 1 - 1) β
  let := degreeStableMapProperty_isClosed Y (n + 1) β
  have hn := Nat.le_add_left 1 n
  have hβn : β ≠ 0 ∨ 4 ≤ n + 1 := hStable.imp_right (fun h => by omega)
  obtain ⟨qSlice, r, hFibers, hBaseChange⟩ := firstMarkSliceQSliceData Y β (n+1) hn hβn
  obtain ⟨ρ, θρ, hCurve⟩ :=
    firstMarkSliceCurveComparison Y β (n+1) hn hβn qSlice r hFibers hBaseChange
  obtain ⟨e, θe, hEquiv, hFirst, hSection⟩ :=
    firstMarkSliceSectionEquivalence Y β (n+1) hn hβn qSlice r hFibers hBaseChange ρ θρ hCurve
  obtain ⟨q, hTotal, hOver, hCoh, hProper, hRepFlat, hFlat, hLfp, hDim⟩ :=
    firstMarkDMComparison Y β (n+1) qSlice e θe hEquiv
  obtain ⟨μ, _⟩ := hFirst
  refine ⟨⟨⟨qSlice, q, e, r⟩, ?_⟩, hFibers, hBaseChange⟩
  exact ⟨ρ, θe, θρ, ⟨hTotal, hOver, hCoh⟩, hEquiv, ⟨μ⟩, hCurve.markings,
    hSection, hCurve.target, hCurve.sections, hProper, hRepFlat, hFlat, hLfp, hDim, hFibers.fiber⟩

end HodgeAtoms.Stack
