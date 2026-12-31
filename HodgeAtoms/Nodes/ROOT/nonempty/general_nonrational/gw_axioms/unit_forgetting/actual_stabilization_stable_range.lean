module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_core

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_natural_stabilization.api

public section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The inhabited projection specification from actual stabilization in the full stable
range. This transparent specialization supplies the stable-map types to `project7Spec`. -/
abbrev actualStabilizationStableRangeSpec
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let D := Σ' (qSlice : Mn1 ⟶ Mn)
      (_ : StackOver.Hom (stableMapDMRealization Y (n + 1) β) (stableMapDMRealization Y n β))
      (_ : Mn1.comp catULift.{1} ⟶ (universalCurveEvaluationsAndForgetting Y n β).1.1),
      ∀ (S : Over (Spec (.of ℂ))) (η : Mn1.obj ⟨op S⟩),
        η.obj.of.obj.curve.total ⟶
          ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total
    Σ' spec : D → Prop, Nonempty { d : D // spec d } :=
  project7Spec (actualStabilizationCore Y β (n + 1) (Nat.le_add_left 1 n)
    (hStable.imp_right (fun h => by omega)))

end HodgeAtoms.Stack

end

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Project the first-marking stabilization and the accompanying contraction from
one full witness, in the stable range including degree zero. -/
@[blueprint "actual_stabilization_stable_range"]
def actualStabilizationStableRange
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :=
  let projected := actualStabilizationStableRangeSpec Y n β hStable
  Sigma.mk (β := fun spec => Subtype spec) projected.1 (forgettingNaturalStabilization Y n β hStable).choose

/-- The chosen stable-range package certifies its tuple against the choice-free specification. -/
theorem actualStabilizationStableRange_spec
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    (actualStabilizationStableRange Y n β hStable).1 =
      (actualStabilizationStableRangeSpec Y n β hStable).1 := by
  rfl

/-- The contractions chosen for stabilization respect family isomorphisms
and the pullback comparison of the selected slice morphism. -/
theorem actualStabilizationStableRange_naturality
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y (n + 1 - 1) β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let d := (actualStabilizationStableRange Y n β hStable).2
    ∃ hFibers : FirstMarkSliceQSliceFibers Y β (n+1) (Nat.le_add_left 1 n)
          (fun S => (d.val.1.app ⟨op S⟩).toFunctor) d.val.2.2.2,
        FirstMarkSliceQSliceBaseChange Y β (n+1) (Nat.le_add_left 1 n)
          (fun S => (d.val.1.app ⟨op S⟩).toFunctor) d.val.2.2.2 hFibers
          (fun _ _ a => Cat.Hom.toNatIso (d.val.1.naturality a.op.toLoc)) := by
  exact (forgettingNaturalStabilization Y n β hStable).choose_spec

end HodgeAtoms.Stack
