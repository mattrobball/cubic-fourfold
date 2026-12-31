module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection

public section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The chosen stable-range first-marking stabilization supplies, for its selected slice
transformation, Deligne–Mumford morphism and universal-curve comparison, an identification
`eFirst ≫ π ≅ liftStrongTrans qSlice` and a coherent slice comparison of `qSlice` with the
underlying morphism `q.left`. -/
theorem actualStabilizationStableRange_theta_and_coherent
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    ∀ (qSlice : Mn1 ⟶ Mn)
      (q : StackOver.Hom (stableMapDMRealization Y (n + 1) β) (stableMapDMRealization Y n β))
      (eFirst : Mn1.comp catULift.{1} ⟶
        (universalCurveEvaluationsAndForgetting Y n β).1.1),
      d.1 = qSlice → d.2.1 = q → d.2.2.1 = eFirst →
      ∃ (θe : eFirst ≫ (tautologicalCurve Y n β).2 ≅ liftStrongTrans.{1} qSlice),
        IsCoherentSliceComparison
          (degreeForgetfulMorphism_realization Y (n + 1) β)
          (degreeForgetfulMorphism_realization Y n β) qSlice q.left := by
  intro Mn Mn1 chosen qSlice q eFirst h1 h2 h3
  dsimp only [chosen] at h1 h2 h3
  have spec := (actualStabilizationStableRange Y n β hStable).2.property
  generalize (actualStabilizationStableRange Y n β hStable).2.val = d at spec h1 h2 h3
  rw [actualStabilizationStableRange_spec] at spec
  unfold actualStabilizationStableRangeSpec project7Spec at spec
  obtain ⟨ρ, θe, θρ, hbody⟩ := spec
  obtain ⟨⟨_, _, hCohQ⟩, _⟩ := hbody
  subst h1
  subst h2
  subst h3
  exact ⟨θe, hCohQ⟩

end HodgeAtoms.Stack
