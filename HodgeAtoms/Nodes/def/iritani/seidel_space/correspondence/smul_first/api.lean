module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfect
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.classes_smul

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- A polynomial in the torus parameters factors out of the first section insertion,
even when finiteness of the set of section classes is unknown. -/
theorem SeidelVariety.sectionCorrelator_smul_first {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (sec : EquivariantNumericalCurveGroup Y.over)
    (v : List (torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over))))
    (x : torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over)))
    (f : MvPolynomial Bool ℂ) :
    letI := seidelSpaceAction_continuousSMul k (ComplexPoint Y.over)
    E.sectionCorrelator sec ((torusBorelParameterHom Bool
      (SeidelSpace k (ComplexPoint Y.over)) f).val * x :: v) =
      f * E.sectionCorrelator sec (x :: v) := by
  classical
  let := seidelSpaceAction_continuousSMul k (ComplexPoint Y.over)
  let := E.action
  let := E.pointsAction
  let := E.pointsAction_continuousSMul
  unfold SeidelVariety.sectionCorrelator
  rw [mul_finsum]
  apply finsum_congr
  intro ε
  by_cases h : E.IsSectionClass ε sec
  · rw [ite_eq_left h, ite_eq_left h]
    let X := torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over))
    let u (z : X) (i : Fin (v.length + 1)) := E.classes ((z :: v).get i)
    let y := (torusBorelParameterHom Bool (SeidelSpace k (ComplexPoint Y.over)) f).val * x
    change torusGromovWitten E.variety E.isLoopTorusAction (v.length + 1) ε (u y) =
      f * torusGromovWitten E.variety E.isLoopTorusAction (v.length + 1) ε (u x)
    rw [← torusGromovWitten_smul _ _ _ _ _ 0 f]
    apply congrArg (torusGromovWitten E.variety E.isLoopTorusAction _ ε)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Function.update_self]
      exact E.classes_smul f x
    · rw [Function.update_of_ne (Fin.succ_ne_zero j)]
      rfl
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

end HodgeAtoms
