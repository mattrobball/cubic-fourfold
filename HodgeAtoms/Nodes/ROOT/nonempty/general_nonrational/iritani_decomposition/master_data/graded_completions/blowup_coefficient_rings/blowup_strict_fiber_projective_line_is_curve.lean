module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Curves.Smooth
import HodgeAtoms.Nodes.change.«637e5ab88e773c5239aff8df».projective_space_to_spec_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Lie.Basic
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.ModelTheory.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.BlowupCoefficientRings

/-- Projective space with two homogeneous coordinates over a field is a curve over that field. -/
@[blueprint "blowup_strict_fiber_projective_line_is_curve"]
theorem blowupStrictFiberProjectiveLineIsCurve {K : Type} [Field K] :
    let S := Spec (.of K)
    let P := ProjectiveSpace (Fin 2) S
    letI : P.Over S := ⟨ProjectiveSpace.toBase (Fin 2) S⟩
    P.IsCurveOver K := by
  intro S P
  letI : P.Over S := ⟨ProjectiveSpace.toBase (Fin 2) S⟩
  have hI : IsIntegral P :=
    HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral K 1
  have hp' : IsProper (P ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S))
  letI : SmoothOfRelativeDimension 1 (P ↘ Spec (.of K)) := by
    letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ)) :=
      MvPolynomial.gradedAlgebra
    change SmoothOfRelativeDimension 1
      (pullback.fst (terminal.from S)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))
    letI hproj : SmoothOfRelativeDimension 1
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))) := by
      have hterminal : IsTerminal (Spec (.of (ULift.{0} ℤ))) := specULiftZIsTerminal
      letI : IsIso (terminal.from (Spec (.of (ULift.{0} ℤ)))) :=
        isIso_of_isTerminal hterminal terminalIsTerminal (terminal.from _)
      letI : IsOpenImmersion (terminal.from (Spec (.of (ULift.{0} ℤ)))) :=
        IsOpenImmersion.of_isIso _
      letI hgeneric : SmoothOfRelativeDimension 1
          (AlgebraicGeometry.ProjectiveSpace.toSpec 1 (ULift.{0} ℤ)) :=
        HodgeAtoms.projectiveSpace_toSpec_smoothOfRelativeDimension 1 (ULift.{0} ℤ)
      have hcomp : SmoothOfRelativeDimension (1 + 0)
          (AlgebraicGeometry.ProjectiveSpace.toSpec 1 (ULift.{0} ℤ) ≫
            terminal.from (Spec (.of (ULift.{0} ℤ)))) := by
        infer_instance
      have heq : terminal.from
          (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))) =
          AlgebraicGeometry.ProjectiveSpace.toSpec 1 (ULift.{0} ℤ) ≫
            terminal.from (Spec (.of (ULift.{0} ℤ))) := by
        apply Subsingleton.elim
      rw [heq]
      exact hcomp
    infer_instance
  exact Scheme.IsCurveOver.of_smooth K P

end HodgeAtoms.BlowupCoefficientRings
