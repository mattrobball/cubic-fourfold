module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.smul_first.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.gysin_zero_smul
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.sign_parameter
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient_smul

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The bulk section coefficient is homogeneous over the two equivariant parameters
in the zero insertion. -/
theorem seidelSectionCoefficient_smul_left {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (e : {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (odd : {a : ℕ // 0 < a} → Bool) (sec : EquivariantNumericalCurveGroup Y.over)
    (m : {a : ℕ // 0 < a} →₀ ℕ) (a₀ : SeidelFibreCohomology 0 (ComplexPoint Y.over))
    (aInf : SeidelFibreCohomology k (ComplexPoint Y.over)) (f : MvPolynomial Bool ℂ) :
    letI := seidelFibreAction 0 (ComplexPoint Y.over)
    letI := seidelFibreAction_continuousSMul 0 (ComplexPoint Y.over)
    seidelSectionCoefficient E e odd sec m
      ((torusBorelParameterHom Bool (ComplexPoint Y.over) f).val * a₀) aInf =
      f * seidelSectionCoefficient E e odd sec m a₀ aInf := by
  let := seidelFibreAction 0 (ComplexPoint Y.over)
  let := seidelFibreAction_continuousSMul 0 (ComplexPoint Y.over)
  let := seidelSpaceAction_continuousSMul k (ComplexPoint Y.over)
  have compat (q : ℚ) (p : MvPolynomial Bool ℂ) :
      q • p = (algebraMap ℚ (MvPolynomial Bool ℂ) q) • p := Algebra.smul_def q p
  have hit (n : ℕ) :
      (torusBorelSign Bool (ComplexPoint Y.over))^[n]
        ((torusBorelParameterHom Bool (ComplexPoint Y.over) f).val * a₀) =
      (torusBorelParameterHom Bool (ComplexPoint Y.over) f).val *
        (torusBorelSign Bool (ComplexPoint Y.over))^[n] a₀ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, torusBorelSign_parameter_mul,
        Function.iterate_succ_apply']
  unfold seidelSectionCoefficient
  rw [← smul_eq_mul f, ← descendantBulkCoefficient_smul_of_commute compat]
  apply congrArg (descendantBulkCoefficient odd m)
  funext word
  rw [hit, seidelGysinZero_smul, smul_eq_mul f]
  exact E.sectionCorrelator_smul_first sec _ _ f

end HodgeAtoms
