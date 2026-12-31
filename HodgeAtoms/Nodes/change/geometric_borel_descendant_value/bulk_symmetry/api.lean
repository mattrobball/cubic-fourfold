module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.bulk_symmetry
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.class_zero_symmetry
import all HodgeAtoms.Nodes.change.geometric_borel_descendant_value.bulk_symmetry
import Mathlib.Algebra.Ring.Parity

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The defining equation of graded bulk symmetry of a geometric Borel descendant correlator
family. -/
theorem geometricBorelBulkSymmetry_iff
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (correlator : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelBulkSymmetry Y correlator ↔
        ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) (pre : List H)
          (x y : H) (rest : List H) (r s : ℕ),
          (∀ q, q ≠ r → x q = 0) → (∀ q, q ≠ s → y q = 0) →
          correlator d k (pre ++ x :: y :: rest) =
            ((-1 : Polynomial ℂ) ^ (r * s)) • correlator d k (pre ++ y :: x :: rest) := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro correlator
  exact Iff.rfl

/-- Graded bulk symmetry of a correlator family can be applied to any adjacent pair after an
arbitrary prefix of distinguished insertions, matching the `hsym` input of
`eval_basisWord_sorted_of_hsym`. -/
theorem geometricBorelBulkSymmetry_eval_hsym
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (correlator : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelBulkSymmetry Y correlator →
      ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) (pre pre' : List H)
        (x y : H) (post : List H) (r s : ℕ),
        (∀ q, q ≠ r → x q = 0) → (∀ q, q ≠ s → y q = 0) →
        correlator d k (pre ++ pre' ++ x :: y :: post) =
          ((-1 : Polynomial ℂ) ^ (r * s)) •
            correlator d k (pre ++ pre' ++ y :: x :: post) := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro correlator hcorr d k pre pre' x y post r s hx hy
  simpa [List.append_assoc] using
    hcorr d k (pre ++ pre') x y post r s hx hy

/-- In curve class zero, every correlator family satisfying the geometric Borel fundamental
solution inputs has graded bulk symmetry. -/
theorem geometricBorelBulkSymmetry_zero_of_inputs
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ))) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (correlator : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y pairing correlator →
      ∀ (k : ℕ) (pre : List H) (x y : H) (rest : List H) (r s : ℕ),
        (∀ q, q ≠ r → x q = 0) → (∀ q, q ≠ s → y q = 0) →
        correlator 0 k (pre ++ x :: y :: rest) =
          ((-1 : Polynomial ℂ) ^ (r * s)) •
            correlator 0 k (pre ++ y :: x :: rest) := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro pairing correlator hinputs k pre x y rest r s hx hy
  have hsign : ((-1 : Polynomial ℂ) ^ (r * s)) =
      ((-1 : Polynomial ℂ) ^ (if Odd r ∧ Odd s then 1 else 0)) := by
    by_cases h : Odd r ∧ Odd s
    · rw [if_pos h, (h.1.mul h.2).neg_one_pow, pow_one]
    · rw [if_neg h]
      have heven : Even (r * s) := by
        rw [Nat.even_mul]
        rcases Nat.even_or_odd r with hr | hr
        · exact Or.inl hr
        · have hs : ¬ Odd s := fun hs => h ⟨hr, hs⟩
          exact Or.inr (Nat.not_odd_iff_even.mp hs)
      rw [heven.neg_one_pow, pow_zero]
  rw [geometricBorelCorrelator_symmetry_class_zero Y inj pairing correlator hinputs k pre x y
    rest r s hx hy, hsign]

end HodgeAtoms
