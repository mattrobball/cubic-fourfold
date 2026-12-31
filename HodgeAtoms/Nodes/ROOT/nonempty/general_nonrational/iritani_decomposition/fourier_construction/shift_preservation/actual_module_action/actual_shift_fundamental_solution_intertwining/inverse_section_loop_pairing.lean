module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.zero_pullback
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibrePairing_smul_left
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibrePairing_smul_right
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api

public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct
namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

/-- An A-bilinear pairing agreeing with the geometric pairing on constants
recovers the untwisted Seidel pairing on every pair of polynomial loops. -/
theorem seidelFibrePairing_loop_of_constant (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (action : IsRankOneTorusAction Y)
    (Q : LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ →ₗ[A]
      LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ →ₗ[A] A)
    (hc : ∀ a b : BorelCohomologyRing (ComplexPoint Y.over) ℂ,
      Q (borelLoopToRational (ComplexPoint Y.over) (Polynomial.C a))
          (borelLoopToRational (ComplexPoint Y.over) (Polynomial.C b)) =
        algebraMap P A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true)
          ((geometricBorelFundamentalSolutionRealization Y action).2.choose a b)))
    (p q : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ) :
    Q (borelLoopToRational (ComplexPoint Y.over) p)
        (borelLoopToRational (ComplexPoint Y.over) q) =
      algebraMap P A (seidelFibrePairing 0 Y action
        (seidelFibreFromLoop 0 (ComplexPoint Y.over) p)
        (seidelFibreFromLoop 0 (ComplexPoint Y.over) q)) := by
  letI := seidelFibreAction 0 (ComplexPoint Y.over)
  letI := seidelFibreAction_continuousSMul 0 (ComplexPoint Y.over)
  let B := BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ
  let inc := borelLoopToRational (ComplexPoint Y.over)
  let φ := seidelFibreFromLoop 0 (ComplexPoint Y.over)
  let R := seidelFibrePairing 0 Y action
  have hφ (a : BorelCohomologyRing (ComplexPoint Y.over) ℂ) :
      φ (Polynomial.C a) = seidelFibrePullback 0 (ComplexPoint Y.over) a := by
    rw [show φ = seidelFibreFromLoop 0 (ComplexPoint Y.over) from rfl,
      seidelFibreFromLoop_apply, Polynomial.eval₂_C]
    rfl
  have hinc (s : P) (x : B) : inc (algebraMap P B s * x) = algebraMap P A s • inc x := by
    dsimp only [inc, B]
    rw [← Algebra.smul_def, borelLoopToRational_apply, borelLoopToRational_apply,
      ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
  have hφs (s : P) (x : B) : φ (algebraMap P B s * x) =
      (torusBorelParameterHom Bool (ComplexPoint Y.over) s).val * φ x := by
    dsimp only [φ, B]
    rw [map_mul, seidelFibreFromLoop_zero_parameterHom]
  have hmon (n : ℕ) (a : BorelCohomologyRing (ComplexPoint Y.over) ℂ) :
      Polynomial.monomial n a =
        algebraMap P B (MvPolynomial.X false ^ n) * Polynomial.C a := by
    dsimp only [B]
    rw [map_pow, borelLoopAlgebra_algebraMap_X_false, Polynomial.X_pow_mul,
      Polynomial.C_mul_X_pow_eq_monomial]
  have ha (x y z : SeidelFibreCohomology 0 (ComplexPoint Y.over)) :
      R (x + y) z = R x z + R y z ∧ R x (y + z) = R x y + R x z := by
    simp only [R, seidelFibrePairing_apply, map_add, LinearMap.add_apply, and_self]
  change Q (inc p) (inc q) = algebraMap P A (R (φ p) (φ q))
  induction p using Polynomial.induction_on' with
  | add p p' h h' =>
    rw [map_add, map_add, LinearMap.add_apply, h, h', map_add φ, (ha _ _ _).1, map_add]
  | monomial n a =>
    rw [hmon, hinc, hφs, map_smul, LinearMap.smul_apply, smul_eq_mul,
      seidelFibrePairing_smul_left, map_mul]
    refine congrArg (_ * ·) ?_
    induction q using Polynomial.induction_on' with
    | add q q' h h' =>
      rw [map_add, map_add, h, h', map_add φ, (ha _ _ _).2, map_add]
    | monomial l b =>
      rw [hmon, hinc, hφs, map_smul, smul_eq_mul, seidelFibrePairing_smul_right, map_mul,
        hφ, hφ, seidelFibrePairing_zero_pullback, hc]

end HodgeAtoms
