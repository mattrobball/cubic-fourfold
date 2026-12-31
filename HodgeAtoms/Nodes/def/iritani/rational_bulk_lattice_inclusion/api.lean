module

public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
import all HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api

public noncomputable section

open scoped TensorProduct

open scoped TensorProduct

namespace HodgeAtoms

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The denominator-one map sends a polynomial loop to its tensor with `1`. -/
theorem borelLoopToRational_apply (p : BorelLoopCohomologyRing Y ℂ) :
    borelLoopToRational Y p =
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p := by
  simp [borelLoopToRational]

/-- The denominator-one map preserves multiplication. -/
theorem borelLoopToRational_mul (a b : BorelLoopCohomologyRing Y ℂ) :
    borelLoopToRational Y (a * b) =
      borelLoopToRational Y a * borelLoopToRational Y b := by
  show (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] (a * b) =
    ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] a) *
      ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] b)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- The denominator-one map preserves powers. -/
theorem borelLoopToRational_pow (a : BorelLoopCohomologyRing Y ℂ) (n : ℕ) :
    borelLoopToRational Y (a ^ n) = (borelLoopToRational Y a) ^ n := by
  induction n with
  | zero =>
    show (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        (1 : BorelLoopCohomologyRing Y ℂ) = 1
    exact Algebra.TensorProduct.one_def.symm
  | succ n ih => rw [pow_succ, borelLoopToRational_mul, ih, pow_succ]

/-- The rational lattice inclusion is the coefficientwise map attached to inserting
polynomial Borel loops with denominator one. -/
theorem rationalBulkLatticeInclusion_eq_map (M : Type) [AddCommMonoid M] (degM : M →+ ℤ)
    (weight : M →+ ℝ) (degree : {a : ℕ // 0 < a} → ℕ) :
    rationalBulkLatticeInclusion Y M degM weight degree =
      gradedNovikovBulkMap (borelLoopIntegerGrading Y)
        ⟨localizedBorelLoopDegree Y ℂ, localizedBorelLoopDegree_isInternal Y ℂ⟩
        M degM weight degree (borelLoopToRational Y) (borelLoopLocalization_preservesDegree Y) := by
  rfl


/-- Applying the denominator-one inclusion of a polynomial Borel loop is
tensoring with `1`. -/
theorem borelLoopToRational_apply_one (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (p : BorelLoopCohomologyRing Y ℂ) :
    borelLoopToRational Y p =
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p := by
  show (borelLoopToRational Y).toFun p = _
  rfl

/-- Inserting a constant polynomial times a power of the loop variable is
multiplication by the corresponding power of the loop parameter in the
localized loop module. -/
theorem borelLoopToRational_C_mul_X_pow (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (a : BorelCohomologyRing Y ℂ) (k : ℕ) :
    borelLoopToRational Y (Polynomial.C a * Polynomial.X ^ k) =
      (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology Y ℂ)
        (MvPolynomial.X false)) ^ k *
        borelLoopToRational Y (Polynomial.C a) := by
  have hzmul : ∀ q : BorelLoopCohomologyRing Y ℂ,
      (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology Y ℂ)
          (MvPolynomial.X false)) *
          ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] q) =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
            (MvPolynomial.X false)) * q) := by
    intro q
    rw [← Algebra.smul_def, TensorProduct.smul_tmul', TensorProduct.smul_tmul,
      Algebra.smul_def]
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [borelLoopToRational_apply_one] at ih ⊢
    calc (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
            (Polynomial.C a * Polynomial.X ^ (k + 1))
        = (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
            ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
              (MvPolynomial.X false)) * (Polynomial.C a * Polynomial.X ^ k)) := by
          rw [borelLoopAlgebra_algebraMap_X_false, pow_succ]
          have hring : Polynomial.C a * (Polynomial.X ^ k * Polynomial.X) =
              Polynomial.X * (Polynomial.C a * Polynomial.X ^ k) := by
            rw [← borelLoopAlgebra_algebraMap_X_false, Algebra.commutes, mul_assoc]
          rw [hring]
      _ = (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology Y ℂ)
            (MvPolynomial.X false)) *
            ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
              (Polynomial.C a * Polynomial.X ^ k)) := (hzmul _).symm
      _ = (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology Y ℂ)
            (MvPolynomial.X false)) ^ (k + 1) *
            ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
              (Polynomial.C a)) := by
          rw [ih, ← mul_assoc, ← pow_succ']

end HodgeAtoms
