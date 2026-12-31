module

public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- The zero family is a scalar of every weight. -/
theorem fourierChamberScalarWeight_zero {L J : Type} {R : Type*} [Semiring R] (allowed : Set L)
    (degree : L → ℤ) (bulk : J → ℤ) (w : ℤ) :
    FourierChamberScalarWeight allowed degree bulk w (0 : L → (J →₀ ℕ) → Polynomial R) :=
  (fourierChamberScalarWeight_iff _ _ _ _ _).mpr
    ⟨fun _ _ _ => rfl, fun _ _ _ h => absurd (Polynomial.coeff_zero _) h⟩

/-- A complex multiple of a scalar of weight `w` is a scalar of weight `w`. -/
theorem fourierChamberScalarWeight_smul {L J : Type} {allowed : Set L} {degree : L → ℤ}
    {bulk : J → ℤ} {w : ℤ} {c : L → (J →₀ ℕ) → Polynomial ℂ} (α : ℂ)
    (hc : FourierChamberScalarWeight allowed degree bulk w c) :
    FourierChamberScalarWeight allowed degree bulk w (fun l m => α • c l m) := by
  obtain ⟨h1, h2⟩ := (fourierChamberScalarWeight_iff _ _ _ _ _).mp hc
  refine (fourierChamberScalarWeight_iff _ _ _ _ _).mpr ⟨fun l m hl => ?_, fun l m k hk => ?_⟩
  · rw [h1 l m hl, smul_zero]
  · refine h2 l m k fun h0 => hk ?_
    rw [Polynomial.coeff_smul, h0, smul_zero]

/-- The zero input is the combination of the frame with zero coefficients. -/
theorem frameFormula_zero {K : Type*} [Fintype K] {n : ℕ} (e : K → Polynomial ℂ) :
    (0 : Polynomial ℂ) =
      ∑ t, Polynomial.C ((0 : Polynomial ℂ).coeff n) * e t := by
  simp

/-- The sum of two inputs which are combinations of the frame is the combination with the summed
coefficients. -/
theorem frameFormula_add {K : Type*} [Fintype K] {n : ℕ} {e c c' : K → Polynomial ℂ}
    {p p' : Polynomial ℂ} (h : p = ∑ t, Polynomial.C ((c t).coeff n) * e t)
    (h' : p' = ∑ t, Polynomial.C ((c' t).coeff n) * e t) :
    p + p' = ∑ t, Polynomial.C ((c t + c' t).coeff n) * e t := by
  rw [h, h', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Polynomial.coeff_add, Polynomial.C_add, add_mul]

/-- A complex multiple of an input which is a combination of the frame is the combination with the
multiplied coefficients. -/
theorem frameFormula_smul {K : Type*} [Fintype K] {n : ℕ} {e c : K → Polynomial ℂ}
    {p : Polynomial ℂ} (α : ℂ) (h : p = ∑ t, Polynomial.C ((c t).coeff n) * e t) :
    α • p = ∑ t, Polynomial.C ((α • c t).coeff n) * e t := by
  rw [h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.C_mul, Polynomial.smul_eq_C_mul, mul_assoc]

end HodgeAtoms
