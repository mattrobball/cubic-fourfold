module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff

public noncomputable section

namespace HodgeAtoms

/-- Express a polynomial in λ and its finite residues in the normal coordinate
h of the fixed divisor. Coefficients embed additively so odd classes are retained. -/
@[blueprint "fixed_divisor_module_pole_coordinates"]
def fixedDivisorModulePoleCoordinates {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] (exceptional : Option R)
    (p : ℕ →₀ M) (a : ℕ+ →₀ M) :
    Polynomial (TrivSqZeroExt R M) × (ℕ+ →₀ TrivSqZeroExt R M) := by
  let incl := TrivSqZeroExt.inrHom R M
  let h : Polynomial (TrivSqZeroExt R M) := Polynomial.X
  let embedded : Polynomial (TrivSqZeroExt R M) :=
    AddMonoidAlgebra.ofCoeff (p.mapRange incl incl.map_zero)
  match exceptional with
  | none =>
    exact (embedded.comp (-h),
      a.mapRange (fun b => -(incl b)) (by simp))
  | some D =>
    let lambdaCoordinate := h + Polynomial.C (TrivSqZeroExt.inl D)
    exact (embedded.comp lambdaCoordinate, a.mapRange incl incl.map_zero)

/-- The normal-coordinate data lie in the square-zero summand. -/
theorem fixedDivisorModulePoleCoordinates_fst_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
    (exceptional : Option R) (p : ℕ →₀ M) (a : ℕ+ →₀ M) :
    (∀ n, ((fixedDivisorModulePoleCoordinates exceptional p a).1.coeff n).fst = 0) ∧
    (∀ k, ((fixedDivisorModulePoleCoordinates exceptional p a).2 k).fst = 0) := by
  let embedded : Polynomial (TrivSqZeroExt R M) :=
    AddMonoidAlgebra.ofCoeff (p.mapRange (TrivSqZeroExt.inrHom R M)
      (TrivSqZeroExt.inrHom R M).map_zero)
  let proj : TrivSqZeroExt R M →+* R := (TrivSqZeroExt.fstHom R R M).toRingHom
  have hembedded : embedded.map proj = 0 := by
    ext n
    simp [embedded, Polynomial.coeff_map, proj, AddMonoidAlgebra.coeff_ofCoeff,
      Finsupp.mapRange_apply, TrivSqZeroExt.inrHom_apply, TrivSqZeroExt.fst_inr]
  have hcomp (q : Polynomial (TrivSqZeroExt R M)) (n : ℕ) :
      ((embedded.comp q).coeff n).fst = 0 := by
    have h : (embedded.comp q).map proj = 0 := by
      rw [Polynomial.map_comp, hembedded, Polynomial.zero_comp]
    have hc := congrArg (fun f : Polynomial R => f.coeff n) h
    simpa [Polynomial.coeff_map, proj] using hc
  cases exceptional with
  | none =>
    constructor
    · intro n
      exact hcomp (-Polynomial.X) n
    · intro k
      simp [fixedDivisorModulePoleCoordinates, Finsupp.mapRange_apply,
        TrivSqZeroExt.inrHom_apply, TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_inr]
  | some d =>
    constructor
    · intro n
      exact hcomp (Polynomial.X + Polynomial.C (TrivSqZeroExt.inl d)) n
    · intro k
      simp [fixedDivisorModulePoleCoordinates, Finsupp.mapRange_apply,
        TrivSqZeroExt.inrHom_apply, TrivSqZeroExt.fst_inr]

end HodgeAtoms
