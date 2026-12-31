module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Dehomogenization

public section

namespace HodgeAtoms

/-- For a commutative ring `A` and a binary form `H` over `A` homogeneous of degree `d`,
evaluating `H` at `(1, X)` gives zero if and only if `H` itself is zero. -/
@[blueprint "binary_homogeneous_aeval_one_X_eq_zero_iff"]
theorem binaryHomogeneous_aeval_one_X_eq_zero_iff
    {A : Type*} [CommRing A] {d : ℕ} {H : MvPolynomial (Fin 2) A}
    (hH : H.IsHomogeneous d) :
    MvPolynomial.aeval ![(1 : Polynomial A), Polynomial.X] H = 0 ↔ H = 0 := by
  have hcomp :
      (MvPolynomial.uniqueAlgEquiv A (Fin 1)).toAlgHom.comp
          (TauCeti.dehomogenize (0 : Fin 2)) =
        MvPolynomial.aeval ![(1 : Polynomial A), Polynomial.X] := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j <;> simp [TauCeti.dehomogenize_X, MvPolynomial.uniqueAlgEquiv_apply]
  have happly : MvPolynomial.aeval ![(1 : Polynomial A), Polynomial.X] H =
      MvPolynomial.uniqueAlgEquiv A (Fin 1) (TauCeti.dehomogenize (0 : Fin 2) H) := by
    rw [← hcomp]
    rfl
  rw [happly]
  constructor
  · intro hzero
    by_contra hne
    have hdehom : TauCeti.dehomogenize (0 : Fin 2) H = 0 := by
      have h2 := congrArg (MvPolynomial.uniqueAlgEquiv A (Fin 1)).symm hzero
      simp only [AlgEquiv.symm_apply_apply, map_zero] at h2
      exact h2
    exact TauCeti.dehomogenize_ne_zero_of_isHomogeneous (0 : Fin 2) hH hne hdehom
  · intro rfl
    simp

end HodgeAtoms
