module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

@[expose] public section

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory TauCeti

namespace HodgeAtoms

/-- For every commutative ring `A` and every `n`, the degree-zero local-fraction sheaf
on `Proj (A[x₀, …, xₙ])` is isomorphic to the structure-sheaf module. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition.trivial.ambient_zero_twist.general_polynomial_zero_twist"]
theorem «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition.trivial.ambient_zero_twist.general_polynomial_zero_twist»
    (A : Type) [CommRing A] (n : ℕ) :
    Nonempty
      (Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (0 : ℤ) ≅
        SheafOfModules.unit
          (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)).ringCatSheaf) := by
  classical
  exact ⟨(Proj.unitIsoTwistingSheafZero
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)).symm⟩

end HodgeAtoms

end
