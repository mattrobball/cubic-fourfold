module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.polynomial_tensor_euler

public section

open scoped TensorProduct

namespace HodgeAtoms

@[blueprint "cone_bulk_z_euler_core"]
noncomputable def coneBulkZEulerRaw
    (R : Type) [CommRing R] (M : Type) [AddCommMonoid M]
    (d : {a : ℕ // 0 < a} → ℕ) :
    let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
    let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let SuperPoly : Type :=
      TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))
    TensorProduct R
        (TensorProduct R (Polynomial R) (AddMonoidAlgebra R M)) SuperPoly →ₗ[R]
      TensorProduct R
        (TensorProduct R (Polynomial R) (AddMonoidAlgebra R M)) SuperPoly := by
  intro E O SuperPoly
  exact polynomialTensorEuler R (AddMonoidAlgebra R M) SuperPoly

@[blueprint "HodgeAtoms.coneBulkZEulerRaw_eq"]
theorem coneBulkZEulerRaw_eq
    (R : Type) [CommRing R] (M : Type) [AddCommMonoid M]
    (d : {a : ℕ // 0 < a} → ℕ) :
    coneBulkZEulerRaw R M d =
      polynomialTensorEuler R (AddMonoidAlgebra R M)
        (TensorProduct R
          (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R)
          (ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) := by
  rfl

end HodgeAtoms
