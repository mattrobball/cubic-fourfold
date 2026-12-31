module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import TauCeti.Algebra.MonoidAlgebra.WeightDerivation

public section

open scoped TensorProduct

namespace HodgeAtoms

@[blueprint "cone_bulk_character_core"]
noncomputable def coneBulkCharacterRaw
    (R : Type) [CommRing R]
    (S : Type) [CommRing S] [Algebra R S]
    (M : Type) [AddCommMonoid M]
    (d : {a : ℕ // 0 < a} → ℕ) (χ : M →+ R) :
    let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
    let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let SuperPoly : Type :=
      TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))
    TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M)) SuperPoly →ₗ[R]
      TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M)) SuperPoly := by
  intro E O SuperPoly
  exact TensorProduct.map
    (TensorProduct.map LinearMap.id
      ((AddMonoidAlgebra.weightDerivation χ : AddMonoidAlgebra R M →ₗ[R]
        AddMonoidAlgebra R M)))
    LinearMap.id

@[blueprint "HodgeAtoms.coneBulkCharacterRaw_eq"]
theorem coneBulkCharacterRaw_eq
    (R : Type) [CommRing R]
    (S : Type) [CommRing S] [Algebra R S]
    (M : Type) [AddCommMonoid M]
    (d : {a : ℕ // 0 < a} → ℕ) (χ : M →+ R) :
    coneBulkCharacterRaw R S M d χ =
      TensorProduct.map
        (TensorProduct.map LinearMap.id
          ((AddMonoidAlgebra.weightDerivation χ : AddMonoidAlgebra R M →ₗ[R]
            AddMonoidAlgebra R M)))
        LinearMap.id := by
  rfl

end HodgeAtoms
