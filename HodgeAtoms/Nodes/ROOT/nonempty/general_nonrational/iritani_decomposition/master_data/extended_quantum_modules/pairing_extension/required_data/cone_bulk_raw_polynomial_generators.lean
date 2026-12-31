module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The raw polynomial, Novikov, and bulk generators before completion. -/
@[blueprint "cone_bulk_raw_polynomial_generators"]
noncomputable def coneBulkRawPolynomialGenerators
    (R : Type*) [CommRing R]
    (M : Type*) [AddCommMonoid M]
    {J : Type*} (d : J → ℕ) :
    let E := {j : J // Even (d j)}
    let O := {j : J // Odd (d j)}
    let SuperPoly := TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))
    letI : Ring SuperPoly := Algebra.TensorProduct.instRing
    letI : Algebra R SuperPoly := Algebra.TensorProduct.instAlgebra
    let SM := TensorProduct R (Polynomial R) (AddMonoidAlgebra R M)
    letI : Ring SM := Algebra.TensorProduct.instRing
    letI : Algebra R SM := Algebra.TensorProduct.instAlgebra
    let P := TensorProduct R SM SuperPoly
    letI : Ring P := Algebra.TensorProduct.instRing
    letI : Algebra R P := Algebra.TensorProduct.instAlgebra
    Set P := by
  intro E O SuperPoly SM P
  let zP : P := (Polynomial.X ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly)
  let QP : M → P := fun c =>
    ((1 : Polynomial R) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] (1 : SuperPoly)
  let bP : J → P := fun j =>
    ((1 : Polynomial R) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d j
  exact {zP} ∪ Set.range QP ∪ Set.range bP

end HodgeAtoms
