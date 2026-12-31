module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TensorProduct.Maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The native-parity bulk super-polynomial algebra over `R` for a natural-number degree
assignment `d : J → ℕ`: the polynomial algebra on the even-labelled generators tensored
with the exterior algebra on the odd-labelled generators. This is the carrier of
`natBulkGenerator`, and the `bulkSuperParityEquiv` identification relates it to
`BulkSuperPolynomialAlgebra R (fun j => (d j : ℤ))`. -/
abbrev NatBulkSuperPolynomialAlgebra (R : Type*) [CommRing R] {J : Type*} (d : J → ℕ) :=
  TensorProduct R
    (MvPolynomial {i : J // Even (d i)} R)
    (ExteriorAlgebra R ({i : J // Odd (d i)} →₀ R))

@[expose] section

/-- For a commutative ring `R`, an index type `J`, and a natural-number degree assignment
`d : J → ℕ`, the bulk coordinate generator `b_j` in
`MvPolynomial {i : J // Even (d i)} R ⊗[R] ExteriorAlgebra R ({i : J // Odd (d i)} →₀ R)`,
obtained by transporting `HodgeAtoms.bulkGenerator R (fun i => (d i : ℤ)) j` along the
even/odd index equivalences between `ℕ` and `ℤ`. -/
@[blueprint "nat_bulk_generator"]
noncomputable def natBulkGenerator
    (R : Type*) [CommRing R] {J : Type*} (d : J → ℕ) (j : J) :
    NatBulkSuperPolynomialAlgebra R d :=
  let eE : {i : J // Even ((d i : ℤ))} ≃ {i : J // Even (d i)} :=
    (Equiv.refl J).subtypeEquiv (fun i => Int.even_natCast (d i))
  let eO : {i : J // Odd ((d i : ℤ))} ≃ {i : J // Odd (d i)} :=
    (Equiv.refl J).subtypeEquiv (fun i => Int.odd_natCast (d i))
  let pe : MvPolynomial {i : J // Even ((d i : ℤ))} R →ₐ[R]
      MvPolynomial {i : J // Even (d i)} R :=
    (MvPolynomial.renameEquiv R eE).toAlgHom
  let xe : ExteriorAlgebra R ({i : J // Odd ((d i : ℤ))} →₀ R) →ₐ[R]
      ExteriorAlgebra R ({i : J // Odd (d i)} →₀ R) :=
    ExteriorAlgebra.map (Finsupp.domLCongr eO).toLinearMap
  Algebra.TensorProduct.map pe xe (HodgeAtoms.bulkGenerator R (fun i : J => (d i : ℤ)) j)

end

end HodgeAtoms
