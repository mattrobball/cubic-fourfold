module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.Data.PNat.Notation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.ConeBulkSuperPoly

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms






/-- The exterior grade involution on the countable bulk super-polynomial algebra. -/
noncomputable def coneBulkSuperParityMap (R : Type) [CommRing R]
    (d : PNat → ℕ) :
    ConeBulkSuperPoly R d →ₗ[R] ConeBulkSuperPoly R d :=
  TensorProduct.map LinearMap.id CliffordAlgebra.involute.toLinearMap




/-- The exterior grade involution on the native carrier of the bulk completion. -/
@[no_expose] noncomputable def natBulkSuperParityMap (R : Type) [CommRing R] {J : Type} (d : J → ℕ) :
    NatBulkSuperPolynomialAlgebra R d →ₗ[R] NatBulkSuperPolynomialAlgebra R d :=
  TensorProduct.map LinearMap.id CliffordAlgebra.involute.toLinearMap

/-- The native parity map fixes the polynomial factor and applies the exterior involution. -/
theorem natBulkSuperParityMap_tmul (R : Type) [CommRing R] {J : Type} (d : J → ℕ)
    (a : MvPolynomial {j : J // Even (d j)} R)
    (b : ExteriorAlgebra R ({j : J // Odd (d j)} →₀ R)) :
    natBulkSuperParityMap R d (a ⊗ₜ[R] b) =
      a ⊗ₜ[R] CliffordAlgebra.involute b := by
  rw [natBulkSuperParityMap, TensorProduct.map_tmul]
  rfl

/-- The cone-bulk parity map fixes the polynomial factor and applies the exterior involution. -/
theorem coneBulkSuperParityMap_tmul (R : Type) [CommRing R] (d : PNat → ℕ)
    (a : MvPolynomial {j : PNat // Even (d j : ℤ)} R)
    (b : ExteriorAlgebra R ({j : PNat // Odd (d j : ℤ)} →₀ R)) :
    coneBulkSuperParityMap R d (a ⊗ₜ[R] b) =
      a ⊗ₜ[R] CliffordAlgebra.involute b := by
  rw [coneBulkSuperParityMap, TensorProduct.map_tmul]
  rfl

end HodgeAtoms
