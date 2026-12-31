module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperParityMap

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

abbrev ConeBulkRawCoefficientAlgebra (R : Type) [CommRing R]
    (d : {a : ℕ // 0 < a} → ℕ) (M : Type) [AddCommMonoid M] :=
  TensorProduct R (TensorProduct R (Polynomial R) (AddMonoidAlgebra R M))
    (NatBulkSuperPolynomialAlgebra R d)

/-- The raw parity map on the tensor product of the cone variables and the bulk super-polynomial
algebra. -/
noncomputable def coneBulkParityRawMap (R : Type) [CommRing R]
    (d : {a : ℕ // 0 < a} → ℕ) (M : Type) [AddCommMonoid M] :
    ConeBulkRawCoefficientAlgebra R d M →ₗ[R] ConeBulkRawCoefficientAlgebra R d M :=
  LinearMap.lTensor (TensorProduct R (Polynomial R) (AddMonoidAlgebra R M))
    (natBulkSuperParityMap R d)

/-- The raw map tensors the native exterior involution with the identity on the cone factors. -/
theorem coneBulkParityRawMap_eq_lTensor (R : Type) [CommRing R] (d : {a : ℕ // 0 < a} → ℕ)
    (M : Type) [AddCommMonoid M] :
    coneBulkParityRawMap R d M =
      LinearMap.lTensor (TensorProduct R (Polynomial R) (AddMonoidAlgebra R M))
        (natBulkSuperParityMap R d) := by
  rfl

end HodgeAtoms
