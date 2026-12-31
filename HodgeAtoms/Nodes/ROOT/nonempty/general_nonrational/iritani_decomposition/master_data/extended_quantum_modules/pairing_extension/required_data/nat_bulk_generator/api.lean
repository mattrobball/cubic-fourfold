module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness.api

public section

open scoped TensorProduct

/-- The natural-degree generator is the integer-degree generator reindexed along parity. -/
@[blueprint "nat_bulk_generator_def"]
theorem HodgeAtoms.natBulkGenerator_def
    (R : Type*) [CommRing R] {J : Type*} (d : J → ℕ) (j : J) :
    type_of% (HodgeAtoms.natBulkGenerator.eq_def R d j) :=
  HodgeAtoms.natBulkGenerator.eq_def R d j

/-- An even-degree natural bulk generator is its polynomial variable. -/
@[blueprint "nat_bulk_generator_of_even"]
theorem HodgeAtoms.natBulkGenerator_of_even
    (R : Type*) [CommRing R] {J : Type*} (d : J → ℕ) (k : J) (h : Even (d k)) :
    HodgeAtoms.natBulkGenerator R d k =
      (MvPolynomial.X (⟨k, h⟩ : {a : J // Even (d a)}) ⊗ₜ[R]
        (1 : ExteriorAlgebra R ({a : J // Odd (d a)} →₀ R))) := by
  simp [HodgeAtoms.natBulkGenerator_def, Algebra.TensorProduct.map_tmul,
    HodgeAtoms.bulkGenerator_def, h, MvPolynomial.renameEquiv_apply, Int.even_natCast]
  rfl

/-- An odd-degree natural bulk generator is its exterior generator. -/
@[blueprint "nat_bulk_generator_of_odd"]
theorem HodgeAtoms.natBulkGenerator_of_odd
    (R : Type*) [CommRing R] {J : Type*} (d : J → ℕ) (k : J) (h : Odd (d k)) :
    HodgeAtoms.natBulkGenerator R d k =
      ((1 : MvPolynomial {a : J // Even (d a)} R) ⊗ₜ[R]
        ExteriorAlgebra.ι R (Finsupp.single (⟨k, h⟩ : {a : J // Odd (d a)}) (1 : R))) := by
  have he : ¬ Even (d k) := Nat.not_even_iff_odd.mpr h
  simp [HodgeAtoms.natBulkGenerator_def, Algebra.TensorProduct.map_tmul,
    HodgeAtoms.bulkGenerator_def, he, Int.even_natCast]
  rfl
