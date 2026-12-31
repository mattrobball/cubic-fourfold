module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.cone_bulk_raw_polynomial_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.cone_bulk_raw_polynomial_generators

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Membership in the raw cone-bulk polynomial generators: an element is a
generator exactly when it is the polynomial generator, a curve monomial, or
a bulk generator, each tensored with 1 in the remaining factors. -/
@[blueprint "cone_bulk_raw_polynomial_generators_mem"]
theorem coneBulkRawPolynomialGenerators_mem
    (R : Type*) [CommRing R] (M : Type*) [AddCommMonoid M]
    {J : Type*} (d : J → ℕ)
    {x : ((Polynomial R ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      NatBulkSuperPolynomialAlgebra R d)} :
    x ∈ coneBulkRawPolynomialGenerators R M d ↔
      (x = ((Polynomial.X ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
          (1 : NatBulkSuperPolynomialAlgebra R d)) ∨
        (∃ c : M, x = (((1 : Polynomial R) ⊗ₜ[R]
          AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
          (1 : NatBulkSuperPolynomialAlgebra R d)))) ∨
      (∃ j : J, x = (((1 : Polynomial R) ⊗ₜ[R]
        (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d j)) := by
  have hgen_eq : coneBulkRawPolynomialGenerators R M d =
      {((Polynomial.X ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
          (1 : NatBulkSuperPolynomialAlgebra R d))} ∪
        Set.range (fun c : M => (((1 : Polynomial R) ⊗ₜ[R]
          AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
          (1 : NatBulkSuperPolynomialAlgebra R d))) ∪
        Set.range (fun j : J => (((1 : Polynomial R) ⊗ₜ[R]
          (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d j)) := by
    rfl
  rw [hgen_eq]
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ((hx | ⟨c, hc⟩) | ⟨j, hj⟩)
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr ⟨c, hc.symm⟩)
    · exact Or.inr ⟨j, hj.symm⟩
  · rintro ((rfl | ⟨c, rfl⟩) | ⟨j, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨c, rfl⟩)
    · exact Or.inr ⟨j, rfl⟩

end HodgeAtoms
