module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Two algebra maps out of the raw cone-and-bulk algebra `(K ⊗ R[C]) ⊗ B` agreeing on the
coefficient tensors, the curve monomials and the bulk generators are equal. -/
@[blueprint "cone_bulk_raw_algebra_ext"]
theorem coneBulkRawAlgebraExt
    {R : Type*} [CommRing R]
    {K : Type*} [CommRing K] [Algebra R K]
    {C : Type*} [AddCommMonoid C]
    {d : {a : ℕ // 0 < a} → ℕ}
    {A : Type*} [Semiring A] [Algebra R A]
    (φ ψ : (TensorProduct R (TensorProduct R K (AddMonoidAlgebra R C))
        (NatBulkSuperPolynomialAlgebra R d)) →ₐ[R] A)
    (hK : ∀ s : K, φ (((s ⊗ₜ[R] (1 : AddMonoidAlgebra R C)) ⊗ₜ[R]
        (1 : NatBulkSuperPolynomialAlgebra R d))) =
      ψ (((s ⊗ₜ[R] (1 : AddMonoidAlgebra R C)) ⊗ₜ[R]
        (1 : NatBulkSuperPolynomialAlgebra R d))))
    (hC : ∀ c : C, φ ((((1 : K) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
        (1 : NatBulkSuperPolynomialAlgebra R d))) =
      ψ ((((1 : K) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
        (1 : NatBulkSuperPolynomialAlgebra R d))))
    (hb : ∀ k : {a : ℕ // 0 < a}, φ ((((1 : K) ⊗ₜ[R] (1 : AddMonoidAlgebra R C)) ⊗ₜ[R]
        natBulkGenerator R d k)) =
      ψ ((((1 : K) ⊗ₜ[R] (1 : AddMonoidAlgebra R C)) ⊗ₜ[R]
        natBulkGenerator R d k))) :
    φ = ψ := by
  apply Algebra.TensorProduct.ext
  · apply Algebra.TensorProduct.ext
    · ext s
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply]
      exact hK s
    · apply AddMonoidAlgebra.algHom_ext
      · intro c
        simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.includeLeft_apply]
        exact hC c
      · exact Subsingleton.elim _ _
  · apply Algebra.TensorProduct.ext
    · apply MvPolynomial.algHom_ext
      intro i
      have hi := hb i.1
      rw [natBulkGenerator_of_even R d i.1 i.2] at hi
      simp only [← Algebra.TensorProduct.one_def] at hi
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.includeLeft_apply]
      exact hi
    · apply ExteriorAlgebra.hom_ext
      apply Finsupp.lhom_ext'
      intro i
      apply LinearMap.ext_ring
      have hi := hb i.1
      rw [natBulkGenerator_of_odd R d i.1 i.2] at hi
      simp only [← Algebra.TensorProduct.one_def] at hi
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
      exact hi

end HodgeAtoms
