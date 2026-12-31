module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- The raw cone-bulk constant term of a bulk generator is zero: a generator, even or
odd, has no constant bulk monomial `(0, ∅)`. -/
@[blueprint "HodgeAtoms.BlowupCoefficientRings.coneBulkConstantTerm_natBulkGenerator"]
theorem coneBulkConstantTerm_natBulkGenerator
    (R : Type) [CommRing R] (S : Type) [CommRing S] [Algebra R S]
    (M : Type) [AddCommMonoid M] (d : {a : ℕ // 0 < a} → ℕ) (k : {a : ℕ // 0 < a}) :
    coneBulkConstantTerm R S M d
      (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
        HodgeAtoms.natBulkGenerator R d k) = 0 := by
  rcases Nat.even_or_odd (d k) with h | h
  · have hb :
        ((MvPolynomial.basisMonomials _ R).tensorProduct
          (Finsupp.basisSingleOne (R := R)).ExteriorAlgebra).repr
          (MvPolynomial.X (⟨k, h⟩ :
              {a : {n : ℕ // 0 < n} // Even (d a)}) ⊗ₜ[R]
            (1 : ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) (0, ∅) = 0 := by
      rw [Module.Basis.tensorProduct_repr_tmul_apply,
        MvPolynomial.basisMonomials_repr_apply, MvPolynomial.coeff_zero_X, smul_zero]
    rw [HodgeAtoms.natBulkGenerator_of_even R d k h, coneBulkConstantTerm_tmul, hb]
    simp
  · have hb :
        ((MvPolynomial.basisMonomials _ R).tensorProduct
          (Finsupp.basisSingleOne (R := R)).ExteriorAlgebra).repr
          ((1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R) ⊗ₜ[R]
            ExteriorAlgebra.ι R (Finsupp.single (⟨k, h⟩ :
              {a : {n : ℕ // 0 < n} // Odd (d a)}) (1 : R))) (0, ∅) = 0 := by
      rw [Module.Basis.tensorProduct_repr_tmul_apply,
        Module.Basis.exteriorAlgebra_repr_empty, ExteriorAlgebra.algebraMapInv_ι, zero_smul]
    rw [HodgeAtoms.natBulkGenerator_of_odd R d k h, coneBulkConstantTerm_tmul, hb]
    simp

end HodgeAtoms.BlowupCoefficientRings
