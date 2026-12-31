module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkConstantTerm

@[expose] public section

open scoped TensorProduct DirectSum

universe u v w'

namespace HodgeAtoms



end HodgeAtoms

namespace HodgeAtoms.BlowupCoefficientRings


theorem coneBulkConstantTerm_tmul
    (R : Type) [CommRing R] (S : Type) [AddCommGroup S] [Module R S]
    (M : Type) [AddCommMonoid M] (d : {a : ℕ // 0 < a} → ℕ) (s : S) (m : AddMonoidAlgebra R M)
    (b : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)) :
    coneBulkConstantTerm R S M d ((s ⊗ₜ[R] m) ⊗ₜ[R] b) =
      (((MvPolynomial.basisMonomials _ R).tensorProduct
        (Finsupp.basisSingleOne (R := R)).ExteriorAlgebra).repr b (0, ∅) * m.coeff 0) • s := by
  simp [coneBulkConstantTerm, coneTensorCoefficient, mul_smul]



end HodgeAtoms.BlowupCoefficientRings
