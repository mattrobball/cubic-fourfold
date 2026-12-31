module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient

@[expose] public section

open scoped TensorProduct DirectSum

universe u v w'

namespace HodgeAtoms



end HodgeAtoms

namespace HodgeAtoms.BlowupCoefficientRings

/-- For an `R`-module `S`, extract the coefficient at curve index `0` and bulk monomial index
`(0, ∅)` before passing to the cone-bulk completion. -/
noncomputable def coneBulkConstantTerm
    (R : Type) [CommRing R] (S : Type) [AddCommGroup S] [Module R S]
    (M : Type) [AddCommMonoid M] (d : {a : ℕ // 0 < a} → ℕ) :
    ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) →ₗ[R] S :=
  coneTensorCoefficient d (0 : M) (0, ∅)




end HodgeAtoms.BlowupCoefficientRings
