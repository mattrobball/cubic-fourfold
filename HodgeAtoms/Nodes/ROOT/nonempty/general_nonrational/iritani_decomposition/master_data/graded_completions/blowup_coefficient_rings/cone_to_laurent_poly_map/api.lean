module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_poly_map

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- On a curve basis tensor, substitution multiplies the Laurent scalar by the curve shift. -/
theorem coneToLaurentPolyMap_tmul_single
    (R : Type*) [CommRing R]
    {M_src M_tgt : Type*} [AddCommMonoid M_src] [AddCommMonoid M_tgt]
    (π : M_src →+ M_tgt) (ν : M_src →+ ℤ)
    (B : Type*) [Ring B] [Algebra R B] (p : Polynomial R) (c : M_src) (b : B) :
    coneToLaurentPolyMap R π ν B ((p ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] b) =
      ((LaurentPolynomial.C p * LaurentPolynomial.T (ν c)) ⊗ₜ[R]
        AddMonoidAlgebra.single (π c) (1 : R)) ⊗ₜ[R] b := by
  rewrite [coneToLaurentPolyMap.eq_def]
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul,
    AddMonoidAlgebra.lift_single, one_smul]
  change (((LaurentPolynomial.C p ⊗ₜ[R] (1 : AddMonoidAlgebra R M_tgt)) *
    (LaurentPolynomial.T (ν c) ⊗ₜ[R] AddMonoidAlgebra.single (π c) (1 : R))) ⊗ₜ[R] b) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

end HodgeAtoms.BlowupCoefficientRings
