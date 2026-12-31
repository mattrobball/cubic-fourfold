module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

/-- Extracting a coefficient commutes with a linear map on the scalar factor. -/
theorem coneTensorCoefficient_map
    {R S T M : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    [AddCommGroup T] [Module R T] [AddCommMonoid M]
    (d : {a : ℕ // 0 < a} → ℕ) (q : M) (mb : BulkIndex[d]) (f : S →ₗ[R] T)
    (x : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) :
    coneTensorCoefficient d q mb (TensorProduct.map (TensorProduct.map f LinearMap.id)
        LinearMap.id x) = f (coneTensorCoefficient d q mb x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul y b =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz]
    | tmul s m =>
      simp [coneTensorCoefficient.eq_def]

/-- On a pure tensor `(p ⊗ m) ⊗ b`, the coefficient at `(c, mb)` is the `mb`-coordinate of `b`
in the monomial basis times the `c`-coefficient of `m` times `p`. -/
theorem coneTensorCoefficient_tmul
    {R S M : Type*} [CommRing R] [AddCommGroup S] [Module R S] [AddCommMonoid M]
    (d : {a : ℕ // 0 < a} → ℕ) (c : M) (mb : BulkIndex[d])
    (p : S) (m : AddMonoidAlgebra R M) (b : BulkPoly[R, d]) :
    coneTensorCoefficient d c mb ((p ⊗ₜ[R] m) ⊗ₜ[R] b) =
      (((MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
        (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra).repr b mb) •
          (m.coeff c • p) := by
  simp [coneTensorCoefficient.eq_def, TensorProduct.map_tmul]

end HodgeAtoms.BlowupCoefficientRings
