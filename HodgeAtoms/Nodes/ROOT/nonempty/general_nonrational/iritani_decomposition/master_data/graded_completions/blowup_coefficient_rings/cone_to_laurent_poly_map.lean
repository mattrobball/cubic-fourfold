module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- The uncompleted `R`-algebra substitution homomorphism
`(R[z] ⊗_R R[M_src]) ⊗_R B →ₐ[R] (R[z][a, a⁻¹] ⊗_R R[M_tgt]) ⊗_R B`
sending `p ∈ R[z]` to `LaurentPolynomial.C p`, `c ∈ M_src` to
`LaurentPolynomial.T (ν c) ⊗ₜ single (π c) 1`, and acting as the identity on `B`. -/
@[blueprint "cone_to_laurent_poly_map"]
noncomputable def coneToLaurentPolyMap
    (R : Type*) [CommRing R]
    {M_src M_tgt : Type*} [AddCommMonoid M_src] [AddCommMonoid M_tgt]
    (π : M_src →+ M_tgt) (ν : M_src →+ ℤ)
    (B : Type*) [Ring B] [Algebra R B] :
    ((Polynomial R ⊗[R] AddMonoidAlgebra R M_src) ⊗[R] B) →ₐ[R]
      ((LaurentPolynomial (Polynomial R) ⊗[R] AddMonoidAlgebra R M_tgt) ⊗[R] B) := by
  let T := LaurentPolynomial (Polynomial R) ⊗[R] AddMonoidAlgebra R M_tgt
  let toLaurent : Polynomial R →ₐ[R] LaurentPolynomial (Polynomial R) :=
    { toFun := LaurentPolynomial.C
      map_one' := map_one _
      map_mul' := fun p q => map_mul _ p q
      map_zero' := map_zero _
      map_add' := fun p q => map_add _ p q
      commutes' := fun r => rfl }
  let curveMonoidHom : Multiplicative M_src →* T :=
    { toFun := fun c =>
        LaurentPolynomial.T (ν (Multiplicative.toAdd c)) ⊗ₜ[R]
          AddMonoidAlgebra.single (π (Multiplicative.toAdd c)) (1 : R)
      map_one' := by
        rw [toAdd_one, map_zero, map_zero, LaurentPolynomial.T_zero, ← AddMonoidAlgebra.one_def,
          ← Algebra.TensorProduct.one_def]
      map_mul' := fun a b => by
        rw [toAdd_mul, map_add, map_add, Algebra.TensorProduct.tmul_mul_tmul,
          ← LaurentPolynomial.T_add, AddMonoidAlgebra.single_mul_single, mul_one] }
  let curveAlgHom : AddMonoidAlgebra R M_src →ₐ[R] T :=
    AddMonoidAlgebra.lift R T M_src curveMonoidHom
  let polyAndCurve : (Polynomial R ⊗[R] AddMonoidAlgebra R M_src) →ₐ[R] T :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft : LaurentPolynomial (Polynomial R) →ₐ[R] T).comp toLaurent)
      curveAlgHom
      (fun _ _ => Commute.all
        (S := LaurentPolynomial (Polynomial R) ⊗[R] AddMonoidAlgebra R M_tgt) _ _)
  exact Algebra.TensorProduct.map polyAndCurve (AlgHom.id R B)

end HodgeAtoms.BlowupCoefficientRings
