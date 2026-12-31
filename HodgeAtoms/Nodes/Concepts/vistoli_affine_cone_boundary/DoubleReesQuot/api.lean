module

public import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesQuot
import all HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesQuot

public section
open scoped TensorProduct
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- The two degree-one symbols map to the corresponding single Laurent terms
modulo the deformation parameters. -/
theorem regularSpecialization_tensorSymbols {R : Type} [CommRing R] (I J : Ideal R) :
    (∀ (r : R) (hr : r ∈ I) (z : doubleExtRees I J),
      z.val = AddMonoidAlgebra.single (1,0) r →
      tensorToQuot I J (Ideal.AssociatedGraded.mk I 1 ⟨r, by simpa using hr⟩ ⊗ₜ[R] (1 : J.AssociatedGraded)) =
        Ideal.Quotient.mk (Ideal.span {u I J, v I J}) z) ∧
    ∀ (r : R) (hr : r ∈ J) (z : doubleExtRees I J),
      z.val = AddMonoidAlgebra.single (0,1) r →
      tensorToQuot I J ((1 : I.AssociatedGraded) ⊗ₜ[R] Ideal.AssociatedGraded.mk J 1 ⟨r, by simpa using hr⟩) =
        Ideal.Quotient.mk (Ideal.span {u I J, v I J}) z := by
  constructor
  · intro r hr z hz
    unfold tensorToQuot
    erw [Algebra.TensorProduct.lift_tmul (S := R) (R := R), map_one, mul_one]
    conv =>
      lhs
      whnf
      arg 3
      change (Ideal.extendedReesAlgebra.quotientEquivAssociatedGraded I).symm
        (Ideal.AssociatedGraded.mk I 1 ⟨r, by simpa using hr⟩)
      rw [Ideal.extendedReesAlgebra.quotientEquivAssociatedGraded_symm_mk]
    let ι : ℤ →+ ℤ × ℤ := ⟨⟨fun n => (n,0), rfl⟩, fun a b => by ext <;> simp⟩
    let w := AddMonoidAlgebra.mapDomainAlgHom R R ι (LaurentPolynomial.C r * LaurentPolynomial.T 1)
    have hw : w = z.val := by
      unfold w
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single, hz]
      rfl
    have hm : w ∈ doubleExtRees I J := hw.symm ▸ z.property
    change Ideal.Quotient.mk (Ideal.span {u I J, v I J}) (⟨w,hm⟩ : doubleExtRees I J) = _
    exact congrArg _ (Subtype.ext hw)
  · intro r hr z hz
    unfold tensorToQuot
    erw [Algebra.TensorProduct.lift_tmul (S := R) (R := R), map_one, one_mul]
    conv =>
      lhs
      whnf
      arg 3
      change (Ideal.extendedReesAlgebra.quotientEquivAssociatedGraded J).symm
        (Ideal.AssociatedGraded.mk J 1 ⟨r, by simpa using hr⟩)
      rw [Ideal.extendedReesAlgebra.quotientEquivAssociatedGraded_symm_mk]
    let ι : ℤ →+ ℤ × ℤ := ⟨⟨fun n => (0,n), rfl⟩, fun a b => by ext <;> simp⟩
    let w := AddMonoidAlgebra.mapDomainAlgHom R R ι (LaurentPolynomial.C r * LaurentPolynomial.T 1)
    have hw : w = z.val := by
      unfold w
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single, hz]
      rfl
    have hm : w ∈ doubleExtRees I J := hw.symm ▸ z.property
    change Ideal.Quotient.mk (Ideal.span {u I J, v I J}) (⟨w,hm⟩ : doubleExtRees I J) = _
    exact congrArg _ (Subtype.ext hw)

end HodgeAtoms.Stack
