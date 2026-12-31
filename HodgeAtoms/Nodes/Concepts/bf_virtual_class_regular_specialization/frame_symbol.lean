module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_symbols

public section
open scoped TensorProduct
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a quotient point along a coefficient map kills both
parameters and reads scalars and second symbols from its tensor point. -/
theorem regularSpecialization_frameSymbol {R S F : Type} [CommRing R] [CommRing S] [CommRing F]
    (I J : Ideal R) (A B : Ideal S) (g : R →+* S)
    (α : doubleExtRees I J →+* doubleExtRees A B)
    (cg : ∀ z d, (α z).val.coeff d = g (z.val.coeff d))
    (p : (doubleExtRees A B ⧸ Ideal.span {u A B,v A B}) →+* F) :
    let y := p.comp (tensorToQuot A B).toRingHom
    let x := (p.comp (Ideal.Quotient.mk _)).comp α
    x (u I J) = 0 ∧ x (v I J) = 0 ∧
    (∀ r, x (algebraMap R _ r) = y (algebraMap S A.AssociatedGraded (g r) ⊗ₜ[S]
      (1 : B.AssociatedGraded))) ∧
    ∀ r (hr : g r ∈ B ^ 1) (z : doubleExtRees I J),
      z.val = AddMonoidAlgebra.single (0,1) r →
      x z = y ((1 : A.AssociatedGraded) ⊗ₜ[S] Ideal.AssociatedGraded.mk B 1 ⟨g r,hr⟩) := by
  intro y x
  have co (z : doubleExtRees I J) (d : ℤ × ℤ) (r : R) (hz : z.val = AddMonoidAlgebra.single d r) :
      (α z).val = AddMonoidAlgebra.single d (g r) := by
    ext e : 2
    rw [cg,hz]
    by_cases h : d = e <;> simp [AddMonoidAlgebra.coeff_single,h]
  refine ⟨?_,?_,?_,?_⟩
  · change p (Ideal.Quotient.mk _ (α (u I J))) = 0
    rw [show α (u I J) = u A B from Subtype.ext (by rw [co _ _ _ (u_val I J),map_one,u_val]),
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)),map_zero]
  · change p (Ideal.Quotient.mk _ (α (v I J))) = 0
    rw [show α (v I J) = v A B from Subtype.ext (by rw [co _ _ _ (v_val I J),map_one,v_val]),
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)),map_zero]
  · intro r
    change p (Ideal.Quotient.mk _ (α (algebraMap R _ r))) =
      p (tensorToQuot A B (algebraMap S A.AssociatedGraded (g r) ⊗ₜ[S] (1 : B.AssociatedGraded)))
    rw [show α (algebraMap R _ r) = algebraMap S (doubleExtRees A B) (g r) from
      Subtype.ext (co _ 0 r rfl), ← Algebra.TensorProduct.algebraMap_apply, AlgHom.commutes,
      ← Ideal.Quotient.mk_algebraMap]
  · intro r hr z hz
    exact congrArg p ((regularSpecialization_tensorSymbols A B).2 _ (by simpa using hr)
      (α z) (co _ _ _ hz)).symm
end HodgeAtoms.Stack
