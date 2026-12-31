module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_symbols
import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesQuot.api

public section
open scoped TensorProduct
open MvPolynomial Ideal.AssociatedGraded
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

set_option backward.isDefEq.respectTransparency false in
/-- A stabilized deformation point over the origin with the specified old and new
symbols induces the prescribed point on the tensor product of the normal cones. -/
theorem regularSpecialization_reesInduces {R F τ : Type} [CommRing R] [CommRing F]
    (I J : Ideal R) (E G : Ideal (MvPolynomial τ R))
    (hE : I.map C = E) (hG : J.map C ⊔ Ideal.span (Set.range X) = G)
    (b : doubleExtRees I J →+* doubleExtRees E G)
    (cb : ∀ r i, (b r).val.coeff i = C (r.val.coeff i))
    (q : doubleExtRees E G →+* F) (hu : q (u E G) = 0) (hv : q (v E G) = 0)
    (y : (E.AssociatedGraded ⊗[MvPolynomial τ R] G.AssociatedGraded) →+* F)
    (base : ∀ r : R, q (b (algebraMap R _ r)) =
      y (algebraMap (MvPolynomial τ R) E.AssociatedGraded (C r) ⊗ₜ[MvPolynomial τ R] (1 : G.AssociatedGraded)))
    (left : ∀ r ∈ I, ∀ z : doubleExtRees I J, z.val = AddMonoidAlgebra.single (1,0) r →
      ∀ h : C r ∈ E ^ 1, q (b z) = y (mk E 1 ⟨C r,h⟩ ⊗ₜ[MvPolynomial τ R] (1 : G.AssociatedGraded)))
    (right : ∀ r ∈ J, ∀ z : doubleExtRees I J, z.val = AddMonoidAlgebra.single (0,1) r →
      ∀ h : C r ∈ G ^ 1, q (b z) = y ((1 : E.AssociatedGraded) ⊗ₜ[MvPolynomial τ R] mk G 1 ⟨C r,h⟩))
    (vars : ∀ i, ∀ z : doubleExtRees E G, z.val = AddMonoidAlgebra.single (0,1) (X i) →
      ∀ h : X i ∈ G ^ 1, q z = y ((1 : E.AssociatedGraded) ⊗ₜ[MvPolynomial τ R] mk G 1 ⟨X i,h⟩)) :
    ∃ p : (doubleExtRees E G ⧸ Ideal.span {u E G, v E G}) →+* F,
      p.comp (Ideal.Quotient.mk _) = q ∧ p.comp (tensorToQuot E G).toRingHom = y := by
  let K := Ideal.span {u E G, v E G}
  have hk : K ≤ RingHom.ker q := by
    refine Ideal.span_le.mpr ?_
    rintro r (rfl | h)
    · exact hu
    · rw [Set.mem_singleton_iff] at h
      exact h.symm ▸ hv
  let p := Ideal.Quotient.lift K q hk
  have sym (a : doubleExtRees I J) (d : ℤ × ℤ) (r : R)
      (ha : a.val = AddMonoidAlgebra.single d r) :
      (b a).val = AddMonoidAlgebra.single d (C r) := by
    ext l : 2
    rw [cb, ha]
    by_cases hd : d = l <;> simp [AddMonoidAlgebra.coeff_single, hd]
  refine ⟨p, rfl, regularSpecialization_gradedSymbols I J E G hE hG _ _ ?_ ?_ ?_ ?_⟩
  · intro r
    have eq : b (algebraMap R _ r) = algebraMap (MvPolynomial τ R) _ (C r) :=
      Subtype.ext (sym _ 0 r rfl)
    rw [RingHom.comp_apply, ← Algebra.TensorProduct.algebraMap_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, AlgHom.commutes, ← Ideal.Quotient.mk_algebraMap, ← eq]
    exact base r
  · intro r hr h
    let z := mono I J (1,0) r (by simpa using hr)
    have hz : z.val = AddMonoidAlgebra.single (1,0) r := mono_val _ _ _ _ _
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      (regularSpecialization_tensorSymbols E G).1 _ (by simpa using h) (b z) (sym z _ _ hz)]
    exact left r hr z hz h
  · intro r hr h
    let z := mono I J (0,1) r (by simpa using hr)
    have hz : z.val = AddMonoidAlgebra.single (0,1) r := mono_val _ _ _ _ _
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      (regularSpecialization_tensorSymbols E G).2 _ (by simpa using h) (b z) (sym z _ _ hz)]
    exact right r hr z hz h
  · intro i h
    let z := mono E G (0,1) (X i) (by simpa using h)
    have hz : z.val = AddMonoidAlgebra.single (0,1) (X i) := mono_val _ _ _ _ _
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      (regularSpecialization_tensorSymbols E G).2 _ (by simpa using h) z hz]
    exact vars i z hz h

end HodgeAtoms.Stack
