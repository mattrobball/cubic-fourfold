module
public import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesQuot.api
public section
open scoped TensorProduct
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_reesSymbols {R F : Type} [CommRing R] [CommRing F]
    (I J : Ideal R) (x : doubleExtRees I J →+* F) (hu : x (u I J) = 0) (hv : x (v I J) = 0) :
    ∃ (a : I.AssociatedGraded →+* F) (b : J.AssociatedGraded →+* F),
      a.comp (algebraMap R _) = x.comp (algebraMap R _) ∧
      b.comp (algebraMap R _) = x.comp (algebraMap R _) ∧
      (∀ (r : R) (hr : r ∈ I ^ 1) (z : doubleExtRees I J),
        z.val = AddMonoidAlgebra.single (1,0) r → a (Ideal.AssociatedGraded.mk I 1 ⟨r,hr⟩) = x z) ∧
      ∀ (r : R) (hr : r ∈ J ^ 1) (z : doubleExtRees I J),
        z.val = AddMonoidAlgebra.single (0,1) r → b (Ideal.AssociatedGraded.mk J 1 ⟨r,hr⟩) = x z := by
  let L := Ideal.span {u I J,v I J}
  have hl : L ≤ RingHom.ker x := by
    refine Ideal.span_le.mpr ?_
    rintro r (rfl | h)
    · exact hu
    · rw [Set.mem_singleton_iff] at h
      exact h.symm ▸ hv
  let p := Ideal.Quotient.lift L x hl
  let t := p.comp (tensorToQuot I J).toRingHom
  refine ⟨t.comp Algebra.TensorProduct.includeLeftRingHom,
    t.comp Algebra.TensorProduct.includeRight.toRingHom,?_,?_,?_,?_⟩
  · apply RingHom.ext
    intro r
    change p (tensorToQuot I J (algebraMap R _ r ⊗ₜ[R] (1 : J.AssociatedGraded))) = _
    rw [← Algebra.TensorProduct.algebraMap_apply,AlgHom.commutes,← Ideal.Quotient.mk_algebraMap]
    rfl
  · apply RingHom.ext
    intro r
    change p (tensorToQuot I J ((1 : I.AssociatedGraded) ⊗ₜ[R] algebraMap R _ r)) = _
    rw [← Algebra.TensorProduct.algebraMap_apply',AlgHom.commutes,← Ideal.Quotient.mk_algebraMap]
    rfl
  · intro r hr z hz
    exact congrArg p ((regularSpecialization_tensorSymbols I J).1 r (by simpa using hr) z hz)
  · intro r hr z hz
    exact congrArg p ((regularSpecialization_tensorSymbols I J).2 r (by simpa using hr) z hz)
end HodgeAtoms.Stack
