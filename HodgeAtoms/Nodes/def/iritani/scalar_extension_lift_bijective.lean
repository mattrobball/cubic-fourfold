module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.TensorProduct.AlgEquiv

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The tensor lift for a second scalar extension coincides with the lift for the tower. -/
@[blueprint "scalar_extension_lift_bijective"]
theorem scalarExtensionLiftBijective {R S : Type*} (T : Type*) {A B : Type*}
    [CommSemiring R] [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] (f : A →ₐ[R] B) (hf : IsBaseChange S f.toLinearMap) :
    let j := Algebra.TensorProduct.includeRight (R := S) (A := T) (B := B)
    let k := (j.restrictScalars R).comp f
    Function.Bijective (Algebra.TensorProduct.lift (Algebra.ofId T (T ⊗[S] B)) k
      (fun t a => Algebra.commutes t (k a))) := by
  intro j k
  let g := Algebra.TensorProduct.lift (Algebra.ofId T (T ⊗[S] B)) k
    (fun t a => Algebra.commutes t (k a))
  have hg : ⇑g = ⇑(hf.cancelBaseChange T).symm := by
    funext x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul t a =>
      apply (hf.cancelBaseChange T).injective
      rw [LinearEquiv.apply_symm_apply]
      have ht : g (t ⊗ₜ[R] a) = t ⊗ₜ[S] (f a) := by
        change (t ⊗ₜ[S] (1 : B)) * ((1 : T) ⊗ₜ[S] f a) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [ht]
      exact hf.cancelBaseChange_tmul T t a
  exact (congrArg Function.Bijective hg).mpr (hf.cancelBaseChange T).symm.bijective

end HodgeAtoms
