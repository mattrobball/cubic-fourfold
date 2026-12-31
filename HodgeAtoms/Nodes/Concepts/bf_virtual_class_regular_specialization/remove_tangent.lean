module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Basis.VectorSpace

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- An ideal on a split affine bundle whose two inverse images agree on
the fibre square is pulled back from its restriction to the section. -/
theorem regularSpecialization_removeTangentSupport {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (σ : B →ₐ[A] A) (I : Ideal B)
    (h : I.map (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).toRingHom =
      I.map (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toRingHom) :
    (I.map σ.toRingHom).map (algebraMap A B) = I := by
  let e : B ⊗[A] B →ₐ[A] B := Algebra.TensorProduct.lift
    ((Algebra.ofId A B).comp σ) (AlgHom.id A B) (fun _ _ => Commute.all _ _)
  have hl : e.toRingHom.comp
      (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).toRingHom =
      (algebraMap A B).comp σ.toRingHom := by
    ext x
    change e (x ⊗ₜ[A] 1) = algebraMap A B (σ x)
    simp [e]
  have hr : e.toRingHom.comp
      (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toRingHom = RingHom.id B := by
    ext x
    change e (1 ⊗ₜ[A] x) = x
    simp [e]
  have he := congrArg (Ideal.map e.toRingHom) h
  rw [Ideal.map_map, Ideal.map_map, hl, hr, Ideal.map_id] at he
  rw [Ideal.map_map]
  exact he

/-- Descend a rational unit from an extension field when its two pullbacks
agree in a common overring of the tensor square. This does not require that
the rational function be defined on the zero section. -/
theorem regularSpecialization_removeTangentUnit {K L F : Type*} [Field K] [Field L]
    [Algebra K L] [CommRing F] (j : L ⊗[K] L →+* F) (hj : Function.Injective j)
    (u : Lˣ) (h : j (u.val ⊗ₜ[K] 1) = j (1 ⊗ₜ[K] u.val)) :
    ∃! v : Kˣ, Units.map (algebraMap K L).toMonoidHom v = u := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L)
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  have hr1 : r 1 = 1 := by
    simpa using LinearMap.congr_fun hr 1
  have he := congrArg (fun t => TensorProduct.lid K L (r.rTensor L t)) (hj h)
  have eq : algebraMap K L (r u.val) = u.val := by
    simpa only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hr1, one_smul,
      Algebra.smul_def, mul_one, map_one, one_mul] using he
  have hn : r u.val ≠ 0 := fun hz => u.ne_zero (eq.symm.trans (by rw [hz, map_zero]))
  refine ⟨Units.mk0 _ hn, Units.ext eq, fun v hv => ?_⟩
  apply Units.ext
  apply (algebraMap K L).injective
  exact (congrArg Units.val hv).trans eq.symm

end HodgeAtoms
