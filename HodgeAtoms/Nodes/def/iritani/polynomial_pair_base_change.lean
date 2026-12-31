module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.RingTheory.TensorProduct.AlgEquiv

public section

open scoped TensorProduct
open MvPolynomial

namespace HodgeAtoms

/-- Adjoining two central indeterminates gives scalar extension, even for
noncommutative coefficient algebras. -/
@[blueprint "polynomial_pair_base_change"]
theorem polynomialPairBaseChange {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] [Algebra (MvPolynomial Bool R) (Polynomial B)]
    [IsScalarTower R (MvPolynomial Bool R) (Polynomial B)]
    (i : A →ₐ[R] B) (e : Polynomial A ≃+* B)
    (hc : ∀ a, e (Polynomial.C a) = i a)
    (hl : algebraMap (MvPolynomial Bool R) (Polynomial B) (X true) = Polynomial.C (e Polynomial.X))
    (hz : algebraMap (MvPolynomial Bool R) (Polynomial B) (X false) = Polynomial.X) :
    IsBaseChange (MvPolynomial Bool R) (Polynomial.CAlgHom.comp i).toLinearMap := by
  let S := MvPolynomial Bool R
  let D := S ⊗[R] A
  let j : A →ₐ[R] D := Algebra.TensorProduct.includeRight
  let f : A →ₐ[R] Polynomial B := Polynomial.CAlgHom.comp i
  let φ : D →ₐ[S] Polynomial B := AlgHom.liftEquiv R S A (Polynomial B) f
  let u : Polynomial A →+* D := Polynomial.eval₂RingHom' j.toRingHom
    (algebraMap S D (X true)) (fun a => (Algebra.commutes _ _).symm)
  let v : B →+* D := u.comp e.symm.toRingHom
  let ψ : Polynomial B →+* D := Polynomial.eval₂RingHom' v
    (algebraMap S D (X false)) (fun b => (Algebra.commutes _ _).symm)
  have hv (p : Polynomial A) : v (e p) = u p := by simp [v]
  have hψC (b : B) : ψ (Polynomial.C b) = v b := by
    change Polynomial.eval₂ v (algebraMap S D (X false)) (Polynomial.C b) = _
    rw [Polynomial.eval₂_C]
  have hψX : ψ Polynomial.X = algebraMap S D (X false) := by
    change Polynomial.eval₂ v (algebraMap S D (X false)) Polynomial.X = _
    rw [Polynomial.eval₂_X]
  have hi (a : A) : ψ (Polynomial.C (i a)) = j a := by
    rw [← hc, hψC, hv]
    simp [u]
  have hs : ψ.comp (algebraMap S (Polynomial B)) = algebraMap S D := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ψ (algebraMap S (Polynomial B) (algebraMap R S r)) =
        algebraMap S D (algebraMap R S r)
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
        ← f.commutes, ← j.commutes]
      exact hi _
    · intro b
      rw [RingHom.comp_apply]
      cases b
      · rw [hz, hψX]
      · rw [hl, hψC, hv]
        simp [u]
  have hφ (a : A) : φ (j a) = Polynomial.C (i a) := by
    change φ (1 ⊗ₜ[R] a) = f a
    exact (AlgHom.liftEquiv_tmul f (1 : S) a).trans (one_smul S (f a))
  have hleft : Function.LeftInverse ψ φ := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul s a =>
      have hsa : s ⊗ₜ[R] a = algebraMap S D s * j a := by
        change _ = (s ⊗ₜ[R] (1 : A)) * (1 ⊗ₜ[R] a)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hsa, map_mul, φ.commutes, hφ, map_mul, hi, ← RingHom.comp_apply, hs]
  have hu : φ.toRingHom.comp u = Polynomial.C.comp e.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
      simpa [u, hc] using hφ a
    · simpa [u, hl] using (φ.commutes (X true)).trans hl
  have hright : φ.toRingHom.comp ψ = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro b
      obtain ⟨p, rfl⟩ := e.surjective b
      rw [RingHom.comp_apply, hψC, hv]
      exact DFunLike.congr_fun hu p
    · rw [RingHom.comp_apply, hψX]
      exact (φ.commutes (X false)).trans hz
  apply IsBaseChange.iff_liftEquiv_bijective.mpr
  exact ⟨hleft.injective, fun p => ⟨ψ p, DFunLike.congr_fun hright p⟩⟩

end HodgeAtoms
