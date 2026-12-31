module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Polynomial.Eval.Defs
import Hironaka.Algebra.SymmetricAlgebra.Away

public section

open Polynomial

namespace HodgeAtoms

universe u

/-- The additive map `w ↦ C (ℓ w) * X` from `M` to `k[X]` is semilinear over `ev` when `ℓ` is:
its value at `a • w` is `C (ev a)` times its value at `w`. -/
theorem weightMap_semilinear {A M k : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    [CommRing k] (ev : A →+* k) (ℓ : M →+ k)
    (hℓ : ∀ (a : A) (w : M), ℓ (a • w) = ev a * ℓ w) :
    ∀ (a : A) (w : M), C (ℓ (a • w)) * X = C (ev a) * (C (ℓ w) * X) := by
  intro a w
  rw [hℓ, map_mul, mul_assoc]

/-- Scaling the linear function by a nonzero constant does not change the kernel of the
ring map to the polynomial ring. -/
theorem ker_symmetricAlgebra_weight_hom_eq {A M k : Type u} [CommRing A] [AddCommGroup M]
    [Module A M] [Field k] (ev : A →+* k) (ℓ : M → k) (c : k) (hc : c ≠ 0)
    (Φ Ψ : SymmetricAlgebra A M →+* k[X])
    (hΦa : ∀ a, Φ (algebraMap A (SymmetricAlgebra A M) a) = C (ev a))
    (hΦι : ∀ w, Φ (SymmetricAlgebra.ι A M w) = C (ℓ w) * X)
    (hΨa : ∀ a, Ψ (algebraMap A (SymmetricAlgebra A M) a) = C (ev a))
    (hΨι : ∀ w, Ψ (SymmetricAlgebra.ι A M w) = C (c * ℓ w) * X) :
    RingHom.ker Ψ = RingHom.ker Φ := by
  have hcomp : Ψ = (Polynomial.compRingHom (C c * X)).comp Φ := by
    apply SymmetricAlgebra.ringHom_ext_of_algebraMap
    · intro a
      rw [RingHom.comp_apply, hΦa, hΨa, Polynomial.coe_compRingHom_apply, C_comp]
    · intro w
      rw [RingHom.comp_apply, hΦι, hΨι, Polynomial.coe_compRingHom_apply, mul_comp, C_comp,
        X_comp, map_mul]
      ring
  have hinv : (C c * X : k[X]).comp (C c⁻¹ * X) = X := by
    rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have hinj : Function.Injective (Polynomial.compRingHom (C c * X : k[X])) := by
    refine Function.LeftInverse.injective (g := Polynomial.compRingHom (C c⁻¹ * X)) fun p => ?_
    rw [Polynomial.coe_compRingHom_apply, Polynomial.coe_compRingHom_apply, comp_assoc, hinv,
      comp_X]
  ext x
  rw [hcomp, RingHom.mem_ker, RingHom.mem_ker, RingHom.comp_apply]
  exact map_eq_zero_iff _ hinj

end HodgeAtoms
