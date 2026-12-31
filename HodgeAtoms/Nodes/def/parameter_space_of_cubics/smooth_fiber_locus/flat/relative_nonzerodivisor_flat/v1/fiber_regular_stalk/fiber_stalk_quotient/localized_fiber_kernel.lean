module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

/-!
# Kernel of the localized inclusion into a residue-field fiber

The algebra structure encodes the arbitrary unital ring homomorphism from `R` to `T`.
Compatibility of the fiber quotient equivalence with this inclusion is proved on `T`
and then extended to its prime localization.
-/

public section

open Algebra TensorProduct

namespace HodgeAtoms

@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient.localized_fiber_kernel"]
theorem localized_fiber_kernel
    {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    (p : Ideal R) [p.IsPrime] (r : Ideal (p.Fiber T)) [r.IsPrime]
    (hp : p = (r.comap (includeRight : T →ₐ[R] p.Fiber T)).comap (algebraMap R T)) :
    RingHom.ker (Localization.localRingHom
      (r.comap (includeRight : T →ₐ[R] p.Fiber T)) r includeRight.toRingHom rfl) =
    Ideal.map (Localization.localRingHom p
      (r.comap (includeRight : T →ₐ[R] p.Fiber T)) (algebraMap R T) hp)
      (IsLocalRing.maximalIdeal (Localization.AtPrime p)) := by
  let q := r.comap (includeRight : T →ₐ[R] p.Fiber T)
  let Tq := Localization.AtPrime q
  let Dr := Localization.AtPrime r
  let J := (p.map (algebraMap R T)).map (algebraMap T Tq)
  let i := Localization.localRingHom q r
    (includeRight : T →ₐ[R] p.Fiber T).toRingHom rfl
  let e : Dr ≃ₐ[R] Tq ⧸ J := Ideal.Fiber.algEquivAux₂ p r
  have he (t : T) :
      e (algebraMap (p.Fiber T) Dr (includeRight t)) =
        Ideal.Quotient.mk J (algebraMap T Tq t) := by
    let : Algebra T (p.Fiber T) := Algebra.TensorProduct.rightAlgebra
    change e (algebraMap (p.Fiber T) Dr (algebraMap T (p.Fiber T) t)) = _
    rw [← IsScalarTower.algebraMap_apply T (p.Fiber T) Dr]
    dsimp [e, Ideal.Fiber.algEquivAux₂]
    rw [AlgEquiv.commutes]
    rw [IsScalarTower.algebraMap_apply T (T ⧸ p.map (algebraMap R T))]
    rw [AlgEquiv.commutes]
    rfl
  have hcompat : e.toRingHom.comp i = Ideal.Quotient.mk J := by
    apply IsLocalization.ringHom_ext q.primeCompl
    ext t
    change e (i (algebraMap T Tq t)) = _
    rw [show i (algebraMap T Tq t) =
      algebraMap (p.Fiber T) Dr (includeRight t) from
        Localization.localRingHom_to_map q r includeRight.toRingHom rfl t]
    exact he t
  have hker : RingHom.ker i = J := by
    ext x
    change i x = 0 ↔ x ∈ J
    rw [← e.injective.eq_iff, map_zero]
    change (e.toRingHom.comp i) x = 0 ↔ x ∈ J
    rw [hcompat, Ideal.Quotient.eq_zero_iff_mem]
  change RingHom.ker i = _
  rw [hker, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
  change J = p.map ((Localization.localRingHom p q (algebraMap R T) hp).comp
    (algebraMap R (Localization.AtPrime p)))
  dsimp [J]
  rw [Ideal.map_map]
  congr 1
  ext x
  simp only [RingHom.comp_apply, Localization.localRingHom_to_map]
  rfl

end HodgeAtoms
