module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Valuation.LocalSubring

public section

namespace HodgeAtoms.Stack

/-- A local overring of a Dedekind domain with the same fraction field is the localization
at the contraction of its maximal ideal, when that contraction is nonzero. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.stabilize_from_prestable_model.dedekind_local_overring_at_center"]
theorem dedekind_local_overring_at_center
    (A V L : Type*) [CommRing A] [IsDedekindDomain A]
    [CommRing V] [IsDomain V] [IsLocalRing V] [Field L]
    [Algebra A V] [Algebra A L] [Algebra V L] [IsScalarTower A V L]
    [IsFractionRing A L] [IsFractionRing V L]
    (hc : (IsLocalRing.maximalIdeal V).under A ≠ ⊥) :
    IsLocalization.AtPrime V ((IsLocalRing.maximalIdeal V).under A) := by
  let p := (IsLocalRing.maximalIdeal V).under A
  let T := Localization.AtPrime p
  have units (d : p.primeCompl) : IsUnit (algebraMap A V d) := not_not.mp d.property
  let f : T →ₐ[A] V := IsLocalization.liftAlgHom (f := Algebra.ofId A V) units
  have : IsLocalHom f.toRingHom := ⟨by
    intro x hx
    obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
    refine (IsLocalization.AtPrime.isUnit_mk'_iff T p a b).2 ?_
    intro ha
    have hu : IsUnit (f (IsLocalization.mk' T a b) * algebraMap A V b) := hx.mul (units b)
    rw [← f.commutes b, ← map_mul, IsLocalization.mk'_spec, f.commutes] at hu
    exact ha hu⟩
  let : Algebra T L := ((algebraMap V L).comp f.toRingHom).toAlgebra
  have : IsScalarTower A T L := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A L a = algebraMap V L (f (algebraMap A T a))
    rw [f.commutes, ← IsScalarTower.algebraMap_apply]
  have : IsFractionRing T L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl T L
  have : IsDiscreteValuationRing T :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hc T
  have h := bijective_rangeRestrict_comp_of_valuationRing f.toRingHom (algebraMap V L) rfl
  have hinj : Function.Injective (algebraMap V L).rangeRestrict :=
    fun _ _ eq => IsFractionRing.injective V L (congrArg Subtype.val eq)
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      exact h.1 (congrArg (algebraMap V L).rangeRestrict eq)
    · intro y
      obtain ⟨x, hx⟩ := h.2 ((algebraMap V L).rangeRestrict y)
      exact ⟨x, hinj hx⟩
  exact IsLocalization.isLocalization_of_algEquiv p.primeCompl (AlgEquiv.ofBijective f bij)

end HodgeAtoms.Stack
