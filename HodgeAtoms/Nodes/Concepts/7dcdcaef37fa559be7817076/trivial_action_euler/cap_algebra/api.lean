module

public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.biprod
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

/-- Capping with the pullback of a coefficient class is scalar multiplication by that
coefficient in the localized ring. -/
theorem localizedEquivariantChowCap_coefficientMap (X : AffineEquivariantDMStack k r)
    (c : EquivariantChowCoefficients.{u} r) (z : LocalizedEquivariantChow X) :
    localizedEquivariantChowCap X (equivariantChowCoefficientMap X c) z =
      algebraMap (EquivariantChowCoefficients.{u} r)
        (Localization (equivariantChowDenominators.{u} r)) c • z := by
  induction z using LocalizedEquivariantChow.inductionOn with
  | tmul b x =>
      rw [localizedEquivariantChowCap_tmul]
      let _ := Module.compHom (equivariantChowTotalModule X)
        ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
      have hsmul : (equivariantOpCap X (equivariantChowCoefficientMap X c) x :
          equivariantChowTotalModule X) = c • x := rfl
      rw [hsmul]
      show LocalizedEquivariantChow.tmul X b (c • x) = _
      rw [LocalizedEquivariantChow.tmul, LocalizedEquivariantChow.tmul]
      symm
      calc (algebraMap (EquivariantChowCoefficients.{u} r)
            (Localization (equivariantChowDenominators.{u} r)) c) •
            (b ⊗ₜ[EquivariantChowCoefficients.{u} r] x)
          = ((algebraMap (EquivariantChowCoefficients.{u} r)
              (Localization (equivariantChowDenominators.{u} r)) c) •
              b) ⊗ₜ[EquivariantChowCoefficients.{u} r] x :=
            TensorProduct.smul_tmul' _ _ _
        _ = (c • b) ⊗ₜ[EquivariantChowCoefficients.{u} r] x := by
            rw [IsScalarTower.algebraMap_smul (R := EquivariantChowCoefficients.{u} r)
              (A := Localization (equivariantChowDenominators.{u} r)) c b]
        _ = b ⊗ₜ[EquivariantChowCoefficients.{u} r] (c • x) :=
            TensorProduct.smul_tmul c b x
  | add z₁ z₂ ih₁ ih₂ =>
      rw [map_add, ih₁, ih₂, smul_add]

/-- Cap after localization by the unit class is the identity. -/
theorem localizedEquivariantChowCap_one (X : AffineEquivariantDMStack k r) :
    localizedEquivariantChowCap X 1 = 1 := by
  apply LinearMap.ext
  intro z
  induction z using LocalizedEquivariantChow.inductionOn with
  | tmul b x =>
      rw [localizedEquivariantChowCap_tmul]
      change LocalizedEquivariantChow.tmul X b (equivariantOpCap X 1 x) =
        LocalizedEquivariantChow.tmul X b x
      rw [show equivariantOpCap X (1 : equivariantOperationalChowRing X) =
        1 from map_one (equivariantOpCap X)]
      rfl
  | add z₁ z₂ ih₁ ih₂ =>
      rw [map_add, ih₁, ih₂, map_add]

/-- A character generator of a nonzero character is a unit in the localized coefficient
ring. -/
theorem isUnit_algebraMap_characterGenerator
    {χ : ULift.{u} (Fin r) →₀ ℤ} (hχ : χ ≠ 0) :
    IsUnit (algebraMap (EquivariantChowCoefficients.{u} r)
      (Localization (equivariantChowDenominators.{u} r))
      (equivariantChowCharacterGenerator (r := r) χ)) := by
  have hm : equivariantChowCharacterGenerator (r := r) χ ∈ equivariantChowDenominators.{u} r :=
    Submonoid.subset_closure ⟨χ, hχ, rfl⟩
  exact IsLocalization.map_units (Localization (equivariantChowDenominators.{u} r))
    ⟨_, hm⟩

/-- Cap by an operational class which is a unit is a unit of the localized endomorphism
ring. -/
theorem isUnit_localizedEquivariantChowCap_of_isUnit (X : AffineEquivariantDMStack k r)
    {a : equivariantOperationalChowRing X} (ha : IsUnit a) :
    IsUnit (localizedEquivariantChowCap X a) := by
  let f : equivariantOperationalChowRing X →*
      Module.End (Localization (equivariantChowDenominators.{u} r))
        (LocalizedEquivariantChow X) :=
    { toFun := fun x => localizedEquivariantChowCap X x
      map_one' := localizedEquivariantChowCap_one X
      map_mul' := fun x y => localizedEquivariantChowCap_mul X x y }
  obtain ⟨u, rfl⟩ := ha
  exact (Units.map f u).isUnit

/-- Cap after localization is additive in the operational class. -/
theorem localizedEquivariantChowCap_add (X : AffineEquivariantDMStack k r)
    (a b : equivariantOperationalChowRing X) :
    localizedEquivariantChowCap X (a + b) =
      localizedEquivariantChowCap X a + localizedEquivariantChowCap X b := by
  apply LinearMap.ext
  intro z
  induction z using LocalizedEquivariantChow.inductionOn with
  | tmul coeff x =>
      rw [localizedEquivariantChowCap_tmul, LinearMap.add_apply,
        localizedEquivariantChowCap_tmul, localizedEquivariantChowCap_tmul,
        map_add (equivariantOpCap X) a b, LinearMap.add_apply,
        LocalizedEquivariantChow.tmul_add]
  | add z₁ z₂ ih₁ ih₂ =>
      rw [map_add (localizedEquivariantChowCap X (a + b)),
        map_add (localizedEquivariantChowCap X a + localizedEquivariantChowCap X b),
        ih₁, ih₂]

/-- Cap after localization by zero is zero. -/
theorem localizedEquivariantChowCap_zero (X : AffineEquivariantDMStack k r) :
    localizedEquivariantChowCap X (0 : equivariantOperationalChowRing X) = 0 := by
  have h : localizedEquivariantChowCap X (0 + 0 : equivariantOperationalChowRing X) =
      localizedEquivariantChowCap X 0 + localizedEquivariantChowCap X 0 :=
    localizedEquivariantChowCap_add X 0 0
  rw [zero_add] at h
  have h1 : localizedEquivariantChowCap X (0 : equivariantOperationalChowRing X) + 0 =
      localizedEquivariantChowCap X 0 + localizedEquivariantChowCap X 0 := by
    rw [add_zero]; exact h
  exact (add_left_cancel h1).symm

/-- A nilpotent operational class caps to a nilpotent localized endomorphism. -/
theorem isNilpotent_localizedEquivariantChowCap (X : AffineEquivariantDMStack k r)
    {a : equivariantOperationalChowRing X} (ha : IsNilpotent a) :
    IsNilpotent (localizedEquivariantChowCap X a) := by
  obtain ⟨k, hk⟩ := ha
  refine ⟨k, ?_⟩
  have hpow : ∀ n : ℕ, (localizedEquivariantChowCap X a) ^ n =
      localizedEquivariantChowCap X (a ^ n) := by
    intro n
    induction n with
    | zero => exact (localizedEquivariantChowCap_one X).symm
    | succ n ih =>
        rw [pow_succ', ih, pow_succ']
        exact (localizedEquivariantChowCap_mul X _ _).symm
  rw [hpow k, hk, localizedEquivariantChowCap_zero]

/-- Cap by one plus a nilpotent operational class is a unit of the localized endomorphism
ring. -/
theorem isUnit_localizedEquivariantChowCap_one_add_of_isNilpotent (X : AffineEquivariantDMStack k r)
    {n : equivariantOperationalChowRing X} (hn : IsNilpotent n) :
    IsUnit (localizedEquivariantChowCap X (1 + n)) := by
  rw [localizedEquivariantChowCap_add, localizedEquivariantChowCap_one]
  exact IsNilpotent.isUnit_one_add (isNilpotent_localizedEquivariantChowCap X hn)

end HodgeAtoms.Stack
