module

import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter
public import TauCeti.RingTheory.RegularLocalRing.Basic
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms.Stack.LocalizedEquivariantChow

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "CH" X:max => (equivariantChowTotalModule X : Type _)

/-- Addition on localized Chow homology is the addition of the scalar extension. -/
@[no_expose]
instance instAddCommGroup (X : AffineEquivariantDMStack k r) :
    AddCommGroup (LocalizedEquivariantChow X) := by
  letI := Module.compHom (CH X)
    ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  exact TensorProduct.addCommGroup (R := EquivariantChowCoefficients.{u} r)
    (M := Localization (equivariantChowDenominators.{u} r)) (N := CH X)

/-- Localized coefficients act on the coefficient factor of the scalar extension. -/
@[no_expose]
instance instModule (X : AffineEquivariantDMStack k r) :
    Module (Localization (equivariantChowDenominators.{u} r)) (LocalizedEquivariantChow X) := by
  letI := Module.compHom (CH X)
    ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  exact TensorProduct.leftModule (R := EquivariantChowCoefficients.{u} r)
    (R'' := Localization (equivariantChowDenominators.{u} r))
    (M := Localization (equivariantChowDenominators.{u} r)) (N := CH X)

/-- A pure tensor of a localized coefficient and a total equivariant Chow class. -/
def tmul (X : AffineEquivariantDMStack k r)
    (a : Localization (equivariantChowDenominators.{u} r)) (x : CH X) :
    LocalizedEquivariantChow X := by
  letI := Module.compHom (CH X)
    ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  exact a ⊗ₜ[EquivariantChowCoefficients.{u} r] x

/-- A property of localized classes follows from the pure-tensor case and closure under addition. -/
@[elab_as_elim, induction_eliminator]
theorem inductionOn {X : AffineEquivariantDMStack k r}
    {motive : LocalizedEquivariantChow X → Prop} (z : LocalizedEquivariantChow X)
    (tmul : ∀ a x, motive (LocalizedEquivariantChow.tmul X a x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z := by
  let _ := Module.compHom (CH X)
    ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  exact TensorProduct.inductionOn z tmul add

/-- Extend a linear map for the cap-induced coefficient actions to localized homology. -/
def baseChange (X Y : AffineEquivariantDMStack k r) :
    letI := Module.compHom (CH X)
      ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
    letI := Module.compHom (CH Y)
      ((equivariantOpCap Y).comp (equivariantChowCoefficientMap Y)).toRingHom
    (CH X →ₗ[EquivariantChowCoefficients.{u} r] CH Y) →
      (LocalizedEquivariantChow X →ₗ[Localization (equivariantChowDenominators.{u} r)]
        LocalizedEquivariantChow Y) := by
  intro f
  letI := Module.compHom (CH X)
    ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  letI := Module.compHom (CH Y)
    ((equivariantOpCap Y).comp (equivariantChowCoefficientMap Y)).toRingHom
  exact f.baseChange (Localization (equivariantChowDenominators.{u} r))

/-- Scalar extension applies the original map to the homology factor of a pure tensor. -/
theorem baseChange_tmul (X Y : AffineEquivariantDMStack k r) :
    letI := Module.compHom (CH X)
      ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
    letI := Module.compHom (CH Y)
      ((equivariantOpCap Y).comp (equivariantChowCoefficientMap Y)).toRingHom
    ∀ (f : CH X →ₗ[EquivariantChowCoefficients.{u} r] CH Y)
      (a : Localization (equivariantChowDenominators.{u} r)) (x : CH X),
      baseChange X Y f (tmul X a x) = tmul Y a (f x) := by
  intro f a x
  let _ := Module.compHom (CH X)
    ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  let _ := Module.compHom (CH Y)
    ((equivariantOpCap Y).comp (equivariantChowCoefficientMap Y)).toRingHom
  exact LinearMap.baseChange_tmul f a x

end HodgeAtoms.Stack.LocalizedEquivariantChow

namespace HodgeAtoms.Stack.LocalizedEquivariantChow

/-- A pure tensor with zero total class is zero. -/
theorem tmul_zero {k : Type u} [Field k] {r : ℕ} (X : AffineEquivariantDMStack k r)
    (a : Localization (equivariantChowDenominators.{u} r)) :
    tmul X a (0 : equivariantChowTotalModule X) = 0 := by
  let _ := Module.compHom (equivariantChowTotalModule X)
    ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  exact TensorProduct.tmul_zero (R := EquivariantChowCoefficients.{u} r) (M := Localization (equivariantChowDenominators.{u} r)) (N := equivariantChowTotalModule X) a

/-- A pure tensor is additive in the total class. -/
theorem tmul_add {k : Type u} [Field k] {r : ℕ} (X : AffineEquivariantDMStack k r)
    (a : Localization (equivariantChowDenominators.{u} r))
    (x y : equivariantChowTotalModule X) :
    tmul X a (x + y) = tmul X a x + tmul X a y := by
  let _ := Module.compHom (equivariantChowTotalModule X)
    ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  exact TensorProduct.tmul_add a x y

/-- Scaling the localized coefficient by an algebra-mapped scalar is capping the total
class by the corresponding coefficient operator. This is the only step of the
localization-of-nilpotent-denominator argument that needs the tensor relation; it is
split out here because the bodies are not exposed outside this file. -/
theorem tmul_algebraMap {k : Type u} [Field k] {r : ℕ} (X : AffineEquivariantDMStack k r)
    (c : EquivariantChowCoefficients.{u} r)
    (b : Localization (equivariantChowDenominators.{u} r)) (x : equivariantChowTotalModule X) :
    tmul X (algebraMap (EquivariantChowCoefficients.{u} r)
        (Localization (equivariantChowDenominators.{u} r)) c * b) x =
      tmul X b (equivariantOpCap X (equivariantChowCoefficientMap X c) x : equivariantChowTotalModule X) := by
  let _ := Module.compHom (equivariantChowTotalModule X)
    ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  show (algebraMap (EquivariantChowCoefficients.{u} r)
        (Localization (equivariantChowDenominators.{u} r)) c * b) ⊗ₜ[EquivariantChowCoefficients.{u} r] x =
      b ⊗ₜ[EquivariantChowCoefficients.{u} r] (equivariantOpCap X (equivariantChowCoefficientMap X c) x)
  rw [← Algebra.smul_def]
  exact TensorProduct.smul_tmul c b x

end HodgeAtoms.Stack.LocalizedEquivariantChow
