module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open Finset TauCeti

namespace HodgeAtoms.SourceMapInjective



variable {H X : Type*} [AddCommMonoid H] [DecidableEq X] {m : ℕ}

/-- The coefficient at the multi-index `v` of the exponential `exp (∑ i, (ℓ i β) d_i)`. -/
noncomputable def expCoeff {R : Type*} [CommRing R] [Algebra ℚ R] (ℓ : Fin m → H →+ R)
    (v : Fin m →₀ ℕ) (β : H) : R :=
  ∏ i, (ℓ i β) ^ (v i) * PowerSeries.coeff (v i) (PowerSeries.exp R)





variable {eH : H →+ ℝ}

/-- The coefficient series of the substitution at bulk exponent `u` and divisor exponent `v`:
its coefficient at `β` is `𝔮 ^ (-D · β)` times the bulk coefficient and the exponential. -/
noncomputable def substCoeff (N : ℕ) (d : H →+ ℤ) (ℓ : Fin m → H →+ ℚ)
    (a : NovikovSeries (MvPowerSeries X ℂ) H eH) (u : X →₀ ℕ) (v : Fin m →₀ ℕ) :
    NovikovSeries (LaurentSeries ℂ) H eH where
  coeff β := HahnSeries.single ((N : ℤ) * d β)
    (MvPowerSeries.coeff u (a.coeff β) *
      expCoeff (fun i => (algebraMap ℚ ℂ).toAddMonoidHom.comp (ℓ i)) v β)
  finite_lt C := (a.finite_lt C).subset fun β hβ =>
    ⟨fun h => hβ.1 (by simp [h]), hβ.2⟩




end HodgeAtoms.SourceMapInjective
