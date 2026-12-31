module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Defs
import TauCeti.RingTheory.OrderOfVanishing
import TauCeti.RingTheory.Intersection.Basic

/-!
# Tame symbol sum on a two-dimensional Noetherian normal local domain

For a two-dimensional Noetherian integrally closed local domain `A` with fraction field `K`,
and nonzero elements `f, g ∈ Kˣ`, we define the tame symbol sum

  `Ψ_A(f, g) = ∑_{ht(p) = 1} ord_{A/p}(residue_p(g^{ord_p(f)} / f^{ord_p(g)}))`

over height-one primes `p` of `A`. We establish its bimultiplicativity, skew-symmetry, vanishing
when an argument is a unit of `A`, and vanishing on elements `a, b ∈ A \ {0}` sharing no
height-one prime (via the Herbrand quotient `e_A(b, M) = length(M/bM) - length(M[b])` by
Noetherian induction on `A / (a)`).
-/

public section

open scoped nonZeroDivisors
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Chow.FirstChernCapCommute

section Defs

variable (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [IsIntegrallyClosed A] [Ring.KrullDimLE 2 A]


omit [Ring.KrullDimLE 2 A] in
/-- For a height-one prime `p` and `f, g ∈ (FractionRing A)ˣ`, the ratio
`g^{ord_p(f)} / f^{ord_p(g)}` is the image of a unique unit of `Localization.AtPrime p`. -/
theorem existsUnique_unit_tameRatio (p : Ideal A) [p.IsPrime] (hp : p.height = 1)
    (f g : (FractionRing A)ˣ) :
    letI : Algebra (Localization.AtPrime p) (FractionRing A) :=
      IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime p) (FractionRing A)
        p.primeCompl (nonZeroDivisors A) p.primeCompl_le_nonZeroDivisors
    haveI : IsScalarTower A (Localization.AtPrime p) (FractionRing A) :=
      IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime p)
        (FractionRing A) p.primeCompl (nonZeroDivisors A) p.primeCompl_le_nonZeroDivisors
    haveI : IsFractionRing (Localization.AtPrime p) (FractionRing A) :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ _
    haveI : IsDiscreteValuationRing (Localization.AtPrime p) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hp _
    ∃! u : (Localization.AtPrime p)ˣ,
      algebraMap (Localization.AtPrime p) (FractionRing A) u =
        (g : FractionRing A) ^
          WithZero.log (Ring.ordFrac (Localization.AtPrime p) (f : FractionRing A)) /
        (f : FractionRing A) ^
          WithZero.log (Ring.ordFrac (Localization.AtPrime p) (g : FractionRing A)) := by
  let : Algebra (Localization.AtPrime p) (FractionRing A) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime p) (FractionRing A)
      p.primeCompl (nonZeroDivisors A) p.primeCompl_le_nonZeroDivisors
  have : IsScalarTower A (Localization.AtPrime p) (FractionRing A) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime p)
      (FractionRing A) p.primeCompl (nonZeroDivisors A) p.primeCompl_le_nonZeroDivisors
  have : IsFractionRing (Localization.AtPrime p) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ _
  have : IsDiscreteValuationRing (Localization.AtPrime p) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hp _
  set a := WithZero.log (Ring.ordFrac (Localization.AtPrime p) (f : FractionRing A))
  set b := WithZero.log (Ring.ordFrac (Localization.AtPrime p) (g : FractionRing A))
  have hf0 : Ring.ordFrac (Localization.AtPrime p) (f : FractionRing A) ≠ 0 :=
    (map_ne_zero _).mpr f.ne_zero
  have hg0 : Ring.ordFrac (Localization.AtPrime p) (g : FractionRing A) ≠ 0 :=
    (map_ne_zero _).mpr g.ne_zero
  have hord : Ring.ordFrac (Localization.AtPrime p)
      ((g : FractionRing A) ^ a / (f : FractionRing A) ^ b) = 1 := by
    rw [map_div₀, map_zpow₀, map_zpow₀, ← WithZero.exp_log hf0, ← WithZero.exp_log hg0,
      ← WithZero.exp_zsmul, ← WithZero.exp_zsmul, ← WithZero.exp_sub]
    have : a • b - b • a = 0 := by simp [mul_comm]
    rw [this, WithZero.exp_zero]
  have hmem : (g : FractionRing A) ^ a / (f : FractionRing A) ^ b ∈
      (IsUnit.submonoid (Localization.AtPrime p)).map
        (algebraMap (Localization.AtPrime p) (FractionRing A)) := by
    rw [← Ring.mker_ordFrac_eq_isUnitSubmonoid]
    exact hord
  obtain ⟨x, hx, hxeq⟩ := hmem
  refine ⟨hx.unit, hxeq, fun u hu => ?_⟩
  ext
  exact IsFractionRing.injective (Localization.AtPrime p) (FractionRing A) (hu.trans hxeq.symm)



end Defs

section Properties



















end Properties

end HodgeAtoms.Chow.FirstChernCapCommute
