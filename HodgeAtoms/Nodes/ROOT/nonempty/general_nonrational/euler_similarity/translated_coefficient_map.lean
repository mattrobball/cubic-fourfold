module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.divisor_character.formal_exp.novikov_exp

public section

open scoped MvPowerSeries.WithPiTopology

namespace HodgeAtoms

variable {M MY U J σ : Type} [AddCommMonoid M] [AddCommMonoid MY] [Fintype J]
  (ω : M →+ ℝ) (ωY : MY →+ ℝ)

local notation "B" => TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY
local notation "S" => MvPowerSeries σ B


/-- Positive target energy makes the exponential of the translated divisor remainder summable
when the full Laurent coefficient at the joint origin is the specified complex scalar. -/
theorem translatedDivisorExpSummable
    (positive : ∀ β : MY, β ≠ 0 → 0 < ωY β)
    (pairing : J → M →+ ℂ) (divisor : J → S) (constant : J → ℂ)
    (origin : ∀ j, (MvPowerSeries.constantCoeff (divisor j)).coeff 0 =
      algebraMap ℂ (LaurentSeries ℂ) (constant j)) :
    let coeffB := (algebraMap (LaurentSeries ℂ) B).comp (algebraMap ℂ (LaurentSeries ℂ))
    ∀ δ : M,
      let c : ℂ := ∑ j : J, constant j * pairing j δ
      let d : S := ∑ j : J, divisor j * (MvPowerSeries.C.comp coeffB) (pairing j δ)
      let remainder : S := d - (MvPowerSeries.C.comp coeffB) c
      Summable fun n : ℕ => NormedSpace.expSeries (LaurentSeries ℂ) S n (fun _ => remainder) := by
  intro coeffB δ c d remainder
  have hexp : (fun n : ℕ => NormedSpace.expSeries (LaurentSeries ℂ) S n (fun _ => remainder)) =
      fun n : ℕ => (n.factorial : LaurentSeries ℂ)⁻¹ • remainder ^ n :=
    funext fun n => NormedSpace.expSeries_apply_eq remainder n
  rw [hexp]
  refine novikovSummableWeightedPowers positive remainder ?_ _
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hd : (MvPowerSeries.constantCoeff d).coeff 0 = algebraMap ℂ (LaurentSeries ℂ) c := by
    simp only [d, c, map_sum, TauCeti.NovikovSeries.coeff_sum, map_mul, RingHom.comp_apply,
      MvPowerSeries.constantCoeff_C, coeffB, TauCeti.NovikovSeries.algebraMap_apply,
      TauCeti.NovikovSeries.coeff_mul_single_zero, Algebra.algebraMap_self, RingHom.id_apply, origin]
  simp only [remainder, map_sub, RingHom.comp_apply, MvPowerSeries.constantCoeff_C,
    TauCeti.NovikovSeries.coeff_sub, hd, coeffB, TauCeti.NovikovSeries.algebraMap_apply,
    TauCeti.NovikovSeries.coeff_single_same, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

end HodgeAtoms
