module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.constant_term_ring_hom.exponent_zero_ring_hom

public section

open scoped BigOperators
namespace HodgeAtoms

/-- Splitting off the complex constant term gives a curve character for any exponential
satisfying the zero and addition laws on the augmentation ideal. -/
@[blueprint "divisor_character_of_exp_laws"]
theorem divisorCharacterOfExpLaws {σ M K Δ : Type*}
    [AddCommMonoid M] [Field K] [Algebra ℂ K] [AddCommMonoid Δ]
    (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β) (m : ℕ)
    (s : Fin m → MvPowerSeries σ (TauCeti.NovikovSeries K M energy))
    (c : Fin m → ℂ)
    (hc : ∀ i, (MvPowerSeries.coeff (0 : σ →₀ ℕ) (s i)).coeff 0 = algebraMap ℂ K (c i))
    (p : Fin m → Δ →+ ℂ)
    (Exp : MvPowerSeries σ (TauCeti.NovikovSeries K M energy) → MvPowerSeries σ (TauCeti.NovikovSeries K M energy))
    (hExp1 : Exp 0 = 1) (hExp2 : ∀ x y,
      (MvPowerSeries.coeff (0 : σ →₀ ℕ) x).coeff 0 = 0 →
      (MvPowerSeries.coeff (0 : σ →₀ ℕ) y).coeff 0 = 0 →
      Exp (x + y) = Exp x * Exp y) :
    let B := TauCeti.NovikovSeries K M energy
    let a (δ : Δ) : MvPowerSeries σ B :=
      ∑ i, s i * MvPowerSeries.C (algebraMap ℂ B (p i δ))
    let a₀ (δ : Δ) : ℂ := ∑ i, c i * p i δ
    let χ (δ : Δ) : MvPowerSeries σ B :=
      MvPowerSeries.C (algebraMap ℂ B (Complex.exp (a₀ δ))) *
        Exp (a δ - MvPowerSeries.C (algebraMap ℂ B (a₀ δ)))
    (∀ δ, TauCeti.NovikovSeries.coeff (MvPowerSeries.coeff (0 : σ →₀ ℕ)
        (a δ - MvPowerSeries.C (algebraMap ℂ B (a₀ δ)))) 0 = 0) ∧
      χ 0 = 1 ∧ ∀ δ δ', χ (δ + δ') = χ δ * χ δ' := by
  classical
  intro B a a₀ χ
  have hzero : ∀ δ, TauCeti.NovikovSeries.coeff (MvPowerSeries.coeff (0 : σ →₀ ℕ)
      (a δ - MvPowerSeries.C (algebraMap ℂ B (a₀ δ)))) 0 = 0 := by
    obtain ⟨q, hq⟩ := ESeries.exponentZeroRingHom (K := K) energy positive
    have hqs : ∀ x, q (MvPowerSeries.coeff (0 : σ →₀ ℕ) (s x)) = algebraMap ℂ K (c x) :=
      fun x => by rw [hq]; exact hc x
    have hqa : ∀ z : ℂ, q (algebraMap ℂ B z) = algebraMap ℂ K z := fun z => by
      rw [hq, TauCeti.NovikovSeries.algebraMap_apply, TauCeti.NovikovSeries.coeff_single_same]
    intro δ
    rw [← hq]
    simp only [a, a₀, map_sub, map_sum, MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_zero_C,
      map_mul, hqs, hqa, sub_self]
  refine ⟨hzero, ?_, ?_⟩
  · simp [χ, a, a₀, hExp1]
  · intro δ δ'
    have hsplit : a (δ + δ') - MvPowerSeries.C (algebraMap ℂ B (a₀ (δ + δ'))) =
        (a δ - MvPowerSeries.C (algebraMap ℂ B (a₀ δ))) +
          (a δ' - MvPowerSeries.C (algebraMap ℂ B (a₀ δ'))) := by
      simp only [a, a₀, map_add, mul_add, Finset.sum_add_distrib]
      ring
    have hexp : Complex.exp (a₀ (δ + δ')) = Complex.exp (a₀ δ) * Complex.exp (a₀ δ') := by
      rw [← Complex.exp_add]
      simp only [a₀, map_add, mul_add, Finset.sum_add_distrib]
    simp only [χ]
    rw [hsplit, hExp2 _ _ (hzero δ) (hzero δ'), hexp, map_mul, map_mul]
    ring

end HodgeAtoms
