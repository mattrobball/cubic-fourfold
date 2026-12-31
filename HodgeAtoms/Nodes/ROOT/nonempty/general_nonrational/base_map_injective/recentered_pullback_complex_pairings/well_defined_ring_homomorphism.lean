module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.divisor_character.formal_exp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.well_defined_ring_homomorphism.exponential_weight_character.positive_energy_formal_exponential_character
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.EuclideanDomain.Field
public import Mathlib.RingTheory.MvPowerSeries.Rename

public section

open MvPowerSeries

@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.well_defined_ring_homomorphism.exponential_weight_character"]
theorem exponential_weight_character
    {M K : Type*} [AddCommMonoid M] [Field K] [Algebra ℂ K]
    (energy : M →+ ℝ)
    (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    (finite_energy_sublevels : ∀ E : ℝ, {β : M | energy β ≤ E}.Finite)
    (n : ℕ)
    (d₀ : Fin n → TauCeti.NovikovSeries K M energy)
    (a : Fin n → ℂ)
    (constant_terms : ∀ i : Fin n,
      (d₀ i).coeff 0 = algebraMap ℂ K (a i))
    (c : Fin n → M →+ ℂ) :
    letI : CharZero K := Algebra.charZero_of_charZero ℂ K
    let B := TauCeti.NovikovSeries K M energy
    let S := MvPowerSeries (Fin n) B
    let u (β : M) : S :=
      ∑ i : Fin n,
        (MvPowerSeries.C (d₀ i - algebraMap ℂ B (a i)) + MvPowerSeries.X i) *
          MvPowerSeries.C (algebraMap ℂ B ((c i) β))
    let Exp : S → S :=
    (HodgeAtoms.center_maps_formal_exp energy positive n).choose
    let E (β : M) : S :=
      MvPowerSeries.C (algebraMap ℂ B
        (Complex.exp (∑ i : Fin n, a i * (c i) β))) * Exp (u β)
    E 0 = 1 ∧ ∀ β γ : M, E (β + γ) = E β * E γ := by
  letI : CharZero K := Algebra.charZero_of_charZero ℂ K
  let B := TauCeti.NovikovSeries K M energy
  let S := MvPowerSeries (Fin n) B
  let q (i : Fin n) : B := d₀ i - algebraMap ℂ B (a i)
  let u (β : M) : S :=
    ∑ i : Fin n, (MvPowerSeries.C (q i) + MvPowerSeries.X i) *
      MvPowerSeries.C (algebraMap ℂ B (c i β))
  let s (β : M) : ℂ := ∑ i : Fin n, a i * c i β
  let Exp : S → S := (HodgeAtoms.center_maps_formal_exp energy positive n).choose
  let E (β : M) : S := MvPowerSeries.C (algebraMap ℂ B (Complex.exp (s β))) * Exp (u β)
  have hq (i : Fin n) : (q i).coeff 0 = 0 := by
    simp [q, B, TauCeti.NovikovSeries.algebraMap_apply, constant_terms i]
  obtain ⟨hu, hu_add, hu_zero⟩ := positive_energy_formal_exponential_character energy positive c q hq
  change (∀ β, (MvPowerSeries.coeff 0 (u β)).coeff 0 = 0) at hu
  change (∀ β γ, u (β + γ) = u β + u γ) at hu_add
  change u 0 = 0 at hu_zero
  have hExp := (HodgeAtoms.center_maps_formal_exp (K := K) energy positive n).choose_spec
  have hExp_zero : Exp 0 = 1 := hExp.2.1
  have hExp_add (β γ : M) : Exp (u β + u γ) = Exp (u β) * Exp (u γ) :=
    hExp.2.2 _ _ (hu β) (hu γ)
  have hs_add (β γ : M) : s (β + γ) = s β + s γ := by
    simp only [s, map_add, mul_add, Finset.sum_add_distrib]
  change E 0 = 1 ∧ ∀ β γ, E (β + γ) = E β * E γ
  refine ⟨?_, fun β γ => ?_⟩
  · have hs_zero : s 0 = 0 := by simp [s]
    dsimp only [E]
    rw [hs_zero, hu_zero, hExp_zero]
    simp
  · dsimp only [E]
    rw [hs_add, hu_add, Complex.exp_add, map_mul, map_mul, hExp_add β γ]
    exact mul_mul_mul_comm _ _ _ _


end
