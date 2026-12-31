module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.constant_term_ring_hom.exponent_zero_ring_hom
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.divisor_character.formal_exp.novikov_exp

public section

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.well_defined_ring_homomorphism.exponential_weight_character.positive_energy_formal_exponential_character.formal_exponential_functional_equation"]
theorem formal_exponential_functional_equation
    {M K J : Type*} [AddCommMonoid M] [Field K] [CharZero K] [Fintype J]
    (energy : M →+ ℝ)
    (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    (finite_energy_sublevels : ∀ E : ℝ, {β : M | energy β ≤ E}.Finite) :
    let B := TauCeti.NovikovSeries K M energy
    let S := MvPowerSeries J B
    let q₀ : B →+* K :=
      Classical.choose (HodgeAtoms.ESeries.exponentZeroRingHom energy positive)
    let ε : S →+* K := q₀.comp (MvPowerSeries.constantCoeff : S →+* B)
    let I : Set S := {h | ε h = 0}
    ∃ Exp : S → S,
      (∀ h : S,
        h ∈ I →
        ∀ (β : M) (n : J →₀ ℕ),
          ∃ N : ℕ,
            (∀ r : ℕ, N ≤ r →
              ((MvPowerSeries.coeff n (h ^ r)).coeff β) = 0) ∧
            ((MvPowerSeries.coeff n (Exp h)).coeff β) =
              ∑ r ∈ Finset.range N,
                ((MvPowerSeries.coeff n (h ^ r)).coeff β) *
                  ((Nat.factorial r : K)⁻¹)) ∧
      Exp 0 = 1 ∧
      ∀ u v : S,
        u ∈ I → v ∈ I → u + v ∈ I ∧
        Exp (u + v) = Exp u * Exp v := by
  intro B S q₀ ε I
  have hq : ∀ a : B, q₀ a = a.coeff 0 :=
    Classical.choose_spec (HodgeAtoms.ESeries.exponentZeroRingHom energy positive)
  have hε (h : S) : ε h = (MvPowerSeries.coeff 0 h).coeff 0 := by
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hq _
  obtain ⟨h1, h2, h3⟩ := HodgeAtoms.novikovFormalExp_spec (σ := J) (K := K) energy positive
  refine ⟨NormedSpace.exp, fun h hh β n => h1 h ((hε h).symm.trans hh) β n, h2,
    fun u v hu hv => ⟨?_, h3 u v ((hε u).symm.trans hu) ((hε v).symm.trans hv)⟩⟩
  exact (map_add ε u v).trans ((congrArg₂ (· + ·) hu hv).trans (add_zero 0))

/-- The divisor arguments form an additive family with vanishing joint constant coefficient. -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.well_defined_ring_homomorphism.exponential_weight_character.positive_energy_formal_exponential_character"]
theorem positive_energy_formal_exponential_character
    {M K J : Type*} [AddCommMonoid M] [CommRing K]
    [Algebra ℂ K] [Fintype J]
    (energy : M →+ ℝ)
    (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    (c : J → (M →+ ℂ))
    (q : J → TauCeti.NovikovSeries K M energy)
    (q_zero : ∀ j : J, (q j).coeff 0 = 0) :
    let B := TauCeti.NovikovSeries K M energy
    let S := MvPowerSeries J B
    let u (δ : M) : S :=
      ∑ j : J,
        (MvPowerSeries.C (q j) + MvPowerSeries.X j) *
          MvPowerSeries.C (algebraMap ℂ B (c j δ))
    (∀ β : M, (MvPowerSeries.coeff 0 (u β)).coeff 0 = 0) ∧
      (∀ β γ : M, u (β + γ) = u β + u γ) ∧ u 0 = 0 := by
  let B := TauCeti.NovikovSeries K M energy
  let S := MvPowerSeries J B
  let q₀ : B →+* K := Classical.choose (HodgeAtoms.ESeries.exponentZeroRingHom energy positive)
  let ε : S →+* K := q₀.comp MvPowerSeries.constantCoeff
  let u (δ : M) : S := ∑ j : J, (MvPowerSeries.C (q j) + MvPowerSeries.X j) *
    MvPowerSeries.C (algebraMap ℂ B (c j δ))
  have hq : ∀ a : B, q₀ a = a.coeff 0 :=
    Classical.choose_spec (HodgeAtoms.ESeries.exponentZeroRingHom energy positive)
  have hε (h : S) : ε h = (MvPowerSeries.coeff 0 h).coeff 0 := by
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hq _
  have hu (β : M) : ε (u β) = 0 := by
    have hfactor (j : J) : ε (MvPowerSeries.C (q j) + MvPowerSeries.X j) = 0 := by
      change q₀ (MvPowerSeries.constantCoeff (MvPowerSeries.C (q j) + MvPowerSeries.X j)) = 0
      rw [map_add, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X, add_zero, hq, q_zero]
    simp [u, map_sum, hfactor]
  have hu_add (β γ : M) : u (β + γ) = u β + u γ := by
    simp only [u, map_add, mul_add, Finset.sum_add_distrib]
  have hu_zero : u 0 = 0 := by
    simp [u]
  exact ⟨fun β => (hε (u β)).symm.trans (hu β), hu_add, hu_zero⟩
