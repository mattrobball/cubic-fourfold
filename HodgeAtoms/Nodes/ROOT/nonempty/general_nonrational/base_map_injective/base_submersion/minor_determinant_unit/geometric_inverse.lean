module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.minor_determinant_unit.geometric_inverse.geometric_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.minor_determinant_unit.geometric_inverse.power_energy_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.minor_determinant_unit.geometric_inverse.support_energy_gap
public import TauCeti.RingTheory.NovikovSeries.Multiplication

public section

open scoped BigOperators

namespace HodgeAtoms

/-- Over a commutative coefficient ring, let `D` be a Novikov series whose constant coefficient
is a unit `c`, and with energy
positive away from zero. The series `x = 1 - single 0 c⁻¹ * D` has zero constant coefficient.
There is an `ε > 0` such that the support of `x` has energy at least `ε` and the support
of each power `x ^ k` has energy at least `k * ε`. Summing the coefficients of those powers
over the finite set `S β = {k | k * ε ≤ energy β}` gives a Novikov series `y` with
`(1 - x) * y = 1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.minor_determinant_unit.geometric_inverse"]
theorem novikov_geometric_inverse {M K : Type*} [AddCommMonoid M] [CommRing K]
    (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    (D : TauCeti.NovikovSeries K M energy) (c : Kˣ) (hD : D.coeff 0 = c) :
    let x : TauCeti.NovikovSeries K M energy :=
      1 - TauCeti.NovikovSeries.single 0 ((c⁻¹ : Kˣ) : K) * D
    x.coeff 0 = 0 ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ β : M, x.coeff β ≠ 0 → ε ≤ energy β) ∧
        (∀ k : ℕ, ∀ β : M, (x ^ k).coeff β ≠ 0 → (k : ℝ) * ε ≤ energy β) ∧
        ∃ y : TauCeti.NovikovSeries K M energy, ∃ S : M → Finset ℕ,
          (∀ β k, k ∈ S β ↔ (k : ℝ) * ε ≤ energy β) ∧
          (∀ β, y.coeff β = ∑ k ∈ S β, (x ^ k).coeff β) ∧
          (1 - x) * y = 1 := by
  intro x
  classical
  have hx0 : x.coeff 0 = 0 := by
    change (1 - TauCeti.NovikovSeries.single 0 ((c⁻¹ : Kˣ) : K) * D).coeff 0 = 0
    rw [TauCeti.NovikovSeries.coeff_sub, TauCeti.NovikovSeries.coeff_single_zero_mul, hD,
      TauCeti.NovikovSeries.coeff_one]
    simp
  obtain ⟨ε, hε, hgap⟩ := support_energy_gap energy positive x hx0
  have hpow := ESeries.power_energy_bound energy x ε hgap
  obtain ⟨y, S, hS, hy, hinv⟩ := geometric_sum energy positive x ε hε hpow
  exact ⟨hx0, ε, hε, hgap, hpow, y, S, hS, hy, hinv⟩

end HodgeAtoms
