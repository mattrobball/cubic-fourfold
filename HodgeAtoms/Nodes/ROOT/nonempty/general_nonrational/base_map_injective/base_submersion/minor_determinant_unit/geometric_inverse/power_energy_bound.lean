module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public section
namespace HodgeAtoms.ESeries
variable {M A : Type*} [AddCommMonoid M] [CommRing A]
variable (energy : M →+ ℝ)
/-- If every exponent in the support of the Novikov series `x` has energy at least `ε`, then
every exponent in the support of `x ^ k` has energy at least `k * ε`. -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.minor_determinant_unit.geometric_inverse.power_energy_bound"]
theorem power_energy_bound (x : TauCeti.NovikovSeries A M energy) (ε : ℝ)
    (hx : ∀ β : M, x.coeff β ≠ 0 → ε ≤ energy β) :
    ∀ k : ℕ, ∀ β : M, (x ^ k).coeff β ≠ 0 → (k : ℝ) * ε ≤ energy β := by
  classical
  intro k
  induction k with
  | zero =>
    intro β hβ
    have hβ0 : β = 0 := by
      by_contra hne
      rw [pow_zero, TauCeti.NovikovSeries.coeff_one] at hβ
      simp [hne] at hβ
    simp [hβ0]
  | succ n ih =>
    intro β hβ
    rw [pow_succ] at hβ
    obtain ⟨α, γ, hαγ, hα, hγ⟩ := TauCeti.NovikovSeries.exists_add_eq_of_coeff_mul_ne_zero hβ
    have h1 := ih α hα
    have h2 := hx γ hγ
    rw [← hαγ, energy.map_add]
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_le_add h1 h2
end HodgeAtoms.ESeries
