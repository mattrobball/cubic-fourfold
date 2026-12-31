module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication

@[expose] public section

namespace HodgeAtoms.ESeries

variable {M K : Type*} [AddCommMonoid M] [CommRing K]
variable (energy : M →+ ℝ)

/-- When the energy is positive away from zero, taking the coefficient at the zero exponent is a
ring homomorphism from the Novikov series ring `TauCeti.NovikovSeries K M energy` to `K`. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.constant_term_ring_hom.exponent_zero_ring_hom"]
theorem exponentZeroRingHom (positive : ∀ β : M, β ≠ 0 → 0 < energy β) :
    ∃ q : TauCeti.NovikovSeries K M energy →+* K, ∀ a, q a = a.coeff 0 := by
  classical
  refine ⟨
    { toFun := fun a => a.coeff 0
      map_zero' := rfl
      map_add' := fun a b => rfl
      map_one' := ?_
      map_mul' := ?_ }, fun a => rfl⟩
  · simp
  · intro a b
    have hpair : ∀ u v : M, u + v = 0 → u = 0 ∧ v = 0 := by
      intro u v huv
      have hnn : ∀ β : M, 0 ≤ energy β := fun β => by
        by_cases hβ : β = 0
        · simp [hβ]
        · exact (positive β hβ).le
      have hsum : energy u + energy v = 0 := by rw [← map_add, huv, map_zero]
      have hu : energy u = 0 := by linarith [hnn u, hnn v]
      have hv : energy v = 0 := by linarith [hnn u, hnn v]
      exact ⟨by_contra fun h => (positive u h).ne' hu, by_contra fun h => (positive v h).ne' hv⟩
    change (a * b).coeff 0 = a.coeff 0 * b.coeff 0
    rw [TauCeti.NovikovSeries.coeff_mul_eq_sum (s := {((0 : M), (0 : M))})
      (by simp) (fun u v huv _ _ => by simp [(hpair u v huv).1, (hpair u v huv).2])]
    simp

end HodgeAtoms.ESeries
