module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.unlocalize.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.additive_lift.api

public noncomputable section

namespace HodgeAtoms.Stack

set_option quotPrecheck false
variable {r : ℕ}

local notation "R" => EquivariantChowCoefficients.{0} r
local notation "L" => Localization (equivariantChowDenominators.{0} r)

/-- For polynomial coefficients it suffices to test relations before localization.
A single denominator kills the corresponding sum of caps. Its image acts invertibly. -/
theorem localizedEquivariantChow_relation_of_cap
    (X : AffineEquivariantDMStack ℂ r) {I N A : Type*} [CommRing A]
    [AddCommGroup N] [Module A N] (φ : L →+* A)
    (z : I → equivariantChowTotalModule X) (y : I → N)
    (h : ∀ (s : Finset I) (c : I → R),
      (∑ i ∈ s, equivariantOpCap X (equivariantChowCoefficientMap X (c i)) (z i)) = 0 →
      (∑ i ∈ s, φ (algebraMap R L (c i)) • y i) = 0)
    (s : Finset I) (c : I → R)
    (hz : (∑ i ∈ s, algebraMap R L (c i) • LocalizedEquivariantChow.tmul X 1 (z i)) = 0) :
    (∑ i ∈ s, φ (algebraMap R L (c i)) • y i) = 0 := by
  let t : (equivariantChowTotalModule X : Type _) →+ LocalizedEquivariantChow X :=
    { toFun := LocalizedEquivariantChow.tmul X 1
      map_zero' := LocalizedEquivariantChow.tmul_zero X 1
      map_add' := LocalizedEquivariantChow.tmul_add X 1 }
  have h0 : t (∑ i ∈ s, equivariantOpCap X (equivariantChowCoefficientMap X (c i)) (z i)) = 0 := by
    rw [map_sum, ← hz]
    apply Finset.sum_congr rfl
    intro i _
    rw [LocalizedEquivariantChow.smul_tmul, LocalizedEquivariantChow.tmul_algebraMap]
    rfl
  obtain ⟨d, hd⟩ := (localizedEquivariantChow_tmul_one_eq_zero_iff_general X _).mp h0
  rw [map_sum] at hd
  have h' := h s (fun i => d.val * c i) (by simpa only [map_mul, mul_apply_eq_comp] using hd)
  simp only [map_mul, mul_smul, ← Finset.smul_sum] at h'
  obtain ⟨u, hu⟩ := (IsLocalization.map_units L d).map φ
  rw [← hu] at h'
  simpa using congrArg (fun w : N => u⁻¹ • w) (show u • _ = (0 : N) from h')

end HodgeAtoms.Stack
