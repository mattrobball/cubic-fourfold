module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension

public section

namespace HodgeAtoms

/-- Pointwise evaluation formula for the coefficient-shift operator `coordinateShift`. -/
@[blueprint "coordinate_shift_apply"]
theorem coordinateShift_apply
    {R : Type*} [CommRing R]
    {J : Type*} [Fintype J] [LinearOrder J]
    (ε : J → ZMod 2) (j : J)
    (a : {I : J →₀ ℕ // ∀ t : J, ε t = 1 → I t ≤ 1} → R)
    (I : {I : J →₀ ℕ // ∀ t : J, ε t = 1 → I t ≤ 1}) :
    coordinateShift ε j a I =
      let Iplus : J →₀ ℕ := I.val + Finsupp.single j (1 : ℕ)
      if h : ∀ t : J, ε t = 1 → Iplus t ≤ 1 then
        (-1 : R) ^ ((ε j).val *
          ∑ k : J, if k < j then (ε k).val * I.val k else 0) *
          ((I.val j + 1 : ℕ) : R) * a ⟨Iplus, h⟩
      else 0 := by
  simp only [coordinateShift, LinearMap.pi_apply]
  split_ifs with h
  · rw [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  · rfl

end HodgeAtoms
