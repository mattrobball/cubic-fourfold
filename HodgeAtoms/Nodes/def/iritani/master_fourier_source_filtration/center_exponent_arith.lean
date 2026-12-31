module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub

public section

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

/-- The exponent step of the centre variable and the exponent of its amplitude: the step is positive
and divides the ramification index with quotient `r - 1`, and with the weight of the root variable
an index `x` contributes `-2 x - r`. -/
@[blueprint "center_exponent_arithmetic"]
theorem centerExponent_arith (r : ℤ) (hr : 2 ≤ r) :
    let s : ℤ := (ramificationIndex r hr : ℕ)
    let stride : ℤ := s / (r - 1)
    let amp : ℤ := (r * s) / (2 * (r - 1))
    0 < stride ∧ stride * (r - 1) = s ∧
      ∀ x : ℤ, (stride * x + amp) * (if Even r then -2 else -1) = -2 * x - r := by
  intro s stride amp
  have hs : s = if Even r then r - 1 else 2 * (r - 1) := ramificationIndex_natCast r hr
  have h1 : r - 1 ≠ 0 := by omega
  by_cases h : Even r
  · have hs' : s = r - 1 := hs.trans (if_pos h)
    have hst : stride = 1 := by
      change s / (r - 1) = 1
      rw [hs', Int.ediv_self h1]
    obtain ⟨t, ht⟩ := h
    have ham : amp = t := by
      change (r * s) / (2 * (r - 1)) = t
      rw [hs', show r * (r - 1) = t * (2 * (r - 1)) by rw [ht]; ring]
      exact Int.mul_ediv_cancel _ (by omega)
    refine ⟨by omega, by rw [hst, hs', one_mul], fun x => ?_⟩
    rw [if_pos ⟨t, ht⟩, hst, ham, ht]
    ring
  · have hs' : s = 2 * (r - 1) := hs.trans (if_neg h)
    have hst : stride = 2 := by
      change s / (r - 1) = 2
      rw [hs']
      exact Int.mul_ediv_cancel _ h1
    have ham : amp = r := by
      change (r * s) / (2 * (r - 1)) = r
      rw [hs']
      exact Int.mul_ediv_cancel _ (by omega)
    refine ⟨by omega, by rw [hst, hs'], fun x => ?_⟩
    rw [if_neg h, hst, ham]
    ring

end HodgeAtoms
