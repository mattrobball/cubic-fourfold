module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_order_filtration_public.laurentOrderFiltration

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_order_filtration_public.laurentOrderFiltration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree.api

public section

namespace HodgeAtoms.BlowupCoefficientRings

/-- In the graded Laurent completion `R[z]((a))` over a commutative ring, a
z-free element of degree 2 can only have an `a^(-1)` term for even `r` or an
`a^(-2)` term for odd `r`. An order bound `m ≥ 0` forces that term to vanish. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.laurent_degree_two_vanishing"]
theorem laurentDegreeTwo_eq_zero {R : Type} [CommRing R] (r : ℤ)
    (y : (blowupLaurent R r).1) (hdeg : y ∈ (blowupLaurent R r).2.2.2.1 2)
    (hz : y ∈ blowupLaurentZFree R r) (m : ℤ) (hm : 0 ≤ m)
    (hy : y ∈ laurentOrderFiltration (blowupLaurent R r) m) : y = 0 := by
  let p := (blowupLaurent R r).presentation
  have hcoeff : ∀ (j : ℕ) (k : ℤ), p.coefficient j k y = 0 := by
    intro j k
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · by_cases hk : k < m
      · exact (mem_laurentOrderFiltration_iff (blowupLaurent R r) m y).1 hy 0 k hk
      · have hne : (2 : ℤ) ≠ ((0 : ℕ) : ℤ) * 2 + k * (if Even r then -2 else -1) := by
          split_ifs <;> omega
        have h0 := p.coefficient_eq_zero 0 k 2
          ((p.degreeEquiv 2).symm ⟨y, hdeg⟩) hne
        rwa [LinearEquiv.apply_symm_apply] at h0
    · exact (mem_blowupLaurentZFree_iff R r _).1 hz j hj k
  have h := p.eq_zero_of_mem_of_coefficient 2 ⟨y, hdeg⟩ hcoeff
  exact congrArg Subtype.val h

end HodgeAtoms.BlowupCoefficientRings
