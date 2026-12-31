module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api

public section

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The scalar coefficient `Z^0 A^k` of the Laurent completion vanishes on the degree-`w` piece
when `w ≠ k · degA`. -/
theorem blowupLaurent_coefficient_eq_zero
    (R : Type) [CommRing R] (r : ℤ) {w k : ℤ} {y : (blowupLaurent R r).1}
    (hy : y ∈ (blowupLaurent R r).grading w)
    (hne : w ≠ k * (if Even r then (-2 : ℤ) else -1)) :
    (blowupLaurent R r).presentation.coefficient 0 k y = 0 := by
  let y' : (blowupLaurent R r).grading w := ⟨y, hy⟩
  let c := ((blowupLaurent R r).presentation.degreeEquiv w).symm y'
  have hc : (blowupLaurent R r).presentation.degreeEquiv w c = y' :=
    LinearEquiv.apply_symm_apply _ _
  have h := (blowupLaurent R r).presentation.coefficient_eq_zero 0 k w c (by simpa using hne)
  have hy' : (((blowupLaurent R r).presentation.degreeEquiv w c :
      (blowupLaurent R r).grading w) : (blowupLaurent R r).1) = y := by
    rw [hc]
  simpa only [hy'] using h

end HodgeAtoms
