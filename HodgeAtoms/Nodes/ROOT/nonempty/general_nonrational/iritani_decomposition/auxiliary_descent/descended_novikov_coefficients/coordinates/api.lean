module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates

public section

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The substitution of the `S`-variable fixes a class with no auxiliary exponents and gives it
exponent zero in the Laurent variable. -/
theorem blowupSubstitutionCoordinates_base (A : Type) [AddCommGroup A] (s : ℕ) (a : A) :
    (blowupSubstitutionCoordinates A s).1 (a, 0) = (a, 0) ∧
      (blowupSubstitutionCoordinates A s).2 (a, 0) = 0 := by
  constructor
  · refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> rfl
  · change (s : ℤ) * 0 = 0
    exact mul_zero _

/-- The substitution of the `S`-variable sends the exceptional coordinates `(0, -e, e)` to no
auxiliary exponent and to exponent `s e` in the Laurent variable. -/
theorem blowupSubstitutionCoordinates_exceptional (A : Type) [AddCommGroup A] (s : ℕ) (a : A)
    (e : ℤ) :
    (blowupSubstitutionCoordinates A s).1 (a, ![0, -e, e]) = (a, 0) ∧
      (blowupSubstitutionCoordinates A s).2 (a, ![0, -e, e]) = (s : ℤ) * e := by
  constructor
  · refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i
    · rfl
    · change -e + e = 0
      exact neg_add_cancel e
    · rfl
  · rfl

end HodgeAtoms
