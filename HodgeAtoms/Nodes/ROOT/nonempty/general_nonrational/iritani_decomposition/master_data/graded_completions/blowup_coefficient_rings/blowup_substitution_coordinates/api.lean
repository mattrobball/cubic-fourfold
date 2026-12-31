module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates

public section

namespace HodgeAtoms.BlowupCoefficientRings

/-- The substitution of the lattice coordinates on an arbitrary vector: the last coordinate is added to the
second one, and `s` times the last coordinate is the exponent of the new variable. -/
theorem blowupSubstitutionCoordinates_apply (A : Type) [AddCommGroup A] (s : ℕ) (v : A × (Fin 3 → ℤ)) :
    (blowupSubstitutionCoordinates A s).1 v = (v.1, ![v.2 0, v.2 1 + v.2 2, 0]) ∧
      (blowupSubstitutionCoordinates A s).2 v = (s : ℤ) * v.2 2 :=
  ⟨rfl, rfl⟩

end HodgeAtoms.BlowupCoefficientRings
