module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_global_section
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_global_section

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

/-- The matrix-entry coordinates `incidenceX0` are the sum of the matrix-entry coordinates
of `M` and `N`. -/
theorem incidenceX0_eq (a b : ℕ)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    incidenceX0 a b M N =
      Sum.elim (fun q : Fin (a + 1) × Fin 6 => M q.1 q.2)
        (fun q : Fin (b + 1) × Fin 6 => N q.1 q.2) := by
  unfold incidenceX0
  rfl

end HodgeAtoms
