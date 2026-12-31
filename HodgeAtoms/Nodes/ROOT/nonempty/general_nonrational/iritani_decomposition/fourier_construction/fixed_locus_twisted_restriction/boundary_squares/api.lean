module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_squares
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_squares

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] {V S K : C}

/-- The two equations tested on the middle object. -/
theorem bigJFixed_boundary_squares_iff (b : V ⟶ S) (j : S ⟶ K) (d : V ⟶ V) (e : K ⟶ K) (x : S ⟶ S) :
    bigJFixed_boundary_squares b j d e x ↔ b ≫ x = d ≫ b ∧ x ≫ j = j ≫ e := Iff.rfl

end HodgeAtoms.Stack
