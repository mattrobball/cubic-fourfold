module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract

public section

open CategoryTheory

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] {X A : C}

/-- Expand the character summand condition. -/
theorem bigJFixed_spectral_retract_iff (d : A ⟶ A) (P : Retract X A) :
    bigJFixed_spectral_retract d P ↔ P.i ≫ d = 0 ∧ d ≫ P.r = 0 ∧ IsIso (d + P.r ≫ P.i) := Iff.rfl

end HodgeAtoms.Stack
