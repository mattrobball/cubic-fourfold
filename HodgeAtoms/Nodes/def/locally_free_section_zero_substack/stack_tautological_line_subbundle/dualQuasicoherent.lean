module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section SchemeTautological

variable {T : Scheme.{u}}

/-! ### Part 2: Scheme-level tautological quotient and tautological line subbundle -/

/-- The dual of a finite locally free sheaf, packaged as a quasi-coherent sheaf. -/
def dualQuasicoherent (E : FiniteLocallyFreeSheaf T) : QuasicoherentSheaf T :=
  (FiniteLocallyFreeSheaf.toQuasicoherent T).obj E.dual

end SchemeTautological

end HodgeAtoms.Stack
