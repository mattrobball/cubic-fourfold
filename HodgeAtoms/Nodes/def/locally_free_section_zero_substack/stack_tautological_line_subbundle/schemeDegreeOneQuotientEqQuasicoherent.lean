module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- For a finite locally free sheaf `E`, the scheme degree-one quotient of `E` is the
canonical degree-one quotient of the quasi-coherent dual of `E`: both are the relative-Proj
quotient transported along the projective-bundle isomorphism. -/
theorem schemeDegreeOneQuotient_eq_quasicoherent {T : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf T) :
    schemeDegreeOneQuotient E = schemeQuasicoherentDegreeOneQuotient (dualQuasicoherent E) :=
  (schemeDegreeOneQuotient_def E).trans (schemeQuasicoherentDegreeOneQuotient_eq _).symm

end HodgeAtoms.Stack
