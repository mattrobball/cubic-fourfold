module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.gradedSymmetricAlgebra_isGeneratedInDegreeOne

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {T : Scheme.{u}}

/-- The canonical degree-one quotient on the relative Proj of `Sym(D)` is an epimorphism:
every section of `𝒪(1)` locally lifts to the pullback of `D`, using a degree-one section
nonvanishing at the point to trivialize `𝒪(1)` on its standard open. -/
theorem relProjDegreeOneQuotient_epi (D : QuasicoherentSheaf T) :
    Epi (relProjDegreeOneQuotient D) := by
  rw [relProjDegreeOneQuotient_def]
  exact @ProjectiveBundles.projectiveBundle.epi_universalQuotient T D.obj D.property

end HodgeAtoms.Stack
