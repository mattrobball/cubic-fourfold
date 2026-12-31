module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section SchemeTautological

variable {T : Scheme.{u}}

lemma gradedSymmetricAlgebra_isGeneratedInDegreeOne (D : QuasicoherentSheaf T) :
    ((gradedSymmetricAlgebra T).obj D).obj.IsGeneratedInDegreeOne := by
  exact isGeneratedInDegreeOne_gradedSymmetricAlgebra D

end SchemeTautological

end HodgeAtoms.Stack
