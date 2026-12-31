module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.symmetricAlgebraSectionsGradedHomInv_irrelevant
public import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section SchemeTautological

variable {T : Scheme.{u}}

/-- On an affine open `U` of `T`, the chart morphism from the projective bundle chart to the
relative Proj chart of the graded symmetric algebra is induced by the inverse of the canonical
affine graded symmetric-algebra sections equivalence. -/
def projectiveBundleChartToRelProj (D : QuasicoherentSheaf T) (U : T.affineOpens) :
    (projectiveBundleGluingData (D.obj : T.Modules)).functor.obj U ⟶
      ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor.obj ⟨U.1, U.2⟩ :=
  Proj.map (symmetricAlgebraSectionsGradedHomInv D U.1 U.2)
    (symmetricAlgebraSectionsGradedHomInv_irrelevant D U.1 U.2)

end SchemeTautological

end HodgeAtoms.Stack
