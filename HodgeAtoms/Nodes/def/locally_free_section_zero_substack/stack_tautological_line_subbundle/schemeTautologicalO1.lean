module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.gradedSymmetricAlgebra_isGeneratedInDegreeOne
import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section SchemeTautological

variable {T : Scheme.{u}}

/-- The twisting sheaf `𝒪(1)` on Hironaka's projective bundle `P(D) = Proj_T(Sym D)`. -/
def schemeTautologicalO1 (D : QuasicoherentSheaf T) :
    InvertibleSheaf (Scheme.Modules.projectiveBundle (D.obj : T.Modules)) :=
  let A := (gradedSymmetricAlgebra T).obj D
  let O1rel : InvertibleSheaf A.obj.relativeProj :=
    ⟨A.obj.relativeProjTwistingSheaf 1,
      A.obj.isInvertible_relativeProjTwistingSheaf
        (gradedSymmetricAlgebra_isGeneratedInDegreeOne D) 1⟩
  (InvertibleSheaf.pullback (projectiveBundleIsoRelativeProj D).hom).obj O1rel

end SchemeTautological

end HodgeAtoms.Stack
