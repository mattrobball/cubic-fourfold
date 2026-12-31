module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import TauCeti.AlgebraicGeometry.LineBundle.Dual

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section SchemeTautological

variable {T : Scheme.{u}}

/-- The tautological invertible sheaf `𝒪(-1) = 𝒪(1)^∨` on the projective bundle
`P(D) = Proj_T(Sym D)`. -/
def schemeTautologicalLine (D : QuasicoherentSheaf T) :
    InvertibleSheaf (Scheme.Modules.projectiveBundle (D.obj : T.Modules)) :=
  (schemeTautologicalO1 D).dual

end SchemeTautological

end HodgeAtoms.Stack
