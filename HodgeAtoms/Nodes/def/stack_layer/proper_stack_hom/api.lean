module

public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import all HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A stack morphism is proper exactly when its test-scheme pullbacks are represented by proper
morphisms of algebraic spaces. -/
theorem IsProperStack.iff_representable {F G : SchPseudofunctor.{u}}
    (f : F.StrongTrans G) :
    IsProperStack f ↔ IsRepresentableWith IsProperHom f :=
  Iff.rfl

end HodgeAtoms.Stack
