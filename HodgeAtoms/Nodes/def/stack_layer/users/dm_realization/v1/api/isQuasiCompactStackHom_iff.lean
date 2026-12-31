module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The bundle's quasi-compact stack-morphism predicate is represented by algebraic spaces
whose projections are quasi-compact. -/
theorem isQuasiCompactStackHom_iff {F G : SchPseudofunctor.{u}} (f : F ⟶ G) :
    dmFiniteTypeProperStacks.IsQuasiCompactStackHom f ↔
      IsRepresentableWith IsQuasiCompactHom f := Iff.rfl

end HodgeAtoms.Stack
