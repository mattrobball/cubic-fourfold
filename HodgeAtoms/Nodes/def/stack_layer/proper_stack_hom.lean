module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom

/-! # Proper morphisms of stacks on all schemes

A strong transformation `f : F ⟶ G` of pseudofunctors on all schemes (TauCeti's
`SchPseudofunctor`) is proper when it is representable by algebraic spaces whose projections
to the test scheme are proper (`IsProperHom`).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A strong transformation `f : F ⟶ G` of pseudofunctors on all schemes is proper: `F` and
`G` have groupoid fibres, and for every scheme `T` and every `t : h_T ⟶ G` the 2-fibre product
`F ×_G h_T` is represented by an algebraic space `X` whose projection `X ⟶ h_T` is proper. -/
@[blueprint "def.stack_layer.proper_stack_hom"]
def IsProperStack {F G : SchPseudofunctor.{u}} (f : F.StrongTrans G) : Prop :=
  IsRepresentableWith IsProperHom f

end HodgeAtoms.Stack
