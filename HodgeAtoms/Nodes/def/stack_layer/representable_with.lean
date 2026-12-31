module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import HodgeAtoms.Nodes.«def».stack_layer.base_hom_property
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection

/-! # Morphisms of stacks representable by algebraic spaces with a property `P`

For pseudofunctors `F G` on all schemes (TauCeti's `SchPseudofunctor`) and a strong
transformation `f : F ⟶ G`: `f` is representable by algebraic spaces whose projections to the
test scheme satisfy a property `P` of maps to representable presheaves.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- `f : F ⟶ G` is representable by algebraic spaces with property `P`: `F` and `G` have
groupoid fibres, and for every scheme `T` and every `t : h_T ⟶ G` the 2-fibre product
`F ×_G h_T` has a representation by an algebraic space `X` whose projection `X ⟶ h_T`
satisfies `P`. With `P` always true: `f` is representable by algebraic spaces. -/
@[blueprint "def.stack_layer.representable_with"]
def IsRepresentableWith (P : BaseHomProperty.{u}) {F G : SchPseudofunctor.{u}}
    (f : F.StrongTrans G) : Prop :=
  IsGroupoidValued F ∧ IsGroupoidValued G ∧
    ∀ (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans G),
      ∃ R : SpaceRep f t, P R.toBase

end HodgeAtoms.Stack
