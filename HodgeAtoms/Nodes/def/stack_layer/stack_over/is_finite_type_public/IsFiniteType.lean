module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

public section

open AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Some smooth atlas has a quasi-compact, locally finite type map to the base. -/
@[expose]
def StackOver.HasFiniteTypeAtlas {B : Scheme.{u}} (X : StackOver B) : Prop :=
  ∃ A : SmoothAtlas X.X.toSchPseudofunctor,
    QuasiCompact (X.atlasStr A) ∧ LocallyOfFiniteType (X.atlasStr A)

/-- An algebraic stack over a scheme with a smooth atlas of finite type over the base. -/
@[blueprint "def.stack_layer.stack_over.is_finite_type"]
structure StackOver.IsFiniteType {B : Scheme.{u}} (X : StackOver B) : Prop where
  /-- The underlying stack is algebraic. -/
  isAlgebraicStack : IsAlgebraicStack X.X
  /-- One smooth atlas has a quasi-compact, locally finite type map to the base. -/
  exists_atlas : X.HasFiniteTypeAtlas


end HodgeAtoms.Stack
