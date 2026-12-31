module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.is_finite_type_public.IsFiniteType

public section

open AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u



theorem StackOver.IsFiniteType.iff_hasFiniteTypeAtlas {B : Scheme.{u}} (X : StackOver B) :
    X.IsFiniteType ↔ IsAlgebraicStack X.X ∧ X.HasFiniteTypeAtlas :=
  ⟨fun h => ⟨h.isAlgebraicStack, h.exists_atlas⟩, fun h => ⟨h.1, h.2⟩⟩

end HodgeAtoms.Stack
