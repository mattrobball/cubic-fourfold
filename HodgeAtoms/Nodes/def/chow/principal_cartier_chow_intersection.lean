module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The stack is separated, Deligne–Mumford, and of finite type over its base. -/
abbrev IsSeparatedDMFiniteType {B : Scheme.{u}} (X : StackOver B) : Prop :=
  IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X


end HodgeAtoms.Stack
