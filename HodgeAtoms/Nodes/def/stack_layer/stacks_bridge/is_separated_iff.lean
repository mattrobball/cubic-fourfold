module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import StacksFrontier.AlgebraicGeometry.Stacks.SeparationAxioms
public import StacksFrontier.AlgebraicGeometry.Stacks.StructureMorphism
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- Separatedness is preserved and reflected by the bridge `toAlgebraicStack`. -/
@[blueprint "def.stack_layer.stacks_bridge.is_separated_iff"]
theorem isSeparated_iff
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U) :
    dmFiniteTypeProperStacks.IsSeparatedStack 𝒳 ↔
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSeparated B S hS
        (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
          (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA)) := by
  constructor
  · rintro ⟨-, h⟩
    exact (isSeparated_toAlgebraicStack_iff_forall_contains.{u, w} B S hS 𝒳 h𝒳 hA).2
      fun T _ a b hab R => h T a b hab R
  · intro h
    exact isSeparatedStack_of_forall_contains B 𝒳 h𝒳 hA
      ((isSeparated_toAlgebraicStack_iff_forall_contains.{u, w} B S hS 𝒳 h𝒳 hA).1 h)

end HodgeAtoms.Stack.StacksBridge
