module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.object

/-!
# Morphisms of the quotient stack `[P/G]` over an object of `Sch/S`

Stacks Project, tag 04UV, over any base scheme `S`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

/-- A morphism `x ⟶ y` of `[P/G]` over `T` in `Over S`: an isomorphism `u : x.E ⟶ y.E` in `Over S`
over `T`, `G`-equivariant, commuting with the maps to `P`. -/
@[ext, blueprint "def.stack_layer.quotient_stack.hom"]
structure QuotientStackHom {S : Scheme.{u}} {G P T : Over S} [GrpObj G] [ModObj G P]
    (x y : QuotientStackObj G P T) where
  /-- The underlying map of total spaces. -/
  u : x.E ⟶ y.E
  /-- `u` is over `T`. -/
  overT : u ≫ y.π = x.π
  /-- `u` is an isomorphism. -/
  isIso : IsIso u
  /-- `u` is `G`-equivariant. -/
  equivariant : IsModHom G u
  /-- `u` commutes with the maps to `P`. -/
  commutes : u ≫ y.eps = x.eps

attribute [instance] QuotientStackHom.isIso QuotientStackHom.equivariant

end HodgeAtoms.Stack
