module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.pullback_smul
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.sliceQuotientObjects

/-!
# The data of the quotient stack `[B/A]` of a morphism of abelian sheaves

For a site `(C, J)` and a morphism `d : A ⟶ B` of sheaves of abelian groups, an object of `[B/A]`
is a torsor `P` under `A` (a `CategoryTheory.Sheaf.Torsor` under the sheaf of groups underlying
`A`, `CategoryTheory.abelianSheafToGrpSheaf`) together with a natural map `f : P → B` of sheaves
of sets with `f (a • p) = d a + f p`. Morphisms are isomorphisms of torsors commuting with the maps
to `B`. Over an object `U` the objects live on the slice site `J.over U`; restriction along
`g : V ⟶ U` is `GrothendieckTopology.overMapPullback` on the underlying sheaves.

This restates, on the TauCeti torsors, the data of the project's old
`abelian_quotient_stack` file (whose torsors were the project's own `SheafTorsor`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack







section Pullback

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)





/-- The restriction `g^* (P, f) = (g^* P, g^* f)` of an object of `[B/A](U)`. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack.object_restriction"]
def QuotientObject.pullback {U V : C} (g : V ⟶ U) (x : sliceQuotientObjects J A B d U) :
    sliceQuotientObjects J A B d V where
  torsor := Torsor.pullback J A g x.torsor
  toB W p := x.toB ((Over.map g).obj W) p
  toB_natural f p := x.toB_natural ((Over.map g).map f) p
  equivariant W a p :=
    (congrArg (x.toB ((Over.map g).obj W)) (Torsor.pullback_smul J A g x.torsor W a p)).trans
      (x.equivariant ((Over.map g).obj W) a p)

end Pullback

end HodgeAtoms.Stack
