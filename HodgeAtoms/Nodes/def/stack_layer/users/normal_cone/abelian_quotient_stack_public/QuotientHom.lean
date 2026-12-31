module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack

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



/-- A morphism of objects of `[B/A]`: a morphism of the underlying `A`-torsors (an `A`-equivariant
map of sheaves of sets) that commutes with the maps to `B`. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack.quotient_homomorphism"]
structure QuotientHom {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    (x y : QuotientObject J A B d) where
  /-- The morphism of `A`-torsors. -/
  hom : x.torsor ⟶ y.torsor
  /-- It commutes with the maps to `B`. -/
  compatible : ∀ (X : C) (p : x.torsor.sheaf.obj.obj (op X)),
    y.toB X (hom.hom.hom.app (op X) p) = x.toB X p




section Pullback







end Pullback

end HodgeAtoms.Stack
