module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic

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

/-- An object of the quotient `[B/A]` of a morphism `d : A ⟶ B` of abelian sheaves: an
`A`-torsor `P` with a natural map `P → B` of sheaves of sets such that `f (a • p) = d a + f p`. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack.quotient_object"]
structure QuotientObject {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) where
  /-- The underlying `A`-torsor. -/
  torsor : Sheaf.Torsor ((abelianSheafToGrpSheaf J).obj A)
  /-- The map to `B` on sections. -/
  toB : ∀ X : C, torsor.sheaf.obj.obj (op X) → B.obj.obj (op X)
  /-- The map to `B` commutes with restriction. -/
  toB_natural : ∀ {X Y : C} (f : X ⟶ Y) (p : torsor.sheaf.obj.obj (op Y)),
    B.obj.map f.op (toB Y p) = toB X (torsor.sheaf.obj.map f.op p)
  /-- The map to `B` is equivariant: `f (a • p) = d a + f p`. -/
  equivariant : ∀ (X : C) (a : A.obj.obj (op X)) (p : torsor.sheaf.obj.obj (op X)),
    toB X (abelianSheafToGrpSheafObjEquiv A (op X) (Multiplicative.ofAdd a) • p) =
      d.hom.app (op X) a + toB X p






section Pullback







end Pullback

end HodgeAtoms.Stack
