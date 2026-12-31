module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_object_laws

/-!
# The push-forward of an object of `[B/A]` along a chain map

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'` and an object `x = (P, f)` of
`[B/A]`, the push-forward `φ_* x` is the object of `[B'/A']` made of TauCeti's contracted product
`P ×^{φ₀} A'` (`Sheaf.Torsor.map`) and the map `f'` of `QuotientObject.pushforwardToB`
(`f'([p, ν]) = φ₁(f p) + d' ν`), whose laws are `QuotientObject.pushforward_object_laws`.

This restates, on TauCeti's torsors, the project's old `pushforward_object` (there on the
project's own `SheafTorsor`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- The push-forward of an object `x = (P, f)` of `[B/A]` along a chain map `(φ₀, φ₁)` from `d` to
`d'`: the `A'`-torsor `P ×^{φ₀} A'` with the map `f'` to `B'` characterized by
`f'([p, ν]) = φ₁(f p) + d' ν`. -/
@[blueprint "def.stack_layer.users.normal_cone.pushforward_object"]
noncomputable def QuotientObject.pushforwardObj {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (x : QuotientObject J A B d) :
    QuotientObject J A' B' d' where
  torsor := x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)
  toB := x.pushforwardToB φ₀ φ₁ comm
  toB_natural := (x.pushforward_object_laws φ₀ φ₁ comm).1
  equivariant := (x.pushforward_object_laws φ₀ φ₁ comm).2

end HodgeAtoms.Stack
