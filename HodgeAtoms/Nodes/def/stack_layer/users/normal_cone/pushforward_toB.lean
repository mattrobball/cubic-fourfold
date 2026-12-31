module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_well_defined

/-!
# The map to `B'` on the push-forward of an object of `[B/A]`

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'` and an object `x = (P, f)` of
`[B/A]`, the value at a section `q` of the push-forward `P ×^A A'` (TauCeti's contracted product
`Sheaf.Torsor.map` along `φ₀`) is the unique `b ∈ B'` with `b|_Y = φ₁(f p) + d' ν` whenever
`q|_Y = ν • [p, 0]` (`QuotientObject.exists_unique_pushforward_toB`).

This restates, on TauCeti's torsors, the project's old `pushforward_toB` (whose push-forward was
the project's own presheaf of anti-equivariant maps `P → A'`).
-/

public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- For a chain map `(φ₀, φ₁)` from `d` to `d'`, an object `x = (P, f)` of `[B/A]` and a section `q`
of the push-forward `P ×^A A'` over `X`: the unique `b ∈ B'(X)` with `b|_Y = φ₁(f p) + d' ν`
whenever `g : Y ⟶ X` and `q|_Y = ν • [p, 0]`. -/
@[blueprint "def.stack_layer.users.normal_cone.pushforward_toB"]
noncomputable def QuotientObject.pushforwardToB {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (x : QuotientObject J A B d)
    (X : C) (q : (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).sheaf.obj.obj (op X)) :
    B'.obj.obj (op X) :=
  Classical.choose (x.exists_unique_pushforward_toB φ₀ φ₁ comm X q)

end HodgeAtoms.Stack
