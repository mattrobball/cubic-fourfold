module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor

public section

open CategoryTheory

universe w v u

namespace HodgeAtoms.Stack

/-- The torsor morphism underlying the image of a quotient-object morphism under the pushforward
functor is the contracted-product morphism induced by that quotient-object morphism. -/
@[blueprint "pushforward_functor_map_hom"]
theorem QuotientObject.pushforward_map_hom
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    {x y : QuotientObject J A B d} (f : x ⟶ y) :
    ((QuotientObject.pushforward φ₀ φ₁ comm).map f).toIso.hom =
      f.pushforwardCarrierMap φ₀ := by
  rfl

end HodgeAtoms.Stack
