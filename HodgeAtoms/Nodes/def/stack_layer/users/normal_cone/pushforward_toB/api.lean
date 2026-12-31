module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB
public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

theorem QuotientObject.pushforwardToB_def {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (x : QuotientObject J A B d) (X : C)
    (q : (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).sheaf.obj.obj (op X)) :
    QuotientObject.pushforwardToB φ₀ φ₁ comm x X q =
      Classical.choose (x.exists_unique_pushforward_toB φ₀ φ₁ comm X q) := by
  rfl

end HodgeAtoms.Stack
