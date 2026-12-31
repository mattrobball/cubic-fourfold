module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence

public section

universe w v u

open CategoryTheory

namespace HodgeAtoms.Stack

/-- The canonical compositor for the quotient-stack pushforward functors: the unique family of
natural isomorphisms `h(ψ ∘ φ) ≅ h(φ) ⋙ h(ψ)` satisfying the inverse formula
`c⁻¹([[p, ν'], ν'']) = [p, ψ₀(ν') + ν'']`. It is selected as the witness from the coherence
theorem, but `canonicalPushforwardCompositor_unique` (in the companion api) proves that any
family satisfying that formula equals it, so the selection carries no arbitrary choice. -/
@[blueprint "def.stack_layer.users.normal_cone.canonical_pushforward_compositor"]
noncomputable def QuotientObject.canonicalPushforwardCompositor
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)] :
    ∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}}
      {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
      (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
      (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d''),
      QuotientObject.pushforward (J := J) (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
          (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc]) ≅
        QuotientObject.pushforward φ₀ φ₁ comm ⋙ QuotientObject.pushforward ψ₀ ψ₁ comm' :=
  @Classical.choose _ _ (Classical.choose_spec
    (QuotientObject.pushforward_coherence (J := J)))

end HodgeAtoms.Stack

end
