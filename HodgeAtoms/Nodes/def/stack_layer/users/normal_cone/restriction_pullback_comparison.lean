module

public import Mathlib.CategoryTheory.CommSq
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component_naturality

/-!
# Restriction commutes with push-forward, as a natural isomorphism

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'` of sheaves of abelian groups and
a morphism `g : V ⟶ U` of the site, the functors `g^* ⋙ h(φ)_V` and `h(φ)_U ⋙ g^*` from `[B/A](U)`
to `[B'/A'](V)` are naturally isomorphic, with components
`QuotientObject.restrictionComparisonComponent`.

This restates, on TauCeti's torsors, the project's old
`joint_assignment_and_modifications.restriction_pullback_comparison`.
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}} {U V : C}

/-- The restriction comparison `g^* ⋙ h(φ)_V ≅ h(φ)_U ⋙ g^*` of functors
`[B/A](U) ⥤ [B'/A'](V)`, with components the comparison isomorphisms
`h(φ)_V (g^* x) ≅ g^* (h(φ)_U x)`. -/
@[blueprint "def.stack_layer.users.normal_cone.restriction_pullback_comparison"]
noncomputable def QuotientObject.restrictionPullbackComparison {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (g : V ⟶ U) :
    QuotientObject.pullbackFunctor J A B d g ⋙
      (let restrict := J.overPullback AddCommGrpCat V; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over V) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w) ≅
    (let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w) ⋙
      QuotientObject.pullbackFunctor J A' B' d' g :=
  NatIso.ofComponents (QuotientObject.restrictionComparisonComponent φ₀ φ₁ comm g)
    (private_decl% (QuotientObject.restrictionComparison_component_naturality φ₀ φ₁ comm g))

end HodgeAtoms.Stack
