module

public import Mathlib.CategoryTheory.CommSq
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pushforward_carrier_forward

/-!
# Restriction commutes with push-forward: the carrier comparison isomorphism

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'` of sheaves of abelian groups, a
morphism `g : V ⟶ U` of the site and an object `x` of `[B/A](U)`, the underlying sheaves of the
torsors of `h(φ)_V (g^* x)` and `g^* (h(φ)_U x)` are isomorphic, by the forward comparison
`QuotientObject.carrierRestrictionComparison_forward` and its categorical inverse
`inv (QuotientObject.carrierRestrictionComparison_forward ...)`.

This restates, on TauCeti's torsors, the project's old `carrier_restriction_comparison`.
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}} {U V : C}

/-- The isomorphism of the underlying sheaves of the torsors of `h(φ)_V (g^* x)` and
`g^* (h(φ)_U x)`: the forward comparison `[p, ν] ↦ [p, ν]` with its inverse. -/
@[blueprint "def.stack_layer.users.normal_cone.carrier_restriction_comparison"]
noncomputable def QuotientObject.carrierRestrictionComparison {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (g : V ⟶ U)
    (x : sliceQuotientObjects J A B d U) :
    (((let restrict := J.overPullback AddCommGrpCat V; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over V) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).obj
        ((QuotientObject.pullbackFunctor J A B d g).obj x)).torsor.sheaf ≅
      ((QuotientObject.pullbackFunctor J A' B' d' g).obj
        (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).obj x)).torsor.sheaf where
  hom := QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x
  inv := by
    haveI : IsIso (QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x) :=
      Sheaf.Torsor.isIso_hom _
    exact inv (QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x)
  hom_inv_id := by
    have : IsIso (QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x) :=
      Sheaf.Torsor.isIso_hom _
    exact IsIso.hom_inv_id _
  inv_hom_id := by
    have : IsIso (QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x) :=
      Sheaf.Torsor.isIso_hom _
    exact IsIso.inv_hom_id _

end HodgeAtoms.Stack
