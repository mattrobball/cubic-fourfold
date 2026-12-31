module

public import Mathlib.CategoryTheory.CommSq
public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.compatible
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pushforward_carrier_forward

/-!
# The inverse restriction comparison commutes with the maps to `B'`

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'`, a morphism `g : V ⟶ U` of the
site and an object `x` of `[B/A](U)`, the categorical inverse of
`QuotientObject.carrierRestrictionComparison_forward` from the torsor of `g^* (h(φ)_U x)` to the
torsor of `h(φ)_V (g^* x)` commutes with the maps of these two objects of `[B'/A'](V)` to `B'_V`.

This restates, on TauCeti's torsors, the project's old
`restriction_comparison_component_laws_inverse_compatible`.
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}} {U V : C}

/-- The inverse comparison `g^* (h(φ)_U x) → h(φ)_V (g^* x)` commutes with the maps to `B'_V`. -/
@[blueprint "def.stack_layer.users.normal_cone.inverse_compatible"]
theorem QuotientObject.restrictionComparison_component_laws_inverse_compatible {d : A ⟶ B}
    {d' : A' ⟶ B'} (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (g : V ⟶ U)
    (x : sliceQuotientObjects J A B d U) :
    let s := ((let restrict := J.overPullback AddCommGrpCat V; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over V) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).obj
      ((QuotientObject.pullbackFunctor J A B d g).obj x)
    let t := (QuotientObject.pullbackFunctor J A' B' d' g).obj
      (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).obj x)
    ∀ (W : Over V) (p : t.torsor.sheaf.obj.obj (op W)),
      s.toB W ((inv (QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x)
          (I := Sheaf.Torsor.isIso_hom _)).hom.app
        (op W) p) = t.toB W p := by
  intro s t W p
  have : IsIso (QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x) :=
    Sheaf.Torsor.isIso_hom _
  have hfi : (QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x).hom.app (op W)
      ((inv (QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x)).hom.app (op W) p) =
      p :=
    congrArg (fun k => k.hom.app (op W) p) (IsIso.inv_hom_id
      (QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x))
  conv_rhs => rw [← hfi]
  exact (QuotientObject.restrictionComparison_component_laws_compatible φ₀ φ₁ comm g x W _).symm

end HodgeAtoms.Stack
