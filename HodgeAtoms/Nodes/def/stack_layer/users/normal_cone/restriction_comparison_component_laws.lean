module

public import Mathlib.CategoryTheory.CommSq
public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.equivariant
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.compatible
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.inverse_compatible
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pushforward_carrier_forward

/-!
# The laws of the restriction comparison

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'`, a morphism `g : V ⟶ U` of the
site and an object `x` of `[B/A](U)`, the forward comparison from the torsor of `h(φ)_V (g^* x)`
to the torsor of `g^* (h(φ)_U x)` and its inverse commute with the action of `A'_V` and with the
maps to `B'_V`.

This restates, on TauCeti's torsors, the project's old `restriction_comparison_component_laws`.
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}} {U V : C}

/-- The forward restriction comparison and its inverse preserve the action of `A'_V` and the maps
to `B'_V`. -/
@[blueprint "def.stack_layer.users.normal_cone.restriction_comparison_component_laws"]
theorem QuotientObject.restrictionComparison_component_laws {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (g : V ⟶ U)
    (x : sliceQuotientObjects J A B d U) :
    let s := ((let restrict := J.overPullback AddCommGrpCat V; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over V) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).obj
      ((QuotientObject.pullbackFunctor J A B d g).obj x)
    let t := (QuotientObject.pullbackFunctor J A' B' d' g).obj
      (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).obj x)
    (∀ (W : Over V) (a : (A'.over V).obj.obj (op W)) (p : s.torsor.sheaf.obj.obj (op W)),
      (QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x).hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A'.over V) (op W) (Multiplicative.ofAdd a) • p) =
        @HSMul.hSMul _ (t.torsor.sheaf.obj.obj (op W)) _ instHSMul
          (abelianSheafToGrpSheafObjEquiv (A'.over V) (op W) (Multiplicative.ofAdd a))
          ((QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x).hom.app
            (op W) p)) ∧
    (∀ (W : Over V) (p : s.torsor.sheaf.obj.obj (op W)),
      t.toB W ((QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x).hom.app
        (op W) p) = s.toB W p) ∧
    (∀ (W : Over V) (a : (A'.over V).obj.obj (op W)) (p : t.torsor.sheaf.obj.obj (op W)),
      (inv (QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x)
          (I := Sheaf.Torsor.isIso_hom _)).hom.app (op W)
          (@HSMul.hSMul _ (t.torsor.sheaf.obj.obj (op W)) _ instHSMul
            (abelianSheafToGrpSheafObjEquiv (A'.over V) (op W) (Multiplicative.ofAdd a)) p) =
        @HSMul.hSMul _ (s.torsor.sheaf.obj.obj (op W)) _ instHSMul
          (abelianSheafToGrpSheafObjEquiv (A'.over V) (op W) (Multiplicative.ofAdd a))
          ((inv (QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x)
            (I := Sheaf.Torsor.isIso_hom _)).hom.app (op W) p)) ∧
    (∀ (W : Over V) (p : t.torsor.sheaf.obj.obj (op W)),
      s.toB W ((inv (QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x)
          (I := Sheaf.Torsor.isIso_hom _)).hom.app
        (op W) p) = t.toB W p) := by
  intro s t
  refine ⟨QuotientObject.restrictionComparison_component_laws_equivariant φ₀ φ₁ comm g x,
    QuotientObject.restrictionComparison_component_laws_compatible φ₀ φ₁ comm g x, ?_,
    QuotientObject.restrictionComparison_component_laws_inverse_compatible φ₀ φ₁ comm g x⟩
  let forward : s.torsor ⟶ t.torsor :=
    ⟨QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x, fun W a p => by
      obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over V) W).surjective a
      exact QuotientObject.restrictionComparison_component_laws_equivariant
        φ₀ φ₁ comm g x W.unop (Multiplicative.toAdd a) p⟩
  have hinv : (inv forward).hom =
      inv (QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x)
        (I := Sheaf.Torsor.isIso_hom _) := by
    have : IsIso forward.hom := Sheaf.Torsor.isIso_hom forward
    change (inv forward).hom = inv forward.hom
    apply IsIso.eq_inv_of_hom_inv_id
    simpa only [Sheaf.Torsor.comp_hom, Sheaf.Torsor.id_hom] using
      congrArg Sheaf.Torsor.Hom.hom (IsIso.hom_inv_id forward)
  intro W a p
  simp only [← hinv]
  exact Sheaf.Torsor.Hom.map_smul (inv forward) (op W) _ p

end HodgeAtoms.Stack
