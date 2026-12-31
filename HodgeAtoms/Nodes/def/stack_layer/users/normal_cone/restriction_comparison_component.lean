module

public import Mathlib.CategoryTheory.CommSq
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.carrier_restriction_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component_laws

/-!
# Restriction commutes with push-forward: the comparison isomorphism of objects

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'`, a morphism `g : V ⟶ U` of the
site and an object `x` of `[B/A](U)`, the objects `h(φ)_V (g^* x)` and `g^* (h(φ)_U x)` of
`[B'/A'](V)` are isomorphic: the carrier comparison `QuotientObject.carrierRestrictionComparison`
is an isomorphism of `A'_V`-torsors commuting with the maps to `B'_V`.

This restates, on TauCeti's torsors, the project's old `restriction_comparison_component`.
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}} {U V : C}

/-- The comparison isomorphism `h(φ)_V (g^* x) ≅ g^* (h(φ)_U x)` in `[B'/A'](V)`: the carrier
comparison, as an isomorphism of torsors commuting with the maps to `B'_V`. -/
@[blueprint "def.stack_layer.users.normal_cone.restriction_comparison_component"]
noncomputable def QuotientObject.restrictionComparisonComponent {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (g : V ⟶ U)
    (x : sliceQuotientObjects J A B d U) :
    (QuotientObject.pullbackFunctor J A B d g ⋙
      (let restrict := J.overPullback AddCommGrpCat V; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over V) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).obj x ≅
    ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w) ⋙
      QuotientObject.pullbackFunctor J A' B' d' g).obj x := by
  let e := QuotientObject.carrierRestrictionComparison φ₀ φ₁ comm g x
  have laws := private_decl% (QuotientObject.restrictionComparison_component_laws φ₀ φ₁ comm g x)
  let f : (QuotientObject.pullbackFunctor J A B d g ⋙
      (let restrict := J.overPullback AddCommGrpCat V; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over V) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).obj x ⟶
      ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w) ⋙
        QuotientObject.pullbackFunctor J A' B' d' g).obj x :=
    { toIso :=
        { hom :=
            { hom := e.hom
              map_smul := fun W a p => by
                obtain ⟨m, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over V) W).surjective a
                exact laws.1 W.unop (Multiplicative.toAdd m) p }
          inv :=
            { hom := e.inv
              map_smul := fun W a p => by
                obtain ⟨m, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over V) W).surjective a
                exact laws.2.2.1 W.unop (Multiplicative.toAdd m) p }
          hom_inv_id := Sheaf.Torsor.Hom.ext e.hom_inv_id
          inv_hom_id := Sheaf.Torsor.Hom.ext e.inv_hom_id }
      compatible := fun W p => laws.2.1 W p }
  exact
    { hom := f
      inv := Groupoid.inv f
      hom_inv_id := Groupoid.comp_inv f
      inv_hom_id := Groupoid.inv_comp f }

end HodgeAtoms.Stack
