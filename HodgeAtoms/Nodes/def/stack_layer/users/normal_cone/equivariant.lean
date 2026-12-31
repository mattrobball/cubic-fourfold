module

public import Mathlib.CategoryTheory.CommSq
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pushforward_carrier_forward

/-!
# The forward restriction comparison is equivariant

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'`, a morphism `g : V ⟶ U` of the
site and an object `x` of `[B/A](U)`, the forward comparison
`QuotientObject.carrierRestrictionComparison_forward` from the torsor of `h(φ)_V (g^* x)` to the
torsor of `g^* (h(φ)_U x)` commutes with the action of `A'_V`.

This restates, on TauCeti's torsors, the project's old
`restriction_comparison_component_laws_equivariant`.
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}} {U V : C}

/-- The forward comparison `h(φ)_V (g^* x) → g^* (h(φ)_U x)` is `A'_V`-equivariant:
it sends `a • p` to `a • (its value at p)`. -/
@[blueprint "def.stack_layer.users.normal_cone.equivariant"]
theorem QuotientObject.restrictionComparison_component_laws_equivariant {d : A ⟶ B}
    {d' : A' ⟶ B'} (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (g : V ⟶ U)
    (x : sliceQuotientObjects J A B d U) :
    let s := ((let restrict := J.overPullback AddCommGrpCat V; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over V) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).obj
      ((QuotientObject.pullbackFunctor J A B d g).obj x)
    let t := (QuotientObject.pullbackFunctor J A' B' d' g).obj
      (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).obj x)
    ∀ (W : Over V) (a : (A'.over V).obj.obj (op W)) (p : s.torsor.sheaf.obj.obj (op W)),
      (QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x).hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A'.over V) (op W) (Multiplicative.ofAdd a) • p) =
        @HSMul.hSMul _ (t.torsor.sheaf.obj.obj (op W)) _ instHSMul
          (abelianSheafToGrpSheafObjEquiv (A'.over V) (op W) (Multiplicative.ofAdd a))
          ((QuotientObject.carrierRestrictionComparison_forward φ₀ φ₁ comm g x).hom.app (op W) p) := by
  intro s t W a p
  exact Sheaf.Torsor.Hom.map_smul _ _ _ _

end HodgeAtoms.Stack
