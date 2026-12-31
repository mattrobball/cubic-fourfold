module

public import Mathlib.CategoryTheory.CommSq
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Restriction commutes with push-forward: naturality of the comparison components

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'` and a morphism `g : V ⟶ U` of
the site, the comparison isomorphisms `h(φ)_V (g^* x) ≅ g^* (h(φ)_U x)` of
`QuotientObject.restrictionComparisonComponent` are natural in the object `x` of `[B/A](U)`.

This restates, on TauCeti's torsors, the project's old
`restriction_pullback_comparison.restriction_comparison_component_naturality`.
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}} {U V : C}

/-- The comparison isomorphisms `h(φ)_V (g^* x) ≅ g^* (h(φ)_U x)` are natural in the object `x`
of `[B/A](U)`. -/
@[blueprint "def.stack_layer.users.normal_cone.restriction_comparison_component_naturality"]
theorem QuotientObject.restrictionComparison_component_naturality {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (g : V ⟶ U)
    {x y : sliceQuotientObjects J A B d U} (f : x ⟶ y) :
    (QuotientObject.pullbackFunctor J A B d g ⋙
      (let restrict := J.overPullback AddCommGrpCat V; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over V) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).map f ≫
      (QuotientObject.restrictionComparisonComponent φ₀ φ₁ comm g y).hom =
    (QuotientObject.restrictionComparisonComponent φ₀ φ₁ comm g x).hom ≫
      ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w) ⋙
        QuotientObject.pullbackFunctor J A' B' d' g).map f := by
  have hpushMapV :
      ((let restrict := J.overPullback AddCommGrpCat V
        HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over V) (restrict.map φ₀)
          (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w).map
        ((QuotientObject.pullbackFunctor J A B d g).map f)).toIso.hom =
        ((QuotientObject.pullbackFunctor J A B d g).map f).pushforwardCarrierMap
          ((J.overPullback AddCommGrpCat V).map φ₀) := by
    rfl
  have hpushMapU :
      ((let restrict := J.overPullback AddCommGrpCat U
        HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀)
          (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w).map f).toIso.hom =
        f.pushforwardCarrierMap ((J.overPullback AddCommGrpCat U).map φ₀) := by
    rfl
  have hpullMap {P Q : Sheaf J AddCommGrpCat.{w}} {e : P ⟶ Q}
      {z z' : sliceQuotientObjects J P Q e U} (q : z ⟶ z') :
      ((QuotientObject.pullbackFunctor J P Q e g).map q).toIso.hom.hom =
        (J.overMapPullback (Type w) g).map q.toIso.hom.hom := by
    rfl
  have hquotientComp {z z' z'' : sliceQuotientObjects J A' B' d' V}
      (q : z ⟶ z') (r : z' ⟶ z'') :
      (QuotientIso.toIso (q ≫ r)).hom.hom =
        (QuotientIso.toIso q).hom.hom ≫ (QuotientIso.toIso r).hom.hom := by
    rfl
  have hpushToMapV :
      ((QuotientObject.pullbackFunctor J A B d g).obj x).torsor.toMap
          ((abelianSheafToGrpSheaf (J.over V)).map
            ((J.overPullback AddCommGrpCat V).map φ₀)) ≫
        (((QuotientObject.pullbackFunctor J A B d g).map f).pushforwardCarrierMap
          ((J.overPullback AddCommGrpCat V).map φ₀)).hom =
      ((QuotientObject.pullbackFunctor J A B d g).map f).toIso.hom.hom ≫
        ((QuotientObject.pullbackFunctor J A B d g).obj y).torsor.toMap
          ((abelianSheafToGrpSheaf (J.over V)).map
            ((J.overPullback AddCommGrpCat V).map φ₀)) := by
    exact Sheaf.Torsor.toMap_mapLift _ _
  have hpushToMapU :
      x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          ((J.overPullback AddCommGrpCat U).map φ₀)) ≫
        (f.pushforwardCarrierMap ((J.overPullback AddCommGrpCat U).map φ₀)).hom =
      f.toIso.hom.hom ≫ y.torsor.toMap
          ((abelianSheafToGrpSheaf (J.over U)).map
            ((J.overPullback AddCommGrpCat U).map φ₀)) := by
    exact Sheaf.Torsor.toMap_mapLift _ _
  have hcomponentToMap (z : sliceQuotientObjects J A B d U) :
      Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over V)).map
        ((J.overPullback AddCommGrpCat V).map φ₀))
          ((QuotientObject.pullbackFunctor J A B d g).obj z).torsor ≫
        (QuotientObject.restrictionComparisonComponent φ₀ φ₁ comm g z).hom.toIso.hom.hom =
      (J.overMapPullback (Type w) g).map
        (Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          ((J.overPullback AddCommGrpCat U).map φ₀)) z.torsor) := by
    simpa only [Functor.comp_obj, QuotientObject.restrictionComparisonComponent,
      QuotientObject.carrierRestrictionComparison,
      QuotientObject.carrierRestrictionComparison_forward] using
        (Sheaf.Torsor.toMap_mapLift _ _ : _ = _)
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.map_hom_ext
  simp only [Functor.comp_map, hquotientComp]
  simp only [hpushMapV, hpullMap, hpushMapU]
  conv_lhs => rw [← Category.assoc]
  conv_rhs => rw [← Category.assoc]
  simp only [hcomponentToMap, hpushToMapV]
  conv_lhs => rw [Category.assoc]
  conv_rhs => rw [← Functor.map_comp]
  simp only [hcomponentToMap, hpushToMapU, Functor.map_comp]
  rw [hpullMap f]

end HodgeAtoms.Stack
