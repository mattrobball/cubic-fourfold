module

public import Mathlib.CategoryTheory.CommSq
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.homotopy_isomorphism

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Slice homotopy isomorphisms commute with the restriction comparisons

For chain maps `φ, ψ` from `d : A ⟶ B` to `d' : A' ⟶ B'`, a homotopy `k : B ⟶ A'` from `φ` to `ψ`
and a morphism `g : V ⟶ U` of the site, the square of natural transformations
`g^* ⋙ h(φ)_V ⟶ h(φ)_U ⋙ g^*`, `g^* ⋙ h(ψ)_V ⟶ h(ψ)_U ⋙ g^*` (the restriction comparisons) with
sides `g^* ◁ (θ_k)_V` and `(θ_k)_U ▷ g^*` commutes.

This restates, on TauCeti's torsors, the project's old
`joint_assignment_and_modifications.slice_homotopy_restriction_naturality`.
-/

public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- The slice homotopy isomorphisms `(θ_k)_U` commute with the restriction comparisons:
`α(φ, g) ≫ ((θ_k)_U ▷ g^*) = (g^* ◁ (θ_k)_V) ≫ α(ψ, g)`. -/
@[blueprint "def.stack_layer.users.normal_cone.slice_homotopy_restriction_naturality"]
theorem QuotientObject.sliceHomotopy_restriction_naturality {d : A ⟶ B} {d' : A' ⟶ B'}
    {φ₀ ψ₀ : A ⟶ A'} {φ₁ ψ₁ : B ⟶ B'}
    (comm : d ≫ φ₁ = φ₀ ≫ d') (comm' : d ≫ ψ₁ = ψ₀ ≫ d')
    (k : B ⟶ A') (hk₀ : d ≫ k = ψ₀ - φ₀) (hk₁ : k ≫ d' = ψ₁ - φ₁)
    {U V : C} (g : V ⟶ U) :
    (QuotientObject.restrictionPullbackComparison φ₀ φ₁ comm g).hom ≫
        Functor.whiskerRight ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.homotopyIso (J := J.over U) (restrict.map_commSq (CommSq.mk comm)).w (restrict.map_commSq (CommSq.mk comm')).w (restrict.map k) (by rw [← Functor.map_comp, hk₀]; rfl) (by rw [← Functor.map_comp, hk₁]; rfl))).hom
          (QuotientObject.pullbackFunctor J A' B' d' g) =
      Functor.whiskerLeft (QuotientObject.pullbackFunctor J A B d g)
          ((let restrict := J.overPullback AddCommGrpCat V; HodgeAtoms.Stack.QuotientObject.homotopyIso (J := J.over V) (restrict.map_commSq (CommSq.mk comm)).w (restrict.map_commSq (CommSq.mk comm')).w (restrict.map k) (by rw [← Functor.map_comp, hk₀]; rfl) (by rw [← Functor.map_comp, hk₁]; rfl))).hom ≫
        (QuotientObject.restrictionPullbackComparison ψ₀ ψ₁ comm' g).hom := by
  have hquotientComp {z z' z'' : sliceQuotientObjects J A' B' d' V}
      (q : z ⟶ z') (r : z' ⟶ z'') :
      (QuotientIso.toIso (q ≫ r)).hom.hom =
        (QuotientIso.toIso q).hom.hom ≫ (QuotientIso.toIso r).hom.hom := by
    rfl
  have hpullMap {P Q : Sheaf J AddCommGrpCat.{w}} {e : P ⟶ Q}
      {z z' : sliceQuotientObjects J P Q e U} (q : z ⟶ z') :
      ((QuotientObject.pullbackFunctor J P Q e g).map q).toIso.hom.hom =
        (J.overMapPullback (Type w) g).map q.toIso.hom.hom := by
    rfl
  have hcomponentToMap (χ₀ : A ⟶ A') (χ₁ : B ⟶ B')
      (commχ : d ≫ χ₁ = χ₀ ≫ d') (z : sliceQuotientObjects J A B d U) :
      Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over V)).map
          ((J.overPullback AddCommGrpCat V).map χ₀))
          ((QuotientObject.pullbackFunctor J A B d g).obj z).torsor ≫
        (QuotientObject.restrictionComparisonComponent χ₀ χ₁ commχ g z).hom.toIso.hom.hom =
      (J.overMapPullback (Type w) g).map
        (Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          ((J.overPullback AddCommGrpCat U).map χ₀)) z.torsor) := by
    simpa only [Functor.comp_obj, QuotientObject.restrictionComparisonComponent,
      QuotientObject.carrierRestrictionComparison,
      QuotientObject.carrierRestrictionComparison_forward] using
        (Sheaf.Torsor.toMap_mapLift _ _ : _ = _)
  have hrestrictionApp (χ₀ : A ⟶ A') (χ₁ : B ⟶ B')
      (commχ : d ≫ χ₁ = χ₀ ≫ d') (z : sliceQuotientObjects J A B d U) :
      (QuotientObject.restrictionPullbackComparison χ₀ χ₁ commχ g).hom.app z =
        (QuotientObject.restrictionComparisonComponent χ₀ χ₁ commχ g z).hom := by
    rfl
  ext x
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.map_hom_ext
  simp only [Functor.comp_obj, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, hquotientComp, hpullMap, hrestrictionApp φ₀ φ₁ comm x,
    hrestrictionApp ψ₀ ψ₁ comm' x]
  simp only [← Category.assoc]
  simp only [hcomponentToMap φ₀ φ₁ comm x]
  rw [← Functor.map_comp]
  ext W p
  simp [QuotientObject.homotopyIso, QuotientObject.homotopyCarrierMap]
  erw [(QuotientObject.restrictionComparisonComponent ψ₀ ψ₁ comm' g x).hom.toIso.hom.map_smul
    W _ _]
  have hcmp :
      (QuotientObject.restrictionComparisonComponent ψ₀ ψ₁ comm' g x).hom.toIso.hom.hom.hom.app W
          ((Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over V)).map
              ((J.overPullback AddCommGrpCat V).map ψ₀))
              ((QuotientObject.pullbackFunctor J A B d g).obj x).torsor).hom.app W p) =
        ((J.overMapPullback (Type w) g).map
          (Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            ((J.overPullback AddCommGrpCat U).map ψ₀)) x.torsor)).hom.app W p := by
    exact congrArg (fun f => f.hom.app W p) (hcomponentToMap ψ₀ ψ₁ comm' x)
  rw [hcmp]
  simp [GrothendieckTopology.overMapPullback, QuotientObject.pullbackFunctor,
    QuotientObject.pullback]
  congr 1

end HodgeAtoms.Stack
