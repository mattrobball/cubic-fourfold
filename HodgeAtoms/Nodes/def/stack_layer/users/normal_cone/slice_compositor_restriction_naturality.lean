module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_pushforward_compositor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison
public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_pushforward_compositor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison.api

public section

universe w v u

open CategoryTheory

namespace HodgeAtoms.Stack.QuotientObject

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A₁ B₁ A₂ B₂ A₃ B₃ : Sheaf J AddCommGrpCat.{w}}
  {d₁ : A₁ ⟶ B₁} {d₂ : A₂ ⟶ B₂} {d₃ : A₃ ⟶ B₃}

/-- The canonical comparison between pushforward along a composite and successive
pushforwards commutes with the restriction isomorphisms, object by object. -/
@[blueprint "def.stack_layer.users.normal_cone.slice_compositor_restriction_naturality"]
theorem sliceCompositor_restriction_naturality
    (φ₀ : A₁ ⟶ A₂) (φ₁ : B₁ ⟶ B₂) (hφ : d₁ ≫ φ₁ = φ₀ ≫ d₂)
    (ψ₀ : A₂ ⟶ A₃) (ψ₁ : B₂ ⟶ B₃) (hψ : d₂ ≫ ψ₁ = ψ₀ ≫ d₃)
    {U V : C} (g : V ⟶ U) (x : sliceQuotientObjects J A₁ B₁ d₁ U) :
    let u := J.overPullback AddCommGrpCat U
    let v := J.overPullback AddCommGrpCat V
    let cU := canonicalPushforwardCompositor (J := J.over U)
      (u.map φ₀) (u.map φ₁) (u.map_commSq (CommSq.mk hφ)).w
      (u.map ψ₀) (u.map ψ₁) (u.map_commSq (CommSq.mk hψ)).w
    let cV := canonicalPushforwardCompositor (J := J.over V)
      (v.map φ₀) (v.map φ₁) (v.map_commSq (CommSq.mk hφ)).w
      (v.map ψ₀) (v.map ψ₁) (v.map_commSq (CommSq.mk hψ)).w
    let P := pushforward (J := J.over U) (u.map φ₀) (u.map φ₁) (u.map_commSq (CommSq.mk hφ)).w
    let Q := pushforward (J := J.over V) (v.map ψ₀) (v.map ψ₁) (v.map_commSq (CommSq.mk hψ)).w
    let h : d₁ ≫ (φ₁ ≫ ψ₁) = (φ₀ ≫ ψ₀) ≫ d₃ := by
      rw [← Category.assoc, hφ, Category.assoc, hψ, Category.assoc]
    (restrictionPullbackComparison (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) h g).hom.app x ≫
        (pullbackFunctor J A₃ B₃ d₃ g).map (cU.hom.app x) =
      cV.hom.app ((pullbackFunctor J A₁ B₁ d₁ g).obj x) ≫
        Q.map ((restrictionPullbackComparison φ₀ φ₁ hφ g).hom.app x) ≫
        (restrictionPullbackComparison ψ₀ ψ₁ hψ g).hom.app (P.obj x) := by
  intro u v cU cV P Q h
  have hU := canonicalPushforwardCompositor_toMap (J := J.over U)
    (u.map φ₀) (u.map φ₁) (u.map_commSq (CommSq.mk hφ)).w
    (u.map ψ₀) (u.map ψ₁) (u.map_commSq (CommSq.mk hψ)).w x
  have hV := canonicalPushforwardCompositor_toMap (J := J.over V)
    (v.map φ₀) (v.map φ₁) (v.map_commSq (CommSq.mk hφ)).w
    (v.map ψ₀) (v.map ψ₁) (v.map_commSq (CommSq.mk hψ)).w
    ((pullbackFunctor J A₁ B₁ d₁ g).obj x)
  have hQ := QuotientIso.pushforwardCarrierMap_toMap (v.map ψ₀)
    (restrictionComparisonComponent φ₀ φ₁ hφ g x).hom
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.map_hom_ext
  simp only [quotientIso_comp_hom,
    restrictionPullbackComparison_hom_app, Q, pushforward_map_hom]
  -- Both paths have the same value on the universal torsor generator.
  erw [pullbackFunctor_map_hom J A₃ B₃ d₃ g (cU.hom.app x), ← Category.assoc,
    restrictionComparisonComponent_toMap, ← Functor.map_comp, hU]
  symm
  erw [← Category.assoc, hV, Category.assoc, reassoc_of% hQ,
    restrictionComparisonComponent_toMap ψ₀ ψ₁ hψ g (P.obj x),
    ← Category.assoc, restrictionComparisonComponent_toMap φ₀ φ₁ hφ g x]
  exact ((J.overMapPullback (Type w) g).map_comp
    (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (u.map φ₀)))
    ((P.obj x).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (u.map ψ₀)))).symm

end HodgeAtoms.Stack.QuotientObject
