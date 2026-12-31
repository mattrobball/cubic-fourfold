module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component.api

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w v u

/-- On sections, the naturality cell of the restriction-pullback comparison (equivalently, of
the push-forward strong transformation) sends the canonical map `toMap` of the restricted
torsor to the restriction of the canonical map `toMap` of the original torsor. -/
theorem QuotientObject.restrictionPullbackComparison_hom_app_toMap
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    {U V : C} (g : V ⟶ U)
    (x : sliceQuotientObjects J A B d U)
    (W : Over V)
    (s : ((QuotientObject.pullbackFunctor J A B d g).obj x).torsor.sheaf.obj.obj (op W)) :
    (((QuotientObject.restrictionPullbackComparison φ₀ φ₁ comm g).hom.app x).toIso.hom.hom.hom.app
          (op W))
      ((((QuotientObject.pullbackFunctor J A B d g).obj x).torsor.toMap
        ((abelianSheafToGrpSheaf (J.over V)).map
          ((J.overPullback AddCommGrpCat V).map φ₀))).hom.app (op W) s) =
    ((x.torsor.toMap
        ((abelianSheafToGrpSheaf (J.over U)).map
          ((J.overPullback AddCommGrpCat U).map φ₀))).hom.app (op ((Over.map g).obj W)) s) := by
  rw [QuotientObject.restrictionPullbackComparison_hom_app]
  have hsec := congrArg (fun k => k.hom.app (op W) s)
    (QuotientObject.restrictionComparisonComponent_toMap φ₀ φ₁ comm g x)
  have hcomp :
      ∀ (s0 : ((QuotientObject.pullbackFunctor J A B d g).obj x).torsor.sheaf.obj.obj (op W)),
        ((Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over V)).map
            ((J.overPullback AddCommGrpCat V).map φ₀))
            ((QuotientObject.pullbackFunctor J A B d g).obj x).torsor ≫
          (QuotientObject.restrictionComparisonComponent φ₀ φ₁ comm g x).hom.toIso.hom.hom).hom.app
            (op W)) s0 =
        ((QuotientObject.restrictionComparisonComponent φ₀ φ₁ comm g x).hom.toIso.hom.hom.hom.app
            (op W))
          (((Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over V)).map
              ((J.overPullback AddCommGrpCat V).map φ₀))
              ((QuotientObject.pullbackFunctor J A B d g).obj x).torsor).hom.app (op W)) s0) := by
    intro s0
    rfl
  simp only [Functor.sheafPushforwardContinuous_map_hom_app] at hsec
  rw [hcomp] at hsec
  exact hsec

end HodgeAtoms.Stack
