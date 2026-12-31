module

public import Mathlib.CategoryTheory.CommSq
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.pullbackCompIso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_comp_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso.api

/-!
# Restriction comparison along a composite

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'` and composable morphisms
`a : W ⟶ V`, `b : V ⟶ U` of the site, the restriction comparison of
`QuotientObject.restrictionPullbackComparison` along `a ≫ b` agrees with the composite of the
comparisons along `a` and along `b`, once the composition isomorphisms
`QuotientObject.pullbackCompIso` of the quotient stacks `[B/A]` and `[B'/A']` are inserted.

This restates, on TauCeti's torsors, the project's old
`joint_assignment_and_modifications.restriction_comparison_composition`.
-/

public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- The restriction comparison along a composite `a ≫ b` is the composite of the comparisons
along `b` and along `a`, with the composition isomorphisms of `[B/A]` and `[B'/A']` inserted. -/
@[blueprint "def.stack_layer.users.normal_cone.restriction_comparison_composition"]
theorem QuotientObject.restrictionComparison_composition {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    {U V W : C} (a : W ⟶ V) (b : V ⟶ U) :
    let hU := (let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)
    let hV := (let restrict := J.overPullback AddCommGrpCat V; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over V) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)
    let hW := (let restrict := J.overPullback AddCommGrpCat W; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over W) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)
    let rb := QuotientObject.pullbackFunctor J A B d b
    let ra := QuotientObject.pullbackFunctor J A B d a
    let rb' := QuotientObject.pullbackFunctor J A' B' d' b
    let ra' := QuotientObject.pullbackFunctor J A' B' d' a
    QuotientObject.restrictionPullbackComparison φ₀ φ₁ comm (a ≫ b) ≪≫
        Functor.isoWhiskerLeft hU (QuotientObject.pullbackCompIso J A' B' d' a b) =
      Functor.isoWhiskerRight (QuotientObject.pullbackCompIso J A B d a b) hW ≪≫
        Functor.associator rb ra hW ≪≫
        Functor.isoWhiskerLeft rb (QuotientObject.restrictionPullbackComparison φ₀ φ₁ comm a) ≪≫
        (Functor.associator rb hV ra').symm ≪≫
        Functor.isoWhiskerRight (QuotientObject.restrictionPullbackComparison φ₀ φ₁ comm b) ra' ≪≫
        Functor.associator hU rb' ra' := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Iso.symm_hom]
  rw [QuotientObject.restrictionPullbackComparison_hom_app φ₀ φ₁ comm (a ≫ b) x,
    QuotientObject.restrictionPullbackComparison_hom_app φ₀ φ₁ comm a
      ((QuotientObject.pullbackFunctor J A B d b).obj x),
    QuotientObject.restrictionPullbackComparison_hom_app φ₀ φ₁ comm b x]
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.map_hom_ext
  simp only [QuotientObject.quotientIso_comp_hom, Category.comp_id, Category.id_comp]
  rw [QuotientObject.pullbackCompIso_hom_app_sheaf J A' B' d' a b,
    QuotientObject.pushforward_map_hom]
  conv_rhs => erw [← Category.assoc]
  erw [QuotientIso.pushforwardCarrierMap_toMap]
  rw [QuotientObject.pullbackCompIso_hom_app_sheaf J A B d a b,
    QuotientObject.pullbackFunctor_map_hom]
  erw [Category.assoc]
  erw [← Category.assoc
    (Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over W)).map
      ((J.overPullback AddCommGrpCat W).map φ₀))
        (((QuotientObject.pullbackFunctor J A B d b ⋙
          QuotientObject.pullbackFunctor J A B d a).obj x).torsor))
    ((QuotientObject.restrictionComparisonComponent φ₀ φ₁ comm a
      ((QuotientObject.pullbackFunctor J A B d b).obj x)).hom.toIso.hom.hom)
    ((J.overMapPullback (Type w) a).map
      (QuotientObject.restrictionComparisonComponent φ₀ φ₁ comm b x).hom.toIso.hom.hom)]
  erw [QuotientObject.restrictionComparisonComponent_toMap φ₀ φ₁ comm a
    ((QuotientObject.pullbackFunctor J A B d b).obj x)]
  erw [← Functor.map_comp]
  erw [QuotientObject.restrictionComparisonComponent_toMap φ₀ φ₁ comm b x]
  conv_lhs => erw [← Category.assoc]
  erw [QuotientObject.restrictionComparisonComponent_toMap φ₀ φ₁ comm (a ≫ b) x]
  erw [(J.overMapPullbackComp (Type w) a b).inv.naturality
    (Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
      ((J.overPullback AddCommGrpCat U).map φ₀)) x.torsor)]
  simp only [Functor.comp_map]
  exact Eq.refl _

end HodgeAtoms.Stack
