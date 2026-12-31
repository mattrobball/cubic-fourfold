module

public import Mathlib.CategoryTheory.CommSq
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.pullbackIdIso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_id_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso.api

/-!
# Restriction comparison along an identity

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'` and an object `U` of the site,
the restriction comparison of `QuotientObject.restrictionPullbackComparison` along `𝟙 U` is the
one given by the identity isomorphisms `QuotientObject.pullbackIdIso` of the quotient stacks
`[B/A]` and `[B'/A']`.

This restates, on TauCeti's torsors, the project's old
`joint_assignment_and_modifications.restriction_comparison_identity`.
-/

public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- The restriction comparison along `𝟙 U` is
`(𝟙 U)^* ⋙ h(φ)_U ≅ 𝟭 ⋙ h(φ)_U ≅ h(φ)_U ≅ h(φ)_U ⋙ 𝟭 ≅ h(φ)_U ⋙ (𝟙 U)^*`, built from the
identity isomorphisms of `[B/A]` and `[B'/A']` and the unitors. -/
@[blueprint "def.stack_layer.users.normal_cone.restriction_comparison_identity"]
theorem QuotientObject.restrictionComparison_identity {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (U : C) :
    QuotientObject.restrictionPullbackComparison φ₀ φ₁ comm (𝟙 U) =
      Functor.isoWhiskerRight (QuotientObject.pullbackIdIso J A B d U)
        ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)) ≪≫
      ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).leftUnitor ≪≫
      ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).rightUnitor.symm ≪≫
        Functor.isoWhiskerLeft ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w))
        (QuotientObject.pullbackIdIso J A' B' d' U).symm := by
  -- The identity morphism of `[B/A](U)` is the identity on the underlying sheaf.
  have idSheaf {A0 B0 : Sheaf (J.over U) AddCommGrpCat.{w}} {d0 : A0 ⟶ B0}
      (y : QuotientObject (J.over U) A0 B0 d0) :
      (QuotientIso.toIso (𝟙 y)).hom.hom = 𝟙 y.torsor.sheaf := by
    have hc := QuotientObject.quotientIso_comp_hom A0 B0 d0 (𝟙 y) (𝟙 y)
    rw [Category.id_comp] at hc
    apply (cancel_mono ((QuotientIso.toIso (𝟙 y)).hom.hom)).1
    rw [Category.id_comp]
    exact hc.symm
  apply Iso.ext
  apply NatTrans.ext
  funext x
  let restrict := J.overPullback AddCommGrpCat U
  let h := HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀)
    (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w
  change
    (QuotientObject.restrictionPullbackComparison φ₀ φ₁ comm (𝟙 U)).hom.app x =
      (Functor.isoWhiskerRight (QuotientObject.pullbackIdIso J A B d U) h ≪≫
        h.leftUnitor ≪≫ h.rightUnitor.symm ≪≫
        Functor.isoWhiskerLeft h (QuotientObject.pullbackIdIso J A' B' d' U).symm).hom.app x
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, Iso.symm_hom,
    Category.id_comp]
  -- The inverse of `(𝟙 U)^*` on the target is Mathlib's `overMapPullbackId` inverse.
  have invSheaf :
      (QuotientIso.toIso ((QuotientObject.pullbackIdIso J A' B' d' U).inv.app (h.obj x))).hom.hom =
        (J.overMapPullbackId (Type w) U).inv.app (h.obj x).torsor.sheaf := by
    have hc := QuotientObject.quotientIso_comp_hom (A'.over U) (B'.over U) (restrict.map d')
      ((QuotientObject.pullbackIdIso J A' B' d' U).hom.app (h.obj x))
      ((QuotientObject.pullbackIdIso J A' B' d' U).inv.app (h.obj x))
    rw [Iso.hom_inv_id_app, QuotientObject.pullbackIdIso_hom_app_sheaf, idSheaf] at hc
    apply (cancel_epi ((J.overMapPullbackId (Type w) U).hom.app (h.obj x).torsor.sheaf)).1
    erw [← hc]
    exact (Iso.hom_inv_id_app (J.overMapPullbackId (Type w) U) ((h.obj x).torsor.sheaf)).symm
  rw [QuotientObject.restrictionPullbackComparison_hom_app]
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.map_hom_ext
  rw [QuotientObject.restrictionComparisonComponent_toMap]
  rw [QuotientObject.quotientIso_comp_hom]
  rw [QuotientObject.pushforward_map_hom]
  conv_rhs => erw [← Category.assoc]
  erw [QuotientIso.pushforwardCarrierMap_toMap]
  erw [QuotientObject.quotientIso_comp_hom, idSheaf, Category.id_comp]
  erw [QuotientObject.pullbackIdIso_hom_app_sheaf, invSheaf, Category.assoc]
  -- `overMapPullbackId` is natural, so the identity transports cancel.
  let t := x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
    ((J.overPullback AddCommGrpCat U).map φ₀))
  have nat := (J.overMapPullbackId (Type w) U).hom.naturality t
  calc
    (J.overMapPullback (Type w) (𝟙 U)).map t
        = (J.overMapPullback (Type w) (𝟙 U)).map t ≫ 𝟙 _ := by
          rw [Category.comp_id]
      _ = (J.overMapPullback (Type w) (𝟙 U)).map t ≫
            ((J.overMapPullbackId (Type w) U).hom.app _ ≫
              (J.overMapPullbackId (Type w) U).inv.app _) := by
          rw [← Iso.hom_inv_id_app]
      _ = ((J.overMapPullback (Type w) (𝟙 U)).map t ≫
            (J.overMapPullbackId (Type w) U).hom.app _) ≫
            (J.overMapPullbackId (Type w) U).inv.app _ := by
          rw [← Category.assoc]
      _ = ((J.overMapPullbackId (Type w) U).hom.app x.torsor.sheaf ≫ t) ≫
            (J.overMapPullbackId (Type w) U).inv.app _ := by
          rw [nat, Functor.id_map]
      _ = (J.overMapPullbackId (Type w) U).hom.app x.torsor.sheaf ≫ t ≫
            (J.overMapPullbackId (Type w) U).inv.app _ := by
          rw [Category.assoc]

end HodgeAtoms.Stack
