module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsCompositeRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantWeakSerre
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_braided
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor.api
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.RestrictionComparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vcomp_naturality_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.naturality_eqToHom_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_pushforward_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso.api
import StacksFrontier.CategoryTheory.Monoidal.NatTransIsMonoidalOfTensor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_theta
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_public.existsAdditiveQuotientPushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence_of_app_isEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_naturality
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_fibre
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.cat_deconv
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite_mod_helpers

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

/-- Naturality conjugation for the over-map restriction at `g`, for the arrow `d`:
the naturality of `η d` at `g` is the over-map naturality conjugated by the component
identifications. -/
theorem quotientPicard_overmapPushforward_modification_ha'
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {η : ∀ d : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}),
        ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).Hom
          (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d))
          (PicardStackDiagram.reindexTransition (Over.map f).op (quotientPicardRestriction (J.over U) d))
          (quotientPicardRestriction (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d))}
    (hη : ∀ d, (η d).toStrongTrans =
      abelianQuotientStackOverMapRestriction J f d.left d.right d.hom)
    (d : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})) {T W₀ : Over V} (g : W₀ ⟶ T) :
    (η d).toStrongTrans.naturality g.op.toLoc =
      eqToIso (congrArg (fun F => ((PicardStackDiagram.ofArrow (J.over U) d).reindex
        (Over.map f).op).diagram.map g.op.toLoc ≫ F)
        (quotientPicard_overmapPushforward_modification_hS J f hη d W₀)) ≪≫
      Cat.Hom.isoMk (overmapNat J f d.left d.right d.hom g) ≪≫
      eqToIso (congrArg (fun F => F ≫ (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).diagram.map g.op.toLoc)
        (quotientPicard_overmapPushforward_modification_hS J f hη d T).symm) :=
  naturality_conj_of_eq (hη d) g.op.toLoc
    (quotientPicard_overmapPushforward_modification_hS J f hη d T)
    (quotientPicard_overmapPushforward_modification_hS J f hη d W₀)
    (Cat.Hom.ext (abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom T))
    (Cat.Hom.ext (abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom W₀))
    (overmapNat J f d.left d.right d.hom g)
    (overmapNat_naturality_spec J f d.left d.right d.hom g)


end HodgeAtoms.Stack
