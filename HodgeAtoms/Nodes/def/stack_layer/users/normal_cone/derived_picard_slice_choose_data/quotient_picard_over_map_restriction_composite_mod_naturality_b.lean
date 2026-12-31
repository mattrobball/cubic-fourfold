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
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.cat_deconv
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite_mod_nat
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite_mod_helpers

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

/-- Naturality conjugation for the pushed-forward morphism at `g`: the naturality of
`pU` at `g` is the restriction comparison conjugated by the component identifications. -/
theorem quotientPicard_overmapPushforward_modification_hb'
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : d ⟶ e)
    {pU : (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).Hom
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj e))
      (quotientPicardRestriction (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d))
      (quotientPicardRestriction (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj e))}
    (hpU : IsAdditiveQuotientPushforward (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map sq) pU)
    {T W₀ : Over V} (g : W₀ ⟶ T) :
    pU.toStrongTrans.naturality g.op.toLoc =
      eqToIso (congrArg (fun F => (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).diagram.map g.op.toLoc ≫ F)
        (quotientPicard_overmapPushforward_modification_hTU J f sq hpU W₀)) ≪≫
      Cat.Hom.isoMk (QuotientObject.restrictionPullbackComparison
        ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
        ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
        (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) g) ≪≫
      eqToIso (congrArg (fun F => F ≫ (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj e)).diagram.map g.op.toLoc)
        (quotientPicard_overmapPushforward_modification_hTU J f sq hpU T).symm) := by
  obtain ⟨F, hF⟩ := isAdditiveQuotientPushforward_exists_trans (J.over V)
    ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map sq) hpU
  exact naturality_conj_of_eq hF g.op.toLoc
    (quotientPicard_overmapPushforward_modification_hTU J f sq hpU T)
    (quotientPicard_overmapPushforward_modification_hTU J f sq hpU W₀)
    (F.trans_app ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
      ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
      (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T)
    (F.trans_app ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
      ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
      (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) W₀)
    (QuotientObject.restrictionPullbackComparison
      ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
      ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
      (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) g)
    (F.trans_naturality ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
      ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
      (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) g)


end HodgeAtoms.Stack
