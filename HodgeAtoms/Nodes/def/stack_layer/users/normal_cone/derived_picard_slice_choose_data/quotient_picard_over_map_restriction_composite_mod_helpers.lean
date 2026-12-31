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

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

/-- Component identification for the reindexed push-forward in
`quotientPicard_overmapPushforward_modificationNaturality`: the component at `T` is the
slice push-forward along `sq` at `⟨T.hom ≫ f⟩`. -/
theorem quotientPicard_overmapPushforward_modification_hT
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : d ⟶ e)
    {p : (PicardStackDiagram.ofArrow (J.over U) d).Hom (PicardStackDiagram.ofArrow (J.over U) e)
      (quotientPicardRestriction (J.over U) d) (quotientPicardRestriction (J.over U) e)}
    (hp : IsAdditiveQuotientPushforward (J.over U) sq p) (T : Over V) :
    (p.reindex (Over.map f).op).toStrongTrans.app ⟨op T⟩ =
      (QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).toCatHom :=
  (congrArg (fun τ => τ.app ⟨op ((Over.map f).obj T)⟩) hp.1).trans
    (QuotientObject.MonoidalStackMorphism.trans_app _ _ _ _ _)

/-- Component identification for the over-map restriction in
`quotientPicard_overmapPushforward_modificationNaturality`: the component of `η a` at `T`
is the over-map functor. -/
theorem quotientPicard_overmapPushforward_modification_hS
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
    (a : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})) (T : Over V) :
    (η a).toStrongTrans.app ⟨op T⟩ = (overmapFunctor J f a.left a.right a.hom T).toCatHom :=
  (congrArg (fun τ => τ.app ⟨op T⟩) (hη a)).trans
    (Cat.Hom.ext (abelianQuotientStackOverMapRestriction_app_toFunctor J f a.left a.right a.hom T))

/-- Component identification for the pushed-forward morphism in
`quotientPicard_overmapPushforward_modificationNaturality`: the component of `pU` at `T`
is the slice push-forward along the pulled-back square. -/
theorem quotientPicard_overmapPushforward_modification_hTU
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
    (T : Over V) :
    pU.toStrongTrans.app ⟨op T⟩ =
      (QuotientObject.slicePushforward
        ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
        ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
        (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T).toCatHom :=
  (congrArg (fun τ => τ.app ⟨op T⟩) hpU.1).trans
    (QuotientObject.MonoidalStackMorphism.trans_app _ _ _ _ _)


end HodgeAtoms.Stack
