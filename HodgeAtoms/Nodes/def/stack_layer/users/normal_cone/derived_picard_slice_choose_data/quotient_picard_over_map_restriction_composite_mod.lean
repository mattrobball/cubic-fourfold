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
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite_mod_helpers
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite_mod_naturality_a
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite_mod_naturality_b

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w


/-- Modification naturality for the slice push-forward comparison: for arrows `d`, `e`
over `U` with `sq : d ⟶ e`, over-map restriction components `η_d`, `η_e` along `f`,
additive quotient pushforwards `p` along `sq` and `p_U` along its pullback along `f`,
functor isomorphisms `θ T` compatible with sections and identifying the composite
components, and arbitrary `T`, `W₀` over `V` with `g : W₀ ⟶ T`, the components
`eqToHom ≫ θ⁻¹ ≫ eqToHom` at `T` and `W₀` of a modification from `p` reindexed
followed by `η_e` to `η_d` followed by `p_U` satisfy the naturality equation of a
modification at `g`. -/
theorem quotientPicard_overmapPushforward_modificationNaturality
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
    {d e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : d ⟶ e)
    {p : (PicardStackDiagram.ofArrow (J.over U) d).Hom (PicardStackDiagram.ofArrow (J.over U) e)
      (quotientPicardRestriction (J.over U) d) (quotientPicardRestriction (J.over U) e)}
    {pU : (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).Hom
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj e))
      (quotientPicardRestriction (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d))
      (quotientPicardRestriction (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj e))}
    (hp : IsAdditiveQuotientPushforward (J.over U) sq p)
    (hpU : IsAdditiveQuotientPushforward (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map sq) pU)
    (θ : ∀ T : Over V, (overmapFunctor J f d.left d.right d.hom T) ⋙
          (QuotientObject.slicePushforward
            ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
            ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
            (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T) ≅
        (QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))) ⋙
          (overmapFunctor J f e.left e.right e.hom T))
    (hθ : ∀ (T : Over V) (x : sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (T.hom ≫ f)))
        (W : Over T)
        (q : ((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.sheaf.obj.obj (op W)),
        ((θ T).hom.app x).toIso.hom.hom.hom.app (op W)
            ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
              ((abelianSheafToGrpSheaf (((J.over V).over T))).map
                (((J.over V).overPullback AddCommGrpCat.{w} T).map
                  ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op W) q) =
          overmapOfSection J f e.left e.right e.hom T
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) W
            ((x.torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
                (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
              (op ((overMapSliceForward f T).obj W))
              (overmapSection J f d.left d.right d.hom T x W q)))
    (hF : ∀ T : Over V, ((p.reindex (Over.map f).op).comp (η e)).toStrongTrans.app ⟨op T⟩ =
      ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))) ⋙
        (overmapFunctor J f e.left e.right e.hom T)).toCatHom)
    (hG : ∀ T : Over V, ((η d).comp pU).toStrongTrans.app ⟨op T⟩ =
      ((overmapFunctor J f d.left d.right d.hom T) ⋙
        (QuotientObject.slicePushforward
          ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
          ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
          (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T)).toCatHom)
    {T W₀ : Over V} (g : W₀ ⟶ T) :
    Bicategory.whiskerLeft
        (((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).diagram.map g.op.toLoc)
        (eqToHom (hF W₀) ≫ (Cat.Hom.isoMk (θ W₀).symm).hom ≫ eqToHom (hG W₀).symm) ≫
      (((η d).comp pU).toStrongTrans.naturality g.op.toLoc).hom =
    (((p.reindex (Over.map f).op).comp (η e)).toStrongTrans.naturality g.op.toLoc).hom ≫
      Bicategory.whiskerRight
        (eqToHom (hF T) ≫ (Cat.Hom.isoMk (θ T).symm).hom ≫ eqToHom (hG T).symm)
        ((PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj e)).diagram.map g.op.toLoc) := by
  -- The naturality isomorphisms of the four strong transformations at `g`.
  have hα := naturality_conj_of_eq hp.1 ((Over.map f).map g).op.toLoc (quotientPicard_overmapPushforward_modification_hT J f sq hp T) (quotientPicard_overmapPushforward_modification_hT J f sq hp W₀)
    (QuotientObject.MonoidalStackMorphism.trans_app _ _ _ _ _)
    (QuotientObject.MonoidalStackMorphism.trans_app _ _ _ _ _)
    (QuotientObject.restrictionPullbackComparison sq.left sq.right sq.w.symm ((Over.map f).map g))
    (QuotientObject.MonoidalStackMorphism.trans_naturality _ _ _ _ ((Over.map f).map g))
  have hβ := naturality_conj_of_eq (hη e) g.op.toLoc (quotientPicard_overmapPushforward_modification_hS J f hη e T) (quotientPicard_overmapPushforward_modification_hS J f hη e W₀)
    (Cat.Hom.ext (abelianQuotientStackOverMapRestriction_app_toFunctor J f e.left e.right e.hom T))
    (Cat.Hom.ext (abelianQuotientStackOverMapRestriction_app_toFunctor J f e.left e.right e.hom W₀))
    (overmapNat J f e.left e.right e.hom g) (overmapNat_naturality_spec J f e.left e.right e.hom g)
  have hα' := quotientPicard_overmapPushforward_modification_ha' J f hη d g
  have hβ' := quotientPicard_overmapPushforward_modification_hb' J f sq hpU g
  exact pasted_modification_square_two (p.reindex (Over.map f).op).toStrongTrans
    (η e).toStrongTrans (η d).toStrongTrans pU.toStrongTrans g.op.toLoc
    (quotientPicard_overmapPushforward_modification_hT J f sq hp T) (quotientPicard_overmapPushforward_modification_hT J f sq hp W₀) (quotientPicard_overmapPushforward_modification_hS J f hη e T) (quotientPicard_overmapPushforward_modification_hS J f hη e W₀) (quotientPicard_overmapPushforward_modification_hS J f hη d T) (quotientPicard_overmapPushforward_modification_hS J f hη d W₀) (quotientPicard_overmapPushforward_modification_hTU J f sq hpU T) (quotientPicard_overmapPushforward_modification_hTU J f sq hpU W₀) _ _ _ _
    hα hβ hα' hβ' (θ T) (θ W₀) (overmap_generator_square J f sq θ hθ g)



end HodgeAtoms.Stack
