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
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite_mod
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite_fibre
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite_nat
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp_four_conj

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w



private noncomputable def overmapRestrictionFamily
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    : ∀ d : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}),
      ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).Hom
        (PicardStackDiagram.ofArrow (J.over V)
          ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d))
        (PicardStackDiagram.reindexTransition (Over.map f).op
          (quotientPicardRestriction (J.over U) d))
        (quotientPicardRestriction (J.over V)
          ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)) :=
  fun d => ⟨abelianQuotientStackOverMapRestriction J f d.left d.right d.hom,
    fun X => quotientPicard_overmapBraidedSel J f d.left d.right d.hom X.as.unop,
    fun {X Y} φ => by
      have h := quotientPicard_overmapNaturalityMonoidal J f d φ
      rw [← quotientPicard_overmapBraidedSel_eq, ← quotientPicard_overmapBraidedSel_eq] at h
      exact h⟩

private theorem overmapRestrictionFamily_toStrongTrans
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    : ∀ d, ((overmapRestrictionFamily J f d).toStrongTrans =
      abelianQuotientStackOverMapRestriction J f d.left d.right d.hom) := fun _ => rfl

private theorem overmapRestrictionFamily_braided
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    : ∀ d X, HEq ((overmapRestrictionFamily J f d).braided X)
      (quotientPicard_overmapBraidedSel J f d.left d.right d.hom X.as.unop) :=
  fun _ _ => HEq.rfl

private theorem overmapRestrictionFamily_natural_hT
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {x x' : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : x ⟶ x') :
    ∀ T : Over V, ((additiveQuotientPushforward (J.over U) sq).reindex
      (Over.map f).op).toStrongTrans.app ⟨op T⟩ =
      (QuotientObject.slicePushforward sq.left sq.right sq.w.symm
        (Over.mk (T.hom ≫ f))).toCatHom := by
  intro T
  have hp : IsAdditiveQuotientPushforward (J.over U) sq
      (additiveQuotientPushforward (J.over U) sq) :=
    additiveQuotientPushforward_spec (J.over U) sq
  exact (congrArg (fun τ => τ.app ⟨op ((Over.map f).obj T)⟩) hp.1).trans
    (QuotientObject.MonoidalStackMorphism.trans_app _ _ _ _ _)

private theorem overmapRestrictionFamily_natural_hS
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)] :
    ∀ (a : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})) (T : Over V),
      (overmapRestrictionFamily J f a).toStrongTrans.app ⟨op T⟩ =
        (overmapFunctor J f a.left a.right a.hom T).toCatHom :=
  fun a T => (congrArg (fun τ => τ.app ⟨op T⟩) (overmapRestrictionFamily_toStrongTrans J f a)).trans
    (Cat.Hom.ext (abelianQuotientStackOverMapRestriction_app_toFunctor J f a.left a.right
      a.hom T))

private theorem overmapRestrictionFamily_natural_hTU
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {x x' : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : x ⟶ x') :
    ∀ T : Over V, (additiveQuotientPushforward (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map sq)).toStrongTrans.app ⟨op T⟩ =
      (QuotientObject.slicePushforward
        ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
        ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
        (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq
          (CommSq.mk sq.w.symm)).w) T).toCatHom := by
  intro T
  have hpU : IsAdditiveQuotientPushforward (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map sq)
      (additiveQuotientPushforward (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map sq)) :=
    additiveQuotientPushforward_spec (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map sq)
  exact (congrArg (fun τ => τ.app ⟨op T⟩) hpU.1).trans
    (QuotientObject.MonoidalStackMorphism.trans_app _ _ _ _ _)

private theorem overmapRestrictionFamily_natural_hF
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {x x' : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : x ⟶ x') :
    ∀ T : Over V, (((additiveQuotientPushforward (J.over U) sq).reindex
      (Over.map f).op).comp (overmapRestrictionFamily J f x')).toStrongTrans.app ⟨op T⟩ =
      ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))) ⋙
        (overmapFunctor J f x'.left x'.right x'.hom T)).toCatHom :=
  fun T => congrArg₂ (· ≫ ·) (overmapRestrictionFamily_natural_hT J f sq T)
    (overmapRestrictionFamily_natural_hS J f x' T)

private theorem overmapRestrictionFamily_natural_hG
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {x x' : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : x ⟶ x') :
    ∀ T : Over V, ((overmapRestrictionFamily J f x).comp (additiveQuotientPushforward (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map sq))).toStrongTrans.app ⟨op T⟩ =
      ((overmapFunctor J f x.left x.right x.hom T) ⋙
        (QuotientObject.slicePushforward
          ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
          ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
          (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq
            (CommSq.mk sq.w.symm)).w) T)).toCatHom :=
  fun T => congrArg₂ (· ≫ ·) (overmapRestrictionFamily_natural_hS J f x T)
    (overmapRestrictionFamily_natural_hTU J f sq T)

private theorem overmapPull_symmetric_heq
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (a : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})) (X : LocallyDiscrete (Over V)ᵒᵖ) :
    HEq ((PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj a)).symmetric X)
      ((PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj a)).symmetric X) := by
  have key : ∀ {b c : Arrow (Sheaf (J.over V) AddCommGrpCat.{w})}, b = c →
      HEq ((PicardStackDiagram.ofArrow (J.over V) b).symmetric X)
        ((PicardStackDiagram.ofArrow (J.over V) c).symmetric X) := by
    intro b c h
    subst h
    rfl
  exact key (b := (overmapPull J f).mapArrow.obj a)
    (c := (J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj a) rfl

private theorem overmapPull_pushforward_braided_heq
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {x x' : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : x ⟶ x')
    (X : LocallyDiscrete (Over V)ᵒᵖ) :
    HEq ((additiveQuotientPushforward (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map sq)).braided X)
      ((additiveQuotientPushforward (J.over V) ((overmapPull J f).mapArrow.map sq)).braided X) := by
  have key : ∀ {b b' c c' : Arrow (Sheaf (J.over V) AddCommGrpCat.{w})} (s : b ⟶ b')
      (t : c ⟶ c'), b = c → b' = c' → HEq s t →
      HEq ((additiveQuotientPushforward (J.over V) s).braided X)
        ((additiveQuotientPushforward (J.over V) t).braided X) := by
    intro b b' c c' s t h h' hst
    subst h h'
    obtain rfl := eq_of_heq hst
    rfl
  exact key ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map sq)
    ((overmapPull J f).mapArrow.map sq) rfl rfl HEq.rfl

private theorem overmapRestrictionFamily_natural
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {x x' : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : x ⟶ x') :
    (((additiveQuotientPushforward (J.over U) sq).reindex (Over.map f).op).comp
      (overmapRestrictionFamily J f x')).IsIsomorphic
      ((overmapRestrictionFamily J f x).comp
        (additiveQuotientPushforward (J.over V)
          ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map sq))) := by
  have hp : IsAdditiveQuotientPushforward (J.over U) sq
      (additiveQuotientPushforward (J.over U) sq) :=
    additiveQuotientPushforward_spec (J.over U) sq
  have hpU : IsAdditiveQuotientPushforward (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map sq)
      (additiveQuotientPushforward (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map sq)) :=
    additiveQuotientPushforward_spec (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map sq)
  obtain ⟨F, hFcomp, hB⟩ :=
    exists_fiberCompatible_monoidalStackMorphism_of_isAdditiveQuotientPushforward
      (J.over U) sq hp
  have hpU' : IsAdditiveQuotientPushforward (J.over V) ((overmapPull J f).mapArrow.map sq)
      (additiveQuotientPushforward (J.over V) ((overmapPull J f).mapArrow.map sq)) :=
    additiveQuotientPushforward_spec (J.over V) ((overmapPull J f).mapArrow.map sq)
  obtain ⟨FU, hFUcomp, hBU⟩ :=
    exists_fiberCompatible_monoidalStackMorphism_of_isAdditiveQuotientPushforward (J.over V)
      ((overmapPull J f).mapArrow.map sq) hpU'
  obtain ⟨θ, hθ⟩ := quotientPicard_overmapPushforwardFibreIsoFamily J f sq
  refine ⟨⟨fun X => eqToHom (overmapRestrictionFamily_natural_hF J f sq X.as.unop) ≫
      (Cat.Hom.isoMk (θ X.as.unop).symm).hom ≫
      eqToHom (overmapRestrictionFamily_natural_hG J f sq X.as.unop).symm,
    fun {X Y} φ => quotientPicard_overmapPushforward_modificationNaturality J f
      (overmapRestrictionFamily_toStrongTrans J f) sq hp hpU
      θ hθ (overmapRestrictionFamily_natural_hF J f sq)
      (overmapRestrictionFamily_natural_hG J f sq) φ.as.unop⟩,
    fun X => by
      have : IsIso (Cat.Hom.isoMk (θ X.as.unop).symm).hom :=
        ⟨(Cat.Hom.isoMk (θ X.as.unop).symm).inv, Iso.hom_inv_id _, Iso.inv_hom_id _⟩
      exact (inferInstance : IsIso
        ((eqToIso (overmapRestrictionFamily_natural_hF J f sq X.as.unop) ≪≫
          Cat.Hom.isoMk (θ X.as.unop).symm ≪≫
          eqToIso (overmapRestrictionFamily_natural_hG J f sq X.as.unop).symm).hom)),
    fun X => ?_⟩
  obtain ⟨⟨T⟩⟩ := X
  exact PicardStackMorphism.isMonoidal_comp_two_two_conj
    ((additiveQuotientPushforward (J.over U) sq).reindex (Over.map f).op)
    (overmapRestrictionFamily J f x') (overmapRestrictionFamily J f x)
    (additiveQuotientPushforward (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map sq)) ⟨op T⟩ _ _ _ _
    (overmapRestrictionFamily_natural_hT J f sq T)
    (overmapRestrictionFamily_natural_hS J f x' T)
    (overmapRestrictionFamily_natural_hS J f x T)
    (overmapRestrictionFamily_natural_hTU J f sq T)
    (overmapRestrictionFamily_natural_hF J f sq T)
    (overmapRestrictionFamily_natural_hG J f sq T) (θ T)
    ((PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj x)).monoidal ⟨op T⟩)
    ((PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj x')).monoidal ⟨op T⟩)
    ((PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj x)).symmetric ⟨op T⟩)
    ((PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj x')).symmetric
      ⟨op T⟩)
    rfl rfl (overmapPull_symmetric_heq J f x ⟨op T⟩) (overmapPull_symmetric_heq J f x' ⟨op T⟩)
    (fun j₁ j₂ j₃ j₄ h₁ h₂ h₃ h₄ =>
      quotientPicard_overmapPushforward_thetaMonoidal J f sq T hFcomp hFUcomp
        (θ T) (hθ T) j₃
        ((overmapRestrictionFamily_braided J f x ⟨op T⟩).symm.trans h₃) j₄
        (h₄.symm.trans ((overmapPull_pushforward_braided_heq J f sq ⟨op T⟩).trans
          (hBU ⟨op T⟩))) j₁
        (h₁.symm.trans (hB ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩))) j₂
        ((overmapRestrictionFamily_braided J f x' ⟨op T⟩).symm.trans h₂))

/-- The restriction equivalences can be chosen with the prescribed underlying
strong transformations, simultaneously with naturality and composition. -/
theorem quotientPicardOverMapRestriction_concrete
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)] :
    let G := J.overPullback AddCommGrpCat.{w} U
    let S := J.overMapPullback AddCommGrpCat.{w} f
    let D := J.overPullback AddCommGrpCat.{w} V
    let c := eqToIso (congrArg Functor.mapArrow
      (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)
    ∃ q : ∀ x : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}),
        ((PicardStackDiagram.ofArrow (J.over U) x).reindex (Over.map f).op).Hom
          (PicardStackDiagram.ofArrow (J.over V) (S.mapArrow.obj x))
          (PicardStackDiagram.reindexTransition (Over.map f).op
            (quotientPicardRestriction (J.over U) x))
          (quotientPicardRestriction (J.over V) (S.mapArrow.obj x)),
      (∀ x, (q x).toStrongTrans = abelianQuotientStackOverMapRestriction J f x.left x.right x.hom) ∧
      (∀ x, PicardStackDiagram.IsEquivalence (q x)) ∧
      (∀ {x x' : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (s : x ⟶ x'),
        (((additiveQuotientPushforward (J.over U) s).reindex (Over.map f).op).comp
          (q x')).IsIsomorphic
          ((q x).comp (additiveQuotientPushforward (J.over V) (S.mapArrow.map s)))) ∧
      (∀ d : Arrow (Sheaf J AddCommGrpCat.{w}),
        PicardStackDiagram.IsCompositeRestriction (Over.forget U).op (Over.map f).op
          (quotientPicardSliceRestriction J U d) (q (G.mapArrow.obj d))
          (additiveQuotientPushforward (J.over V) (c.hom.app d))
          (quotientPicardSliceRestriction J V d))  := by
  refine ⟨overmapRestrictionFamily J f, overmapRestrictionFamily_toStrongTrans J f, ?_, ?_, ?_⟩
  · intro x
    refine PicardStackDiagram.isEquivalence_of_app_isEquivalence (overmapRestrictionFamily J f x) (fun X => ?_)
    rw [overmapRestrictionFamily_toStrongTrans J f x]
    exact abelianQuotientStackOverMapRestriction_app_isEquivalence J f x.left x.right x.hom
      X.as.unop
  · intro x x' sq
    exact overmapRestrictionFamily_natural J f sq
  · intro d
    exact quotientPicard_overmapCompositeRestriction J f (overmapRestrictionFamily J f)
      (overmapRestrictionFamily_toStrongTrans J f) (overmapRestrictionFamily_braided J f) d


/-- Restriction of the quotient Picard stack along `Over.map f`, for `f : V ⟶ U`:
one family of additive equivalences on arrows of sheaves on `C/U`, natural in the
arrow for additive quotient pushforwards, and compatible with restricting first
to `U` and then along `f` versus restricting directly to `V`. -/
@[blueprint "quotient_picard_over_map_restriction_exists"]
theorem quotientPicardOverMapRestriction_exists
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)] :
    let G := J.overPullback AddCommGrpCat.{w} U
    let S := J.overMapPullback AddCommGrpCat.{w} f
    let D := J.overPullback AddCommGrpCat.{w} V
    let c := eqToIso (congrArg Functor.mapArrow
      (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)
    ∃ q : ∀ x : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}),
        ((PicardStackDiagram.ofArrow (J.over U) x).reindex (Over.map f).op).Hom
          (PicardStackDiagram.ofArrow (J.over V) (S.mapArrow.obj x))
          (PicardStackDiagram.reindexTransition (Over.map f).op
            (quotientPicardRestriction (J.over U) x))
          (quotientPicardRestriction (J.over V) (S.mapArrow.obj x)),
      (∀ x, PicardStackDiagram.IsEquivalence (q x)) ∧
      (∀ {x x' : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (s : x ⟶ x'),
        (((additiveQuotientPushforward (J.over U) s).reindex (Over.map f).op).comp
          (q x')).IsIsomorphic
          ((q x).comp (additiveQuotientPushforward (J.over V) (S.mapArrow.map s)))) ∧
      (∀ d : Arrow (Sheaf J AddCommGrpCat.{w}),
        PicardStackDiagram.IsCompositeRestriction (Over.forget U).op (Over.map f).op
          (quotientPicardSliceRestriction J U d) (q (G.mapArrow.obj d))
          (additiveQuotientPushforward (J.over V) (c.hom.app d))
          (quotientPicardSliceRestriction J V d))  := by
  obtain ⟨q, _, hq⟩ := quotientPicardOverMapRestriction_concrete.{u,v,w} J f
  exact ⟨q, hq⟩

end HodgeAtoms.Stack
