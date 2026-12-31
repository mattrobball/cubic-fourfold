module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsCompositeRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_braided
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantWeakSerre
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite_theta
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite_fibre
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite_mod_nat
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_public.existsAdditiveQuotientPushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsCompositeRestriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.reindexCompComparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.reindexCompComparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsCompositeRestriction.conj

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w


/-- An isomorphism conjugated by equality-induced morphisms is invertible. -/
private theorem isIso_eqToHom_comp_isoMk_comp_eqToHom {𝒞 : Type*} [Category 𝒞] {X Y Z W : 𝒞}
    (h₁ : X = Y) (h₃ : Z = W) (θ : Y ≅ Z) : IsIso (eqToHom h₁ ≫ θ.hom ≫ eqToHom h₃) := by
  subst h₁
  subst h₃
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ⟨θ.inv, Iso.hom_inv_id θ, Iso.inv_hom_id θ⟩

/-- A slice restriction to `U` given by the quotient stack slice restriction has the forward
slice transport as component at each object over `U`. -/
private theorem overmapComposite_hS1
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    {qU : ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U) (compPullU J U d))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d))
      (quotientPicardRestriction (J.over U) (compPullU J U d))}
    (hqU : qU.toStrongTrans = abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    (V' : Over U) :
    qU.toStrongTrans.app ⟨op V'⟩ = (fwdFunctor J d.left d.right d.hom U V').toCatHom :=
  (congrArg (fun τ => τ.app ⟨op V'⟩) hqU).trans
    (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U V'))

/-- The same slice restriction, reindexed along `f`, has the forward slice transport at
`Over.mk (T.hom ≫ f)` as component at each object `T` over `V`. -/
private theorem overmapComposite_hS1r
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    {qU : ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U) (compPullU J U d))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d))
      (quotientPicardRestriction (J.over U) (compPullU J U d))}
    (hqU : qU.toStrongTrans = abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    (T : Over V) :
    (qU.reindex (Over.map f).op).toStrongTrans.app ⟨op T⟩ = (compFwdU J f d T).toCatHom :=
  overmapComposite_hS1 J U d hqU (Over.mk (T.hom ≫ f))

/-- An over-map restriction given by the quotient stack over-map restriction has the over-map
transport as component at each object over `V`. -/
private theorem overmapComposite_hS2
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    {qM : ((PicardStackDiagram.ofArrow (J.over U) (compPullU J U d)).reindex (Over.map f).op).Hom
      (PicardStackDiagram.ofArrow (J.over V) (compPullVU J f d))
      (PicardStackDiagram.reindexTransition (Over.map f).op
        (quotientPicardRestriction (J.over U) (compPullU J U d)))
      (quotientPicardRestriction (J.over V) (compPullVU J f d))}
    (hqM : qM.toStrongTrans = abelianQuotientStackOverMapRestriction J f
      (compPullU J U d).left (compPullU J U d).right (compPullU J U d).hom)
    (V' : Over V) :
    qM.toStrongTrans.app ⟨op V'⟩ = (compOvermap J f d V').toCatHom :=
  (congrArg (fun τ => τ.app ⟨op V'⟩) hqM).trans
    (Cat.Hom.ext (abelianQuotientStackOverMapRestriction_app_toFunctor J f _ _ _ V'))

/-- The push-forward along the canonical identification has the slice push-forward as component
at each object over `V`. -/
private theorem overmapComposite_hTUc
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    {Fc' : QuotientObject.MonoidalStackMorphism (J.over V)
      (compPullVU J f d).left (compPullVU J f d).right
      (compPullV J V d).left (compPullV J V d).right
      (compPullVU J f d).hom (compPullV J V d).hom
      (fun Y => quotientPicardMonoidal (J.over V) (compPullVU J f d) ⟨op Y⟩)
      (fun Y => quotientPicardMonoidal (J.over V) (compPullV J V d) ⟨op Y⟩)
      (fun Y => quotientPicardSymmetric (J.over V) (compPullVU J f d) ⟨op Y⟩)
      (fun Y => quotientPicardSymmetric (J.over V) (compPullV J V d) ⟨op Y⟩)}
    (hFc' : (additiveQuotientPushforward (J.over V) (compCanonIso J f d)).toStrongTrans =
      Fc'.trans (compCanonIso J f d).left (compCanonIso J f d).right (compCanonIso J f d).w.symm)
    (V' : Over V) :
    (additiveQuotientPushforward (J.over V) (compCanonIso J f d)).toStrongTrans.app ⟨op V'⟩ =
      (compPushC J f d V').toCatHom :=
  (congrArg (fun τ => τ.app ⟨op V'⟩) hFc').trans
    (Fc'.trans_app (compCanonIso J f d).left (compCanonIso J f d).right
      (compCanonIso J f d).w.symm V')

/-- A slice restriction to `V` given by the quotient stack slice restriction has the forward
slice transport as component at each object over `V`. -/
private theorem overmapComposite_hSD
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (V : C)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    {qV : ((PicardStackDiagram.ofArrow J d).reindex (Over.forget V).op).Hom
      (PicardStackDiagram.ofArrow (J.over V) (compPullV J V d))
      (PicardStackDiagram.reindexTransition (Over.forget V).op (quotientPicardRestriction J d))
      (quotientPicardRestriction (J.over V) (compPullV J V d))}
    (hqV : qV.toStrongTrans = abelianQuotientStackSliceRestriction J d.left d.right d.hom V)
    (T : Over V) :
    qV.toStrongTrans.app ⟨op T⟩ = (compFwdV J d T).toCatHom :=
  (congrArg (fun τ => τ.app ⟨op T⟩) hqV).trans
    (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom V T))

/-- The successive composite has the composite of the three transports as component at each
object over `V`. -/
private theorem overmapComposite_hF
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    {qU : ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U) (compPullU J U d))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d))
      (quotientPicardRestriction (J.over U) (compPullU J U d))}
    (hqU : qU.toStrongTrans = abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    {qM : ((PicardStackDiagram.ofArrow (J.over U) (compPullU J U d)).reindex (Over.map f).op).Hom
      (PicardStackDiagram.ofArrow (J.over V) (compPullVU J f d))
      (PicardStackDiagram.reindexTransition (Over.map f).op
        (quotientPicardRestriction (J.over U) (compPullU J U d)))
      (quotientPicardRestriction (J.over V) (compPullVU J f d))}
    (hqM : qM.toStrongTrans = abelianQuotientStackOverMapRestriction J f
      (compPullU J U d).left (compPullU J U d).right (compPullU J U d).hom)
    (T : Over V) :
    ((((PicardStackDiagram.reindexCompComparison (Over.forget U).op (Over.map f).op
      (P := PicardStackDiagram.ofArrow J d) (hP := quotientPicardRestriction J d)).comp
      (qU.reindex (Over.map f).op)).comp qM).comp
      (additiveQuotientPushforward (J.over V) (compCanonIso J f d))).toStrongTrans.app ⟨op T⟩ =
      (compSuccThree J f d T).toCatHom := by
  have hp_c : IsAdditiveQuotientPushforward (J.over V) (compCanonIso J f d)
      (additiveQuotientPushforward (J.over V) (compCanonIso J f d)) :=
    additiveQuotientPushforward_spec (J.over V) (compCanonIso J f d)
  obtain ⟨Fc', hFc'⟩ :=
    isAdditiveQuotientPushforward_exists_trans (J.over V) (compCanonIso J f d) hp_c
  exact PicardStackDiagram.reindexCompComparison_comp_three_app (Over.forget U).op (Over.map f).op
    qU qM (additiveQuotientPushforward (J.over V) (compCanonIso J f d)) ⟨op T⟩
    (overmapComposite_hS1r J f d hqU T) (overmapComposite_hS2 J f d hqM T)
    (overmapComposite_hTUc J f d hFc' T)

/-- The composite restriction condition for arbitrary arrows and morphisms identified with the
canonical ones: the arrows by equalities, the morphisms by their strong transformations and
braided structures. Stated over free arrows so that every identification below is syntactic. -/
private theorem overmapComposite_gen
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    {b : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})}
    {a c : Arrow (Sheaf (J.over V) AddCommGrpCat.{w})}
    (eb : compPullU J U d = b) (ea : compPullVU J f d = a) (ec : compPullV J V d = c)
    (qU : ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U) b)
      (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d))
      (quotientPicardRestriction (J.over U) b))
    (hqU : HEq qU.toStrongTrans (abelianQuotientStackSliceRestriction J d.left d.right d.hom U))
    (hqUb : ∀ X, HEq (qU.braided X) (quotientPicard_sliceBraidedSel J U d X.as.unop))
    (qM : ((PicardStackDiagram.ofArrow (J.over U) b).reindex (Over.map f).op).Hom
      (PicardStackDiagram.ofArrow (J.over V) a)
      (PicardStackDiagram.reindexTransition (Over.map f).op
        (quotientPicardRestriction (J.over U) b))
      (quotientPicardRestriction (J.over V) a))
    (hqM : HEq qM.toStrongTrans (abelianQuotientStackOverMapRestriction J f b.left b.right b.hom))
    (hqMb : ∀ X, HEq (qM.braided X)
      (quotientPicard_overmapBraidedSel J f b.left b.right b.hom X.as.unop))
    (s : a ⟶ c) (hs : HEq s (compCanonIso J f d))
    (qV : ((PicardStackDiagram.ofArrow J d).reindex (Over.forget V).op).Hom
      (PicardStackDiagram.ofArrow (J.over V) c)
      (PicardStackDiagram.reindexTransition (Over.forget V).op (quotientPicardRestriction J d))
      (quotientPicardRestriction (J.over V) c))
    (hqV : HEq qV.toStrongTrans (abelianQuotientStackSliceRestriction J d.left d.right d.hom V))
    (hqVb : ∀ X, HEq (qV.braided X) (quotientPicard_sliceBraidedSel J V d X.as.unop)) :
    PicardStackDiagram.IsCompositeRestriction (Over.forget U).op (Over.map f).op qU qM
      (additiveQuotientPushforward (J.over V) s) qV := by
  subst eb
  subst ea
  subst ec
  obtain rfl := eq_of_heq hs
  have hqU' := eq_of_heq hqU
  have hqM' := eq_of_heq hqM
  have hqV' := eq_of_heq hqV
  have hchoose : ∀ T : Over V, ∃ θ : compSuccThree J f d T ≅ compFwdV J d T,
      ∀ (x : compSrcQuot J d T) (W : Over T)
        (q : ((compSuccTwo J f d T).obj x).torsor.sheaf.obj.obj (op W)),
        (θ.hom.app x).toIso.hom.hom.hom.app (op W)
            ((((compSuccTwo J f d T).obj x).torsor.toMap (compToMapC J f d T)).hom.app (op W) q) =
          fwdOfSection J d.left d.right d.hom V T x W
            (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x
              ((overMapSliceForward f T).obj W)
              (overmapSection J f
                ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
                ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
                ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
                ((compFwdU J f d T).obj x) W q)) :=
    fun T => quotientPicard_overmapCompositeFibreIso J f d T
  choose θ hθ using hchoose
  have hp_c : IsAdditiveQuotientPushforward (J.over V) (compCanonIso J f d)
      (additiveQuotientPushforward (J.over V) (compCanonIso J f d)) :=
    additiveQuotientPushforward_spec (J.over V) (compCanonIso J f d)
  obtain ⟨Fc, hFcComp, hBc⟩ :=
    exists_fiberCompatible_monoidalStackMorphism_of_isAdditiveQuotientPushforward (J.over V)
      (compCanonIso J f d) hp_c
  obtain ⟨Fc', hFc'⟩ :=
    isAdditiveQuotientPushforward_exists_trans (J.over V) (compCanonIso J f d) hp_c
  have hF := overmapComposite_hF J f d hqU' hqM'
  have hG := overmapComposite_hSD J V d hqV'
  refine Eq.mpr (PicardStackDiagram.isCompositeRestriction_def _ _ _ _ _ _)
    ⟨⟨fun X => eqToHom (hF X.as.unop) ≫ (Cat.Hom.isoMk (θ X.as.unop)).hom ≫
      eqToHom (hG X.as.unop).symm,
    fun {X Y} φ => quotientPicard_overmapComposite_modificationNaturality J f d
      hqU' hqM' Fc' hFc' hqV' θ hθ hF hG φ.as.unop⟩,
    fun X => isIso_eqToHom_comp_isoMk_comp_eqToHom (hF X.as.unop) (hG X.as.unop).symm
      (Cat.Hom.isoMk (θ X.as.unop)), fun X => ?_⟩
  obtain ⟨⟨T⟩⟩ := X
  exact PicardStackDiagram.isMonoidal_reindexCompComparison_comp_three_conj
    (Over.forget U).op (Over.map f).op qU qM
    (additiveQuotientPushforward (J.over V) (compCanonIso J f d)) qV ⟨op T⟩
    (compFwdU J f d T) (compOvermap J f d T) (compPushC J f d T) (compFwdV J d T)
    (overmapComposite_hS1r J f d hqU' T) (overmapComposite_hS2 J f d hqM' T)
    (overmapComposite_hTUc J f d hFc' T) (hG T) (hF T) (θ T)
    (fun j₁ e₁ j₂ e₂ j₃ e₃ jG eG =>
      quotientPicard_overmapComposite_thetaMonoidal J f d T hFcComp (θ T) (hθ T)
        j₁ ((hqUb _).symm.trans e₁) j₂ ((hqMb _).symm.trans e₂)
        j₃ (e₃.symm.trans (hBc _)) jG ((hqVb _).symm.trans eG))

/-- Successive restriction first to `U` and then along `f`, followed by the push-forward along
the canonical identification of the two pulled-back arrows, agrees with the direct restriction
to `V` by an invertible monoidal modification. -/
public theorem quotientPicard_overmapCompositeRestriction
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (η : ∀ d : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}),
        ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).Hom
          (PicardStackDiagram.ofArrow (J.over V)
            ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d))
          (PicardStackDiagram.reindexTransition (Over.map f).op
            (quotientPicardRestriction (J.over U) d))
          (quotientPicardRestriction (J.over V)
            ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)))
    (hη : ∀ d, (η d).toStrongTrans =
      abelianQuotientStackOverMapRestriction J f d.left d.right d.hom)
    (hηB : ∀ d X, HEq ((η d).braided X)
      (quotientPicard_overmapBraidedSel J f d.left d.right d.hom X.as.unop)) :
    ∀ d : Arrow (Sheaf J AddCommGrpCat.{w}),
      PicardStackDiagram.IsCompositeRestriction (Over.forget U).op (Over.map f).op
        (quotientPicardSliceRestriction J U d)
        (η ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))
        (additiveQuotientPushforward (J.over V)
          ((eqToIso (congrArg Functor.mapArrow
            (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d))
        (quotientPicardSliceRestriction J V d) := by
  intro d
  exact overmapComposite_gen J f d
    (b := (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)
    (a := (J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))
    (c := (J.overPullback AddCommGrpCat.{w} V).mapArrow.obj d) rfl rfl rfl
    (quotientPicardSliceRestriction J U d) (heq_of_eq (quotientPicardSliceRestriction_eq J U d))
    (quotientPicardSliceRestriction_braided J U d)
    (η ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)) (heq_of_eq (hη _)) (hηB _)
    ((eqToIso (congrArg Functor.mapArrow
      (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d) HEq.rfl
    (quotientPicardSliceRestriction J V d) (heq_of_eq (quotientPicardSliceRestriction_eq J V d))
    (quotientPicardSliceRestriction_braided J V d)

end HodgeAtoms.Stack
