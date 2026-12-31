module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.isMonoidal_eqToHom_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp_four_conj
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_braided
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_naturality_monoidal
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_pushforward_fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_pushforward_naturality
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_pushforward_theta_monoidal
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_public.existsAdditiveQuotientPushforward

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w v' u'

/-- There is a family of slice restriction morphisms, with the quotient
stack slice restriction as underlying strong transformation, that commutes
with additive quotient pushforwards up to invertible monoidal modifications.
The family is part of the assertion: an arbitrary lift with the same
underlying strong transformation need not commute, since that equality does
not determine the monoidal structure. -/
@[blueprint "quotient_picard_slice_pushforward_compat"]
theorem quotientPicard_slicePushforwardCompat
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)] :
    ∃ η : ∀ d : Arrow (Sheaf J AddCommGrpCat.{w}),
        ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
          (PicardStackDiagram.ofArrow (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))
          (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d))
          (quotientPicardRestriction (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)),
      (∀ d, (η d).toStrongTrans =
        abelianQuotientStackSliceRestriction J d.left d.right d.hom U) ∧
      (∀ {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e)
        (p : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
          (quotientPicardRestriction J d) (quotientPicardRestriction J e))
        (pU : (PicardStackDiagram.ofArrow (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).Hom
          (PicardStackDiagram.ofArrow (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e))
          (quotientPicardRestriction (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))
          (quotientPicardRestriction (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e))),
        IsAdditiveQuotientPushforward J sq p →
        IsAdditiveQuotientPushforward (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map sq) pU →
        ((p.reindex (Over.forget U).op).comp (η e)).IsIsomorphic
          ((η d).comp pU)) ∧
      (∀ d X, HEq ((η d).braided X) (quotientPicard_sliceBraidedSel J U d X.as.unop)) := by
  -- one slice restriction family, with the selected slice braided structures
  obtain ⟨η, hη, hηB⟩ : ∃ η : ∀ d : Arrow (Sheaf J AddCommGrpCat.{w}),
        ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
          (PicardStackDiagram.ofArrow (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))
          (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d))
          (quotientPicardRestriction (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)),
      (∀ d, (η d).toStrongTrans =
        abelianQuotientStackSliceRestriction J d.left d.right d.hom U) ∧
      (∀ d X, HEq ((η d).braided X) (quotientPicard_sliceBraidedSel J U d X.as.unop)) := by
    refine ⟨fun d => ⟨abelianQuotientStackSliceRestriction J d.left d.right d.hom U,
      fun X => quotientPicard_sliceBraidedSel J U d X.as.unop, fun {X Y} f => ?_⟩,
      fun d => rfl, fun d X => HEq.rfl⟩
    have h := quotientPicard_sliceNaturalityMonoidal J U d f
    rw [← quotientPicard_sliceBraidedSel_eq, ← quotientPicard_sliceBraidedSel_eq] at h
    exact h
  refine ⟨η, hη, ?_, hηB⟩
  intro d e sq p pU hp hpU
  -- fibre-compatible monoidal stack morphisms for `sq` and for its pullback, once per square
  obtain ⟨F, hFcomp, hB⟩ :=
    exists_fiberCompatible_monoidalStackMorphism_of_isAdditiveQuotientPushforward J sq hp
  obtain ⟨FU, hFUcomp, hBU⟩ :=
    exists_fiberCompatible_monoidalStackMorphism_of_isAdditiveQuotientPushforward (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map sq) hpU
  -- one family of fibre comparisons, used for naturality and monoidality
  obtain ⟨θ, hθ⟩ := quotientPicard_slicePushforwardFibreIsoFamily J U sq
  -- the component functors of the four strong transformations
  have hT : ∀ V : Over U, (p.reindex (Over.forget U).op).toStrongTrans.app ⟨op V⟩ =
      (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).toCatHom := fun V =>
    (congrArg (fun τ => τ.app ⟨op V.left⟩) hp.1).trans
      (QuotientObject.MonoidalStackMorphism.trans_app _ _ _ _ _)
  have hS : ∀ (a : Arrow (Sheaf J AddCommGrpCat.{w})) (V : Over U),
      (η a).toStrongTrans.app ⟨op V⟩ = (fwdFunctor J a.left a.right a.hom U V).toCatHom :=
    fun a V => (congrArg (fun τ => τ.app ⟨op V⟩) (hη a)).trans
      (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J a.left a.right a.hom U V))
  have hTU : ∀ V : Over U, pU.toStrongTrans.app ⟨op V⟩ =
      (QuotientObject.slicePushforward
        ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
        ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
        (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).toCatHom :=
    fun V => (congrArg (fun τ => τ.app ⟨op V⟩) hpU.1).trans
      (QuotientObject.MonoidalStackMorphism.trans_app _ _ _ _ _)
  have hF : ∀ V : Over U, ((p.reindex (Over.forget U).op).comp (η e)).toStrongTrans.app ⟨op V⟩ =
      ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left) ⋙
        (fwdFunctor J e.left e.right e.hom U V)).toCatHom := fun V =>
    congrArg₂ (· ≫ ·) (hT V) (hS e V)
  have hG : ∀ V : Over U, ((η d).comp pU).toStrongTrans.app ⟨op V⟩ =
      ((fwdFunctor J d.left d.right d.hom U V) ⋙
        (QuotientObject.slicePushforward
          ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
          ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
          (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)).toCatHom :=
    fun V => congrArg₂ (· ≫ ·) (hS d V) (hTU V)
  refine ⟨⟨fun X => eqToHom (hF X.as.unop) ≫ (Cat.Hom.isoMk (θ X.as.unop).symm).hom ≫
      eqToHom (hG X.as.unop).symm,
    fun {X Y} f => quotientPicard_slicePushforward_modificationNaturality J U hη sq hp hpU θ hθ
      hF hG f.as.unop⟩, fun X => by
    haveI : IsIso (Cat.Hom.isoMk (θ X.as.unop).symm).hom :=
      ⟨(Cat.Hom.isoMk (θ X.as.unop).symm).inv, Iso.hom_inv_id _, Iso.inv_hom_id _⟩
    show IsIso (eqToHom (hF X.as.unop) ≫ (Cat.Hom.isoMk (θ X.as.unop).symm).hom ≫
      eqToHom (hG X.as.unop).symm)
    exact (inferInstance : IsIso
      ((eqToIso (hF X.as.unop) ≪≫ Cat.Hom.isoMk (θ X.as.unop).symm ≪≫
        eqToIso (hG X.as.unop).symm).hom)), fun X => ?_⟩
  exact isMonoidal_conj_four (hT X.as.unop) (hS e X.as.unop) (hS d X.as.unop) (hTU X.as.unop)
    _ _ _ _ (θ X.as.unop) (fun j₁ j₂ j₃ j₄ h₁ h₂ h₃ h₄ =>
      quotientPicard_slicePushforward_thetaMonoidal J U sq X.as.unop hFcomp hFUcomp (θ X.as.unop)
        (hθ X.as.unop) j₃ ((hηB d X).symm.trans h₃) j₄ (h₄.symm.trans (hBU X)) j₁
        (h₁.symm.trans (hB ((Over.forget U).op.toPseudofunctor.obj X))) j₂
        ((hηB e X).symm.trans h₂))

end HodgeAtoms.Stack
