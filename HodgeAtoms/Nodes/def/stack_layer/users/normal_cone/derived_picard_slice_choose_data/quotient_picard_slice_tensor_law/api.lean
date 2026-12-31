module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_tensor_law
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_tensor_law
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.slice_quotient_hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws

public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

open scoped MonoidalCategory

/-- Constructor for `quotientPicardSliceTensorLaw`: the underlying strong
transformation is the quotient stack slice restriction, and on every iterated
slice the tensorator law holds for sections agreeing under the transport. -/
theorem quotientPicardSliceTensorLaw_mk
    {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    (U : C)
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    (ηcan : ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))
      (PicardStackDiagram.reindexTransition (Over.forget U).op
        (quotientPicardRestriction J d))
      (quotientPicardRestriction (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)))
    (h₁ : ηcan.toStrongTrans =
      abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    (h₂ : ∀ (V : Over U) (x y : sliceQuotientObjects J d.left d.right d.hom V.left)
      (W' : Over V),
      letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
        (PicardStackDiagram.ofArrow J d).monoidal ⟨op V.left⟩
      letI : MonoidalCategory
          (sliceQuotientObjects (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).left
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).right
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).hom V) :=
        (PicardStackDiagram.ofArrow (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
      let F : sliceQuotientObjects J d.left d.right d.hom V.left ⥤
          sliceQuotientObjects (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).left
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).right
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).hom V :=
        (ηcan.toStrongTrans.app ⟨op V⟩).toFunctor
      ∀ (pF : (F.obj x).torsor.sheaf.obj.obj (op W'))
        (qF : (F.obj y).torsor.sheaf.obj.obj (op W'))
        (pS : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W')))
        (qS : y.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W'))),
        HEq pS pF → HEq qS qF →
        let μ := @Functor.LaxMonoidal.μ _ _ _ _ _ _ F
          ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y
        HEq
          (μ.toIso.hom.hom.hom.app (op W')
            (quotientPicardSection (J.over U)
              ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).left
              ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).right
              ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).hom V
              (F.obj x) (F.obj y) W' pF qF))
          (quotientPicardSection J d.left d.right d.hom V.left x y
            (V.iteratedSliceForward.obj W') pS qS)) :
    quotientPicardSliceTensorLaw J U d ηcan := ⟨h₁, h₂⟩

/-- In a monoidal category, two maps from the unit to an object isomorphic to the unit
agree when their right whiskerings by that object agree. -/
private theorem eq_of_whiskerRight_eq_of_iso_unit {M : Type*} [Category* M] [MonoidalCategory M]
    {Y : M} (i : Y ≅ 𝟙_ M) (e₁ e₂ : 𝟙_ M ⟶ Y) (h : e₁ ▷ Y = e₂ ▷ Y) : e₁ = e₂ := by
  have h' : e₁ ▷ 𝟙_ M = e₂ ▷ 𝟙_ M := by
    have hc : ∀ e : 𝟙_ M ⟶ Y, e ▷ 𝟙_ M = 𝟙_ M ◁ i.inv ≫ e ▷ Y ≫ Y ◁ i.hom := by
      intro e
      rw [MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp,
        i.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rw [hc e₁, hc e₂, h]
  rw [MonoidalCategory.whiskerRight_id, MonoidalCategory.whiskerRight_id] at h'
  exact (cancel_mono (ρ_ Y).inv).1 ((cancel_epi (ρ_ (𝟙_ M)).hom).1 h')

/-- Two monoidal structures on one functor with the same tensorator have the same unit map. -/
private theorem monoidal_ε_eq_of_μ_eq {M N : Type*} [Category* M] [MonoidalCategory M]
    [Category* N] [MonoidalCategory N] (F : M ⥤ N) (a b : F.Monoidal)
    (hμ : ∀ X Y : M, @Functor.LaxMonoidal.μ _ _ _ _ _ _ F a.toLaxMonoidal X Y =
      @Functor.LaxMonoidal.μ _ _ _ _ _ _ F b.toLaxMonoidal X Y) :
    @Functor.LaxMonoidal.ε _ _ _ _ _ _ F a.toLaxMonoidal =
      @Functor.LaxMonoidal.ε _ _ _ _ _ _ F b.toLaxMonoidal := by
  have h₁ := @Functor.LaxMonoidal.left_unitality _ _ _ _ _ _ F a.toLaxMonoidal (𝟙_ M)
  have h₂ := @Functor.LaxMonoidal.left_unitality _ _ _ _ _ _ F b.toLaxMonoidal (𝟙_ M)
  have i : F.obj (𝟙_ M) ≅ 𝟙_ N :=
    (letI := a
     (Functor.Monoidal.εIso F).symm)
  apply eq_of_whiskerRight_eq_of_iso_unit i
  haveI : IsIso (@Functor.LaxMonoidal.μ _ _ _ _ _ _ F a.toLaxMonoidal (𝟙_ M) (𝟙_ M)) := by
    letI := a
    infer_instance
  apply (cancel_mono (@Functor.LaxMonoidal.μ _ _ _ _ _ _ F a.toLaxMonoidal (𝟙_ M) (𝟙_ M) ≫
    F.map (λ_ (𝟙_ M)).hom)).1
  · exact h₁.symm.trans (h₂.trans (by rw [hμ]))
  
/-- Additive morphisms with the same underlying transformation and the same fibre
tensorators are isomorphic, by the identity modification. -/
private theorem picardStackMorphism_isIsomorphic_of_μ_eq {B : Type*} [Category* B]
    {P Q : PicardStackDiagram B} {hP : P.Transition} {hQ : Q.Transition}
    (f g : P.Hom Q hP hQ) (h : f.toStrongTrans = g.toStrongTrans)
    (hμ : ∀ X : LocallyDiscrete B,
      letI := P.monoidal X
      letI := Q.monoidal X
      letI := P.symmetric X
      letI := Q.symmetric X
      ∀ x y : P.diagram.obj X,
        HEq (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (f.toStrongTrans.app X).toFunctor
              (f.braided X).toMonoidal.toLaxMonoidal x y)
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (g.toStrongTrans.app X).toFunctor
              (g.braided X).toMonoidal.toLaxMonoidal x y)) :
    f.IsIsomorphic g := by
  obtain ⟨s, br, nm⟩ := f
  obtain ⟨s', br', nm'⟩ := g
  dsimp only at h hμ
  subst h
  refine ⟨Pseudofunctor.StrongTrans.Modification.id s, fun X => ?_, fun X => ?_⟩
  · exact (inferInstance : IsIso (𝟙 (s.app X)))
  · letI := P.monoidal X
    letI := Q.monoidal X
    letI := P.symmetric X
    letI := Q.symmetric X
    have hμ' : ∀ x y : P.diagram.obj X,
        @Functor.LaxMonoidal.μ _ _ _ _ _ _ (s.app X).toFunctor
            (br X).toMonoidal.toLaxMonoidal x y =
          @Functor.LaxMonoidal.μ _ _ _ _ _ _ (s.app X).toFunctor
            (br' X).toMonoidal.toLaxMonoidal x y := fun x y => eq_of_heq (hμ X x y)
    have hε := monoidal_ε_eq_of_μ_eq (s.app X).toFunctor (br X).toMonoidal (br' X).toMonoidal hμ'
    change @NatTrans.IsMonoidal _ _ _ _ _ _ (s.app X).toFunctor (s.app X).toFunctor
      (𝟙 (s.app X).toFunctor) (br X).toMonoidal.toLaxMonoidal (br' X).toMonoidal.toLaxMonoidal
    refine @NatTrans.IsMonoidal.mk _ _ _ _ _ _ (s.app X).toFunctor (s.app X).toFunctor
      (𝟙 (s.app X).toFunctor) (br X).toMonoidal.toLaxMonoidal (br' X).toMonoidal.toLaxMonoidal
      ?_ (fun x y => ?_)
    · rw [NatTrans.id_app, Category.comp_id]
      exact hε
    · rw [NatTrans.id_app, NatTrans.id_app, NatTrans.id_app, MonoidalCategory.id_tensorHom_id,
        Category.id_comp, Category.comp_id]
      exact hμ' x y

/-- The selected quotient slice restriction satisfies the tensorator section law. -/
theorem quotientPicardSliceTensorLaw_restriction
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    (U : C)
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) :
    quotientPicardSliceTensorLaw J U d (quotientPicardSliceRestriction J U d) := by
  unfold quotientPicardSliceTensorLaw
  refine ⟨quotientPicardSliceRestriction_eq J U d, ?_⟩
  intro V x y W'
  have hbr := quotientPicardSliceRestriction_braided J U d ⟨op V⟩
  have hs := quotientPicardSliceRestriction_eq J U d
  generalize quotientPicardSliceRestriction J U d = R at hs hbr ⊢
  obtain ⟨s, br, nm⟩ := R
  dsimp only at hs hbr ⊢
  subst hs
  intro pF qF pS qS hp hq
  have hp' := eq_of_heq hp
  have hq' := eq_of_heq hq
  subst hp' hq'
  exact heq_of_eq (quotientPicard_sliceBraidedSel_spec J U d V (br ⟨op V⟩) hbr.symm x y W' pS qS)

/-- A braided slice transport with the tensorator section law is isomorphic to the
selected quotient slice restriction. -/
theorem quotientPicardSliceTensorLaw_isIsomorphic
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    (U : C)
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    (η : ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))
      (PicardStackDiagram.reindexTransition (Over.forget U).op
        (quotientPicardRestriction J d))
      (quotientPicardRestriction (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)))
    (h : quotientPicardSliceTensorLaw J U d η) :
    η.IsIsomorphic (quotientPicardSliceRestriction J U d) := by
  have h' := quotientPicardSliceTensorLaw_restriction J U d
  unfold quotientPicardSliceTensorLaw at h h'
  generalize quotientPicardSliceRestriction J U d = R at h' ⊢
  obtain ⟨hs, ht⟩ := h
  obtain ⟨hs', ht'⟩ := h'
  apply picardStackMorphism_isIsomorphic_of_μ_eq
  · exact hs.trans hs'.symm
  · intro X
    obtain ⟨⟨V⟩⟩ := X
    intro x y
    have a := ht V x y
    have b := ht' V x y
    obtain ⟨s, br, nm⟩ := η
    obtain ⟨s', br', nm'⟩ := R
    dsimp only at a b hs hs' ⊢
    subst hs hs'
    apply heq_of_eq
    apply scalarSliceTensorExt (J.over U) _ _ _ V
    intro W' pF qF
    have e₁ := a W' pF qF pF qF HEq.rfl HEq.rfl
    have e₂ := b W' pF qF pF qF HEq.rfl HEq.rfl
    exact eq_of_heq (e₁.trans e₂.symm)

/-- Slice transports with the tensorator section law commute with additive quotient
pushforwards up to invertible monoidal modification. -/
theorem quotientPicardSliceTensorLaw_pushforward
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    (U : C)
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e)
    (p : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
      (quotientPicardRestriction J d) (quotientPicardRestriction J e))
    (pU : (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).Hom
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e))
      (quotientPicardRestriction (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))
      (quotientPicardRestriction (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)))
    (hp : IsAdditiveQuotientPushforward J (d := d) (e := e) sq p)
    (hpU : IsAdditiveQuotientPushforward (J.over U)
      (d := (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)
      (e := (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map sq) pU)
    (ηd : ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))
      (PicardStackDiagram.reindexTransition (Over.forget U).op
        (quotientPicardRestriction J d))
      (quotientPicardRestriction (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)))
    (hηd : quotientPicardSliceTensorLaw J U d ηd)
    (ηe : ((PicardStackDiagram.ofArrow J e).reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e))
      (PicardStackDiagram.reindexTransition (Over.forget U).op
        (quotientPicardRestriction J e))
      (quotientPicardRestriction (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)))
    (hηe : quotientPicardSliceTensorLaw J U e ηe) :
    ((p.reindex (Over.forget U).op).comp ηe).IsIsomorphic (ηd.comp pU) := by
  have h₁ := PicardStackMorphism.IsIsomorphic.comp
    (PicardStackMorphism.IsIsomorphic.refl (p.reindex (Over.forget U).op))
    (quotientPicardSliceTensorLaw_isIsomorphic J U e ηe hηe)
  have h₂ := (quotientPicardSliceRestriction_compat J U).2 sq p pU hp hpU
  have h₃ := PicardStackMorphism.IsIsomorphic.comp
    (PicardStackMorphism.IsIsomorphic.symm
      (quotientPicardSliceTensorLaw_isIsomorphic J U d ηd hηd))
    (PicardStackMorphism.IsIsomorphic.refl pU)
  exact (h₁.trans h₂).trans h₃

end HodgeAtoms.Stack
