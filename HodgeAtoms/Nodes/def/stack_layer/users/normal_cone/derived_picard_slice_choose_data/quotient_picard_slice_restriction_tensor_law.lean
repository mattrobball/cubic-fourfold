module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_tensor_law
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_tensor_law.api

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w u_1 u_2

/-- The tensorator section law for a braided structure on a functor equal to
`fwdFunctor`, heterogeneously equal to the chosen slice braided structure:
sections of the transported objects that agree with source sections under the
transport are sent by the tensorator to the transported contracted-product
section of the source sections. -/
theorem quotientPicardSliceRestriction_tensorLaw_of_braided
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (V : Over U)
    (G : sliceQuotientObjects J d.left d.right d.hom V.left ⥤
      sliceQuotientObjects (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).left
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).right
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).hom V)
    (hG : G = fwdFunctor J d.left d.right d.hom U V) :
    letI instSrc : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).monoidal ⟨op V.left⟩
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).left
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).right
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).hom V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
    letI instSymSrc : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).symmetric ⟨op V.left⟩
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).left
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).right
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).hom V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
    letI instBrSrc : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).left
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).right
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).hom V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).left
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).right
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).hom V)).toBraidedCategory
    ∀ (Bf : G.Braided)
      (hBf : HEq (Classical.choose (quotientPicard_sliceBraided J U (Arrow.mk d.hom) V)) Bf)
      (x y : sliceQuotientObjects J d.left d.right d.hom V.left) (W' : Over V)
      (pF : (G.obj x).torsor.sheaf.obj.obj (op W'))
      (qF : (G.obj y).torsor.sheaf.obj.obj (op W'))
      (pS : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W')))
      (qS : y.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W')))
      (hp : HEq pS pF) (hq : HEq qS qF),
      HEq
        ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ G
          Bf.toMonoidal.toLaxMonoidal x y).toIso.hom.hom.hom.app (op W')
          (quotientPicardSection (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).left
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).right
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).hom V
            (G.obj x) (G.obj y) W' pF qF))
        (quotientPicardSection J d.left d.right d.hom V.left x y
          (V.iteratedSliceForward.obj W') pS qS) := by
  intro Bf hBf x y W' pF qF pS qS hp hq
  subst hG
  have hspec := abelianQuotientStackSliceRestriction_app_mu_apply_of_braided
    J d.left d.right d.hom U V Bf hBf x y W' pS qS
  have hpF : pF = fwdOfSection J d.left d.right d.hom U V x W' pS :=
    (eq_of_heq ((fwdOfSection_heq J d.left d.right d.hom U V x W' pS).trans hp)).symm
  have hqF : qF = fwdOfSection J d.left d.right d.hom U V y W' qS :=
    (eq_of_heq ((fwdOfSection_heq J d.left d.right d.hom U V y W' qS).trans hq)).symm
  rw [hpF, hqF]
  exact hspec.heq.trans (fwdOfSection_heq J d.left d.right d.hom U V _ W' _)

theorem eqSrcCat
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (V : Over U) :
    ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).diagram.obj ⟨op V⟩ =
      sliceQuotientObjects J d.left d.right d.hom V.left := rfl

theorem eqTgtCat
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (V : Over U) :
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).diagram.obj ⟨op V⟩ =
      sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V := by
  show (abelianQuotientStack (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).left
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).right
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).hom).obj ⟨op V⟩ =
    sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
      ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V
  rfl


/-- Heterogeneous congruence for function application, allowing the domain
and codomain universes to differ. -/
theorem heqCongrApp {α₁ α₂ : Sort u_1} {β₁ β₂ : Sort u_2} {f : α₁ → β₁} {g : α₂ → β₂}
    {a : α₁} {b : α₂} (hβ : β₁ = β₂) (hf : f ≍ g) (ha : a ≍ b) : f a ≍ g b := by
  subst hβ
  obtain rfl : α₁ = α₂ := type_eq_of_heq ha
  cases hf
  cases ha
  exact HEq.rfl


example
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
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
    (hs : ηcan.toStrongTrans =
      abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    (V : Over U)
    (x y : sliceQuotientObjects J d.left d.right d.hom V.left) :
    ((@MonoidalCategoryStruct.tensorObj _ _
      ((PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩).toMonoidalCategoryStruct
      (((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor.obj x)))
      (((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor.obj y))).torsor.sheaf.obj =
    ((@MonoidalCategoryStruct.tensorObj _ _
      ((PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).monoidal ⟨op V⟩).toMonoidalCategoryStruct
      ((fwdFunctor J d.left d.right d.hom U V).obj x))
      ((fwdFunctor J d.left d.right d.hom U V).obj y)).torsor.sheaf.obj := by
  have hG : ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) =
      fwdFunctor J d.left d.right d.hom U V := by
    rw [hs]
    exact abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U V
  exact congrArg (fun (s : Sheaf ((J.over U).over V) (Type w)) => s.obj) (congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by
    congr 1
    all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl))))

/-- Transport of contracted-product sections along the slice restriction
strong transformation: sections agreeing under the transport are sent to
heterogeneously equal contracted-product sections. -/
theorem quotientPicardSliceRestriction_section_heq
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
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
    (hs : ηcan.toStrongTrans =
      abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    (V : Over U)
    (x y : sliceQuotientObjects J d.left d.right d.hom V.left) (W' : Over V)
    (pF : (((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor).obj x).torsor.sheaf.obj.obj (op W'))
    (qF : (((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor).obj y).torsor.sheaf.obj.obj (op W'))
    (pS : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W')))
    (qS : y.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W')))
    (hp : HEq pS pF) (hq : HEq qS qF) :
    HEq
      (quotientPicardSection (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).left
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).right
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).hom V
        (((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor).obj x) (((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor).obj y) W' pF qF)
      (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V
        ((fwdFunctor J d.left d.right d.hom U V).obj x)
        ((fwdFunctor J d.left d.right d.hom U V).obj y) W'
        (fwdOfSection J d.left d.right d.hom U V x W' pS)
        (fwdOfSection J d.left d.right d.hom U V y W' qS)) := by
  have hG : ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) = fwdFunctor J d.left d.right d.hom U V := by
    rw [hs]
    exact abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U V
  have hpF' : (cast (congrArg (fun G => (G.obj x).torsor.sheaf.obj.obj (op W')) hG) pF) =
      fwdOfSection J d.left d.right d.hom U V x W' pS := by
    apply eq_of_heq
    exact (cast_heq _ _).trans (hp.symm.trans (fwdOfSection_heq J d.left d.right d.hom U V x W' pS).symm)
  have hqF' : (cast (congrArg (fun G => (G.obj y).torsor.sheaf.obj.obj (op W')) hG) qF) =
      fwdOfSection J d.left d.right d.hom U V y W' qS := by
    apply eq_of_heq
    exact (cast_heq _ _).trans (hq.symm.trans (fwdOfSection_heq J d.left d.right d.hom U V y W' qS).symm)
  congr 1
  · exact congrArg (fun G => G.obj x) hG
  · exact congrArg (fun G => G.obj y) hG
  · exact (cast_heq _ _).symm.trans hpF'.heq
  · exact (cast_heq _ _).symm.trans hqF'.heq

/-- The monoidal structures of heterogeneously equal braided structures on
the slice restriction fibre functor are heterogeneously equal. -/
theorem quotientPicardSliceRestriction_toMonoidal_heq
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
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
    (hs : ηcan.toStrongTrans =
      abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    (V : Over U) :
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    ∀ (Bf2 : (fwdFunctor J d.left d.right d.hom U V).Braided)
      (hBfEq : HEq (ηcan.braided ⟨op V⟩) Bf2),
      HEq ((ηcan.braided ⟨op V⟩).toMonoidal) (Bf2.toMonoidal) := by
  intro Bf2 hBfEq
  have hG : ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) = fwdFunctor J d.left d.right d.hom U V := by
    rw [hs]
    exact abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U V
  congr 1
  all_goals (first | exact hBfEq | exact eqSrcCat J U d V | exact eqTgtCat J U d V | exact (eqSrcCat J U d V).heq | exact (eqTgtCat J U d V).heq | exact hG | exact hG.heq | exact (congrArg (fun G => G.obj x) hG) | exact (congrArg (fun G => G.obj y) hG) | exact (congrArg (fun G => G.obj x) hG).heq | exact (congrArg (fun G => G.obj y) hG).heq | exact (cast_heq (congrArg MonoidalCategory (eqTgtCat J U d V)) _).symm.trans (rfl : cast (congrArg MonoidalCategory (eqTgtCat J U d V)) _ = _).heq | exact (cast_heq (congrArg BraidedCategory (eqTgtCat J U d V)) _).symm.trans (rfl : cast (congrArg BraidedCategory (eqTgtCat J U d V)) _ = _).heq | exact (cast_heq (congrArg CategoryTheory.Category (eqTgtCat J U d V)) _).symm.trans (rfl : cast (congrArg CategoryTheory.Category (eqTgtCat J U d V)) _ = _).heq | exact (cast_heq (congrArg MonoidalCategory (eqSrcCat J U d V)) _).symm.trans (rfl : cast (congrArg MonoidalCategory (eqSrcCat J U d V)) _ = _).heq | exact (cast_heq (congrArg BraidedCategory (eqSrcCat J U d V)) _).symm.trans (rfl : cast (congrArg BraidedCategory (eqSrcCat J U d V)) _ = _).heq | exact (cast_heq (congrArg CategoryTheory.Category (eqSrcCat J U d V)) _).symm.trans (rfl : cast (congrArg CategoryTheory.Category (eqSrcCat J U d V)) _ = _).heq | rfl | exact HEq.rfl)

/-- The lax monoidal structures of heterogeneously equal braided structures
on the slice restriction fibre functor are heterogeneously equal. -/
theorem quotientPicardSliceRestriction_toLaxMonoidal_heq
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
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
    (hs : ηcan.toStrongTrans =
      abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    (V : Over U) :
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    ∀ (Bf2 : (fwdFunctor J d.left d.right d.hom U V).Braided)
      (hMon : HEq ((ηcan.braided ⟨op V⟩).toMonoidal) (Bf2.toMonoidal)),
      HEq ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) (Bf2.toMonoidal.toLaxMonoidal) := by
  intro Bf2 hMon
  have hG : ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) = fwdFunctor J d.left d.right d.hom U V := by
    rw [hs]
    exact abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U V
  congr 1
  all_goals (first | exact hMon | exact eqSrcCat J U d V | exact eqTgtCat J U d V | exact (eqSrcCat J U d V).heq | exact (eqTgtCat J U d V).heq | exact hG | exact hG.heq | exact (congrArg (fun G => G.obj x) hG) | exact (congrArg (fun G => G.obj y) hG) | exact (congrArg (fun G => G.obj x) hG).heq | exact (congrArg (fun G => G.obj y) hG).heq | exact (cast_heq (congrArg MonoidalCategory (eqTgtCat J U d V)) _).symm.trans (rfl : cast (congrArg MonoidalCategory (eqTgtCat J U d V)) _ = _).heq | exact (cast_heq (congrArg BraidedCategory (eqTgtCat J U d V)) _).symm.trans (rfl : cast (congrArg BraidedCategory (eqTgtCat J U d V)) _ = _).heq | exact (cast_heq (congrArg CategoryTheory.Category (eqTgtCat J U d V)) _).symm.trans (rfl : cast (congrArg CategoryTheory.Category (eqTgtCat J U d V)) _ = _).heq | exact (cast_heq (congrArg MonoidalCategory (eqSrcCat J U d V)) _).symm.trans (rfl : cast (congrArg MonoidalCategory (eqSrcCat J U d V)) _ = _).heq | exact (cast_heq (congrArg BraidedCategory (eqSrcCat J U d V)) _).symm.trans (rfl : cast (congrArg BraidedCategory (eqSrcCat J U d V)) _ = _).heq | exact (cast_heq (congrArg CategoryTheory.Category (eqSrcCat J U d V)) _).symm.trans (rfl : cast (congrArg CategoryTheory.Category (eqSrcCat J U d V)) _ = _).heq | rfl | exact HEq.rfl)

/-- The tensorator isomorphisms of heterogeneously equal lax monoidal
structures on the slice restriction fibre functor are heterogeneously equal. -/
theorem quotientPicardSliceRestriction_mu_toIso_heq
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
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
    (hs : ηcan.toStrongTrans =
      abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    (V : Over U) :
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    ∀ (Bf2 : (fwdFunctor J d.left d.right d.hom U V).Braided)
      (hLax : HEq ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) (Bf2.toMonoidal.toLaxMonoidal))
      (x y : sliceQuotientObjects J d.left d.right d.hom V.left),
      HEq ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ (((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal ⟨op V⟩) _ _ ((PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩) ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y).toIso) ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ (fwdFunctor J d.left d.right d.hom U V) (Bf2.toMonoidal.toLaxMonoidal) x y).toIso) := by
  intro Bf2 hLax x y
  have hG : ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) = fwdFunctor J d.left d.right d.hom U V := by
    rw [hs]
    exact abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U V
  congr 1
  all_goals (first | exact hLax | exact eqSrcCat J U d V | exact eqTgtCat J U d V | exact (eqSrcCat J U d V).heq | exact (eqTgtCat J U d V).heq | exact hG | exact hG.heq | exact (congrArg (fun G => G.obj x) hG) | exact (congrArg (fun G => G.obj y) hG) | exact (congrArg (fun G => G.obj x) hG).heq | exact (congrArg (fun G => G.obj y) hG).heq | exact (cast_heq (congrArg MonoidalCategory (eqTgtCat J U d V)) _).symm.trans (rfl : cast (congrArg MonoidalCategory (eqTgtCat J U d V)) _ = _).heq | exact (cast_heq (congrArg BraidedCategory (eqTgtCat J U d V)) _).symm.trans (rfl : cast (congrArg BraidedCategory (eqTgtCat J U d V)) _ = _).heq | exact (cast_heq (congrArg CategoryTheory.Category (eqTgtCat J U d V)) _).symm.trans (rfl : cast (congrArg CategoryTheory.Category (eqTgtCat J U d V)) _ = _).heq | exact (cast_heq (congrArg MonoidalCategory (eqSrcCat J U d V)) _).symm.trans (rfl : cast (congrArg MonoidalCategory (eqSrcCat J U d V)) _ = _).heq | exact (cast_heq (congrArg BraidedCategory (eqSrcCat J U d V)) _).symm.trans (rfl : cast (congrArg BraidedCategory (eqSrcCat J U d V)) _ = _).heq | exact (cast_heq (congrArg CategoryTheory.Category (eqSrcCat J U d V)) _).symm.trans (rfl : cast (congrArg CategoryTheory.Category (eqSrcCat J U d V)) _ = _).heq | (congr 1; all_goals (first | exact hG | exact (congrArg (fun G => G.obj x) hG) | exact (congrArg (fun G => G.obj y) hG) | exact type_eq_of_heq hLax | rfl)) | rfl | exact HEq.rfl)


/-- The hom components of heterogeneously equal tensorator isomorphisms are heterogeneously equal. -/
theorem quotientPicardSliceRestriction_mu_toIso_hom_heq
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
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
    (hs : ηcan.toStrongTrans =
      abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    (V : Over U) :
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    ∀ (Bf2 : (fwdFunctor J d.left d.right d.hom U V).Braided)
      (x y : sliceQuotientObjects J d.left d.right d.hom V.left)
      (hprev : HEq ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ (((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal ⟨op V⟩) _ _ ((PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩) ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y).toIso) ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ (fwdFunctor J d.left d.right d.hom U V) (Bf2.toMonoidal.toLaxMonoidal) x y).toIso)),
      HEq ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ (((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal ⟨op V⟩) _ _ ((PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩) ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y).toIso.hom) ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ (fwdFunctor J d.left d.right d.hom U V) (Bf2.toMonoidal.toLaxMonoidal) x y).toIso.hom) := by
  intro Bf2 x y hprev
  have hG : ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) =
      fwdFunctor J d.left d.right d.hom U V := by
    rw [hs]
    exact abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U V
  apply heqCongrApp
  · congr 1
    all_goals exact congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl))
  · congr 1
    all_goals (first | exact type_eq_of_heq hprev | exact HEq.rfl | exact congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)) | exact congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl))) | exact congrArg (fun (s : Sheaf ((J.over U).over V) (Type w)) => s.obj) (congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)))))
  · exact hprev

/-- The second hom components of heterogeneously equal tensorator isomorphisms are heterogeneously equal. -/
theorem quotientPicardSliceRestriction_mu_toIso_hom_hom_heq
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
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
    (hs : ηcan.toStrongTrans =
      abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    (V : Over U) :
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    ∀ (Bf2 : (fwdFunctor J d.left d.right d.hom U V).Braided)
      (x y : sliceQuotientObjects J d.left d.right d.hom V.left)
      (hprev : HEq ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ (((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal ⟨op V⟩) _ _ ((PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩) ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y).toIso.hom) ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ (fwdFunctor J d.left d.right d.hom U V) (Bf2.toMonoidal.toLaxMonoidal) x y).toIso.hom)),
      HEq ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ (((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal ⟨op V⟩) _ _ ((PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩) ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y).toIso.hom.hom) ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ (fwdFunctor J d.left d.right d.hom U V) (Bf2.toMonoidal.toLaxMonoidal) x y).toIso.hom.hom) := by
  intro Bf2 x y hprev
  have hG : ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) =
      fwdFunctor J d.left d.right d.hom U V := by
    rw [hs]
    exact abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U V
  apply heqCongrApp
  · congr 1
    all_goals (first | exact eqSrcCat J U d V | exact eqTgtCat J U d V | exact (eqSrcCat J U d V).heq | exact (eqTgtCat J U d V).heq | exact hG | exact hG.heq | exact (congrArg (fun G => G.obj x) hG) | exact (congrArg (fun G => G.obj y) hG) | exact (congrArg (fun G => G.obj x) hG).heq | exact (congrArg (fun G => G.obj y) hG).heq | exact (cast_heq (congrArg MonoidalCategory (eqTgtCat J U d V)) _).symm.trans (rfl : cast (congrArg MonoidalCategory (eqTgtCat J U d V)) _ = _).heq | exact (cast_heq (congrArg BraidedCategory (eqTgtCat J U d V)) _).symm.trans (rfl : cast (congrArg BraidedCategory (eqTgtCat J U d V)) _ = _).heq | exact (cast_heq (congrArg CategoryTheory.Category (eqTgtCat J U d V)) _).symm.trans (rfl : cast (congrArg CategoryTheory.Category (eqTgtCat J U d V)) _ = _).heq | exact (cast_heq (congrArg MonoidalCategory (eqSrcCat J U d V)) _).symm.trans (rfl : cast (congrArg MonoidalCategory (eqSrcCat J U d V)) _ = _).heq | exact (cast_heq (congrArg BraidedCategory (eqSrcCat J U d V)) _).symm.trans (rfl : cast (congrArg BraidedCategory (eqSrcCat J U d V)) _ = _).heq | exact (cast_heq (congrArg CategoryTheory.Category (eqSrcCat J U d V)) _).symm.trans (rfl : cast (congrArg CategoryTheory.Category (eqSrcCat J U d V)) _ = _).heq | exact congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)) | exact congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl))) | exact congrArg (fun (s : Sheaf ((J.over U).over V) (Type w)) => s.obj) (congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)))) | (congr 1; all_goals (congr 1; all_goals (first | exact eqSrcCat J U d V | exact eqTgtCat J U d V | exact hG | exact (congrArg (fun G => G.obj x) hG) | exact (congrArg (fun G => G.obj y) hG) | exact congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)) | exact congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl))) | exact congrArg (fun (s : Sheaf ((J.over U).over V) (Type w)) => s.obj) (congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)))) | rfl | exact HEq.rfl))) | rfl | exact HEq.rfl | (congr 1; all_goals (first | exact eqSrcCat J U d V | exact eqTgtCat J U d V | exact hG | exact (congrArg (fun G => G.obj x) hG) | exact (congrArg (fun G => G.obj y) hG) | exact congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)) | exact congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl))) | exact congrArg (fun (s : Sheaf ((J.over U).over V) (Type w)) => s.obj) (congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)))) | rfl | exact HEq.rfl)))
  · congr 1
    all_goals (first | exact type_eq_of_heq hprev | exact HEq.rfl | exact congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)) | exact congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl))) | exact congrArg (fun (s : Sheaf ((J.over U).over V) (Type w)) => s.obj) (congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)))))
  · exact hprev

/-- The third hom components of heterogeneously equal tensorator isomorphisms are heterogeneously equal. -/
theorem quotientPicardSliceRestriction_mu_toIso_hom_hom_hom_heq
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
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
    (hs : ηcan.toStrongTrans =
      abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    (V : Over U) :
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    ∀ (Bf2 : (fwdFunctor J d.left d.right d.hom U V).Braided)
      (x y : sliceQuotientObjects J d.left d.right d.hom V.left)
      (hprev : HEq ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ (((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal ⟨op V⟩) _ _ ((PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩) ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y).toIso.hom.hom) ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ (fwdFunctor J d.left d.right d.hom U V) (Bf2.toMonoidal.toLaxMonoidal) x y).toIso.hom.hom)),
      HEq ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ (((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal ⟨op V⟩) _ _ ((PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩) ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y).toIso.hom.hom.hom) ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ (fwdFunctor J d.left d.right d.hom U V) (Bf2.toMonoidal.toLaxMonoidal) x y).toIso.hom.hom.hom) := by
  intro Bf2 x y hprev
  have hG : ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) =
      fwdFunctor J d.left d.right d.hom U V := by
    rw [hs]
    exact abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U V
  apply heqCongrApp
  · congr 1
    all_goals (first | exact eqSrcCat J U d V | exact eqTgtCat J U d V | exact (eqSrcCat J U d V).heq | exact (eqTgtCat J U d V).heq | exact hG | exact hG.heq | exact (congrArg (fun G => G.obj x) hG) | exact (congrArg (fun G => G.obj y) hG) | exact (congrArg (fun G => G.obj x) hG).heq | exact (congrArg (fun G => G.obj y) hG).heq | exact (cast_heq (congrArg MonoidalCategory (eqTgtCat J U d V)) _).symm.trans (rfl : cast (congrArg MonoidalCategory (eqTgtCat J U d V)) _ = _).heq | exact (cast_heq (congrArg BraidedCategory (eqTgtCat J U d V)) _).symm.trans (rfl : cast (congrArg BraidedCategory (eqTgtCat J U d V)) _ = _).heq | exact (cast_heq (congrArg CategoryTheory.Category (eqTgtCat J U d V)) _).symm.trans (rfl : cast (congrArg CategoryTheory.Category (eqTgtCat J U d V)) _ = _).heq | exact (cast_heq (congrArg MonoidalCategory (eqSrcCat J U d V)) _).symm.trans (rfl : cast (congrArg MonoidalCategory (eqSrcCat J U d V)) _ = _).heq | exact (cast_heq (congrArg BraidedCategory (eqSrcCat J U d V)) _).symm.trans (rfl : cast (congrArg BraidedCategory (eqSrcCat J U d V)) _ = _).heq | exact (cast_heq (congrArg CategoryTheory.Category (eqSrcCat J U d V)) _).symm.trans (rfl : cast (congrArg CategoryTheory.Category (eqSrcCat J U d V)) _ = _).heq | exact congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)) | exact congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl))) | exact congrArg (fun (s : Sheaf ((J.over U).over V) (Type w)) => s.obj) (congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)))) | (congr 1; all_goals (congr 1; all_goals (first | exact eqSrcCat J U d V | exact eqTgtCat J U d V | exact hG | exact (congrArg (fun G => G.obj x) hG) | exact (congrArg (fun G => G.obj y) hG) | exact congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)) | exact congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl))) | exact congrArg (fun (s : Sheaf ((J.over U).over V) (Type w)) => s.obj) (congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)))) | rfl | exact HEq.rfl))) | rfl | exact HEq.rfl | (congr 1; all_goals (first | exact eqSrcCat J U d V | exact eqTgtCat J U d V | exact hG | exact (congrArg (fun G => G.obj x) hG) | exact (congrArg (fun G => G.obj y) hG) | exact congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)) | exact congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl))) | exact congrArg (fun (s : Sheaf ((J.over U).over V) (Type w)) => s.obj) (congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)))) | rfl | exact HEq.rfl)))
  · congr 1
    all_goals (first | exact type_eq_of_heq hprev | exact HEq.rfl | exact congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)) | exact congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl))) | exact congrArg (fun (s : Sheaf ((J.over U).over V) (Type w)) => s.obj) (congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (by congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | rfl)))))
  · exact hprev

/-- The tensorator hom components of heterogeneously equal lax monoidal
structures on the slice restriction fibre functor are heterogeneously equal
at every section object. -/
theorem quotientPicardSliceRestriction_mu_app_heq
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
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
    (hs : ηcan.toStrongTrans =
      abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    (V : Over U) :
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    ∀ (Bf2 : (fwdFunctor J d.left d.right d.hom U V).Braided)
      (x y : sliceQuotientObjects J d.left d.right d.hom V.left) (W' : Over V)
      (hμ : HEq ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ (((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal ⟨op V⟩) _ _ ((PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩) ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y).toIso) ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ (fwdFunctor J d.left d.right d.hom U V) (Bf2.toMonoidal.toLaxMonoidal) x y).toIso)),
      HEq ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ (((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal ⟨op V⟩) _ _ ((PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩) ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y).toIso.hom.hom.hom.app (op W')) ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ (fwdFunctor J d.left d.right d.hom U V) (Bf2.toMonoidal.toLaxMonoidal) x y).toIso.hom.hom.hom.app (op W')) := by
  intro Bf2 x y W' hμ
  have hhom1 := quotientPicardSliceRestriction_mu_toIso_hom_heq J U d _ hs V Bf2 x y hμ
  have hhom2 := quotientPicardSliceRestriction_mu_toIso_hom_hom_heq J U d _ hs V Bf2 x y hhom1
  have hhom3 := quotientPicardSliceRestriction_mu_toIso_hom_hom_hom_heq J U d _ hs V Bf2 x y hhom2
  have hG : ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) =
      fwdFunctor J d.left d.right d.hom U V := by
    rw [hs]
    exact abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U V
  congr <;> all_goals (first | exact (by ext <;> first | exact hG | rfl) | exact Pseudofunctor.StrongTrans.ext hG | (congr 1; all_goals (first | exact hG | rfl)) | exact congrArg (fun s => s.app ⟨op V⟩) hs | exact hhom3 | exact (congrArg (fun s => s.obj) (congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (congrArg₂ MonoidalCategoryStruct.tensorObj (congrArg (fun G => G.obj x) (type_eq_of_heq happ)) (congrArg (fun G => G.obj y) (type_eq_of_heq happ)))))).heq | exact (congrArg (fun s => s.obj) (congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (congrArg (fun G => G.obj x) (type_eq_of_heq happ))))).heq | exact (congrArg (fun s => s.obj) (congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (congrArg (fun G => G.obj y) (type_eq_of_heq happ))))).heq | exact (congrArg (fun s => s.obj) (congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (congrArg (fun G => G.obj (MonoidalCategoryStruct.tensorObj x y)) (type_eq_of_heq happ))))).heq | exact HEq.rfl | exact (eqTgtCat J U d V).heq | exact (eqSrcCat J U d V).heq | exact hG.heq | exact (cast_heq (congrArg CategoryTheory.Category (eqTgtCat J U d V)) _).symm.trans (rfl : cast (congrArg CategoryTheory.Category (eqTgtCat J U d V)) _ = _).heq | exact (cast_heq (congrArg CategoryTheory.Category (eqSrcCat J U d V)) _).symm.trans (rfl : cast (congrArg CategoryTheory.Category (eqSrcCat J U d V)) _ = _).heq | (congr 1; all_goals (first | exact hG.heq | exact (eqTgtCat J U d V).heq | exact (eqSrcCat J U d V).heq | exact (congrArg (fun G => G.obj x) hG).heq | exact (congrArg (fun G => G.obj y) hG).heq | rfl | exact HEq.rfl)))
/-- The hom functions of heterogeneously equal tensorator components are
heterogeneously equal. -/
theorem quotientPicardSliceRestriction_hom_fun_heq
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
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
    (hs : ηcan.toStrongTrans =
      abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    (V : Over U) :
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    ∀ (Bf2 : (fwdFunctor J d.left d.right d.hom U V).Braided)
      (x y : sliceQuotientObjects J d.left d.right d.hom V.left) (W' : Over V)
      (pF : (((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor.obj x)).torsor.sheaf.obj.obj (op W'))
      (qF : (((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor.obj y)).torsor.sheaf.obj.obj (op W'))
      (pS : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W')))
      (qS : y.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W')))
      (happ : HEq ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ (((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal ⟨op V⟩) _ _ ((PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩) ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y).toIso.hom.hom.hom.app (op W')) ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ (fwdFunctor J d.left d.right d.hom U V) (Bf2.toMonoidal.toLaxMonoidal) x y).toIso.hom.hom.hom.app (op W')))
      (hsec : HEq
        (quotientPicardSection (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).left
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).right
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).hom V
          (((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor.obj x))
          (((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor.obj y)) W' pF qF)
        (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V
          ((fwdFunctor J d.left d.right d.hom U V).obj x)
          ((fwdFunctor J d.left d.right d.hom U V).obj y) W'
          (fwdOfSection J d.left d.right d.hom U V x W' pS)
          (fwdOfSection J d.left d.right d.hom U V y W' qS))),
      HEq (ConcreteCategory.hom ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ (((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal ⟨op V⟩) _ _ ((PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩) ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y).toIso.hom.hom.hom.app (op W')))
        (ConcreteCategory.hom ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ (fwdFunctor J d.left d.right d.hom U V) (Bf2.toMonoidal.toLaxMonoidal) x y).toIso.hom.hom.hom.app (op W'))) := by
  intro Bf2 x y W' pF qF pS qS happ hsec
  have hG : ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) =
      fwdFunctor J d.left d.right d.hom U V := by
    rw [hs]
    exact abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U V
  apply heqCongrApp
  · congr 1
    · exact type_eq_of_heq hsec
    · congr 1
      all_goals (congr 1; all_goals (congr 1; all_goals (first | exact congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (congrArg (fun G => G.obj x) hG)) | exact congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (congrArg (fun G => G.obj y) hG)) | exact congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (congrArg (fun G => G.obj (MonoidalCategoryStruct.tensorObj x y)) hG)) | exact congrArg QuotientObject.torsor (congrArg (fun G => G.obj x) hG) | exact congrArg QuotientObject.torsor (congrArg (fun G => G.obj y) hG) | exact congrArg QuotientObject.torsor (congrArg (fun G => G.obj (MonoidalCategoryStruct.tensorObj x y)) hG) | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | exact congrArg (fun G => G.obj (MonoidalCategoryStruct.tensorObj x y)) hG | (congr 1; all_goals (congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG))))))
  · congr 1
    all_goals (congr 1; all_goals (congr 1; all_goals (first | exact congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (congrArg (fun G => G.obj x) hG)) | exact congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (congrArg (fun G => G.obj y) hG)) | exact congrArg Sheaf.Torsor.sheaf (congrArg QuotientObject.torsor (congrArg (fun G => G.obj (MonoidalCategoryStruct.tensorObj x y)) hG)) | exact congrArg QuotientObject.torsor (congrArg (fun G => G.obj x) hG) | exact congrArg QuotientObject.torsor (congrArg (fun G => G.obj y) hG) | exact congrArg QuotientObject.torsor (congrArg (fun G => G.obj (MonoidalCategoryStruct.tensorObj x y)) hG) | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG | exact congrArg (fun G => G.obj (MonoidalCategoryStruct.tensorObj x y)) hG | exact type_eq_of_heq happ | (congr 1; all_goals (congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG))) | (congr 1; all_goals (congr 1; all_goals (congr 1; all_goals (first | exact congrArg (fun G => G.obj x) hG | exact congrArg (fun G => G.obj y) hG)))))))
  · exact happ


/-- The braided structure of the slice restriction transported along the
forward functor identification, heterogeneously equal both to the chosen
slice braided structure and to the braided structure of the restriction. -/
theorem quotientPicardSliceRestriction_cast_braided_exists
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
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
    (hs : ηcan.toStrongTrans =
      abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    (V : Over U) :
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    ∀ (hBf : HEq (Classical.choose (quotientPicard_sliceBraided J U (Arrow.mk d.hom) V)) (ηcan.braided ⟨op V⟩)),
    ∃ Bf2 : (fwdFunctor J d.left d.right d.hom U V).Braided,
      HEq (Classical.choose (quotientPicard_sliceBraided J U (Arrow.mk d.hom) V)) Bf2 ∧
      HEq (ηcan.braided ⟨op V⟩) Bf2 := by
  have hG : ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) =
      fwdFunctor J d.left d.right d.hom U V := by
    rw [hs]
    exact abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U V
  letI instSrc : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).monoidal
      ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI instTgt : MonoidalCategory
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).monoidal ⟨op V⟩
  letI instSymSrc : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).symmetric
      ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI instSymTgt : SymmetricCategory
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).symmetric ⟨op V⟩
  letI instBrSrc : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (inferInstance : SymmetricCategory
      (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
  letI instBrTgt : BraidedCategory
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (inferInstance : SymmetricCategory
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
  intro hBf
  refine ⟨cast (congrArg (fun G => @Functor.Braided
      (sliceQuotientObjects J d.left d.right d.hom V.left) _ instSrc instBrSrc
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) _ instTgt instBrTgt G) hG)
    (ηcan.braided ⟨op V⟩), ?_, ?_⟩
  · exact (hBf).trans (cast_heq _ _).symm
  · exact (cast_heq _ _).symm

/-- The tensorator section law for an abstract slice restriction strong
transformation: sections agreeing under the transport are sent by the
tensorator to the transported contracted-product section. Stated for a
variable `ηcan` so the final assembly is a single explicit application. -/
theorem quotientPicardSliceRestriction_tensorLaw_aux
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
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
    (hs : ηcan.toStrongTrans =
      abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    (V : Over U) :
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    ∀ (x y : sliceQuotientObjects J d.left d.right d.hom V.left) (W' : Over V)
      (pF : (((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor).obj x).torsor.sheaf.obj.obj (op W'))
      (qF : (((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor).obj y).torsor.sheaf.obj.obj (op W'))
      (pS : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W')))
      (qS : y.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W')))
      (hp : HEq pS pF) (hq : HEq qS qF)
      (hBf : HEq (Classical.choose (quotientPicard_sliceBraided J U (Arrow.mk d.hom) V))
        (ηcan.braided ⟨op V⟩)),
      HEq ((ConcreteCategory.hom ((@CategoryTheory.Functor.LaxMonoidal.μ _ _
        (((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal ⟨op V⟩) _ _
        ((PicardStackDiagram.ofArrow (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩)
        ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor)
        ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y).toIso.hom.hom.hom.app (op W'))).toFun
        (quotientPicardSection (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).left
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).right
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).hom V
          (((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor).obj x)
          (((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor).obj y) W' pF qF))
        (quotientPicardSection J d.left d.right d.hom V.left x y
          (V.iteratedSliceForward.obj W') pS qS) := by
  intro x y W' pF qF pS qS hp hq hBf
  obtain ⟨Bf2, hBf2, hBfEq⟩ :=
    quotientPicardSliceRestriction_cast_braided_exists J U d ηcan hs V hBf
  have hspec := abelianQuotientStackSliceRestriction_app_mu_apply_of_braided
    J d.left d.right d.hom U V Bf2 hBf2 x y W' pS qS
  have hsec := quotientPicardSliceRestriction_section_heq J U d ηcan hs V x y W' pF qF pS qS hp hq
  have hMon := quotientPicardSliceRestriction_toMonoidal_heq J U d ηcan hs V Bf2 hBfEq
  have hLax := quotientPicardSliceRestriction_toLaxMonoidal_heq J U d ηcan hs V Bf2 hMon
  have hμ := quotientPicardSliceRestriction_mu_toIso_heq J U d ηcan hs V Bf2 hLax x y
  have happ := quotientPicardSliceRestriction_mu_app_heq J U d ηcan hs V Bf2 x y W' hμ
  have hhomFun := quotientPicardSliceRestriction_hom_fun_heq J U d ηcan hs V Bf2 x y W' pF qF pS qS happ hsec
  have hG : ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor) =
      fwdFunctor J d.left d.right d.hom U V := by
    rw [hs]
    exact abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U V
  refine HEq.trans ?_ (hspec.heq.trans (fwdOfSection_heq J d.left d.right d.hom U V _ W' _))
  apply heqCongrApp
  · exact congrArg (fun G => (G.obj (@MonoidalCategoryStruct.tensorObj _ _
        (((PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).monoidal
          ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)).toMonoidalCategoryStruct) x y)).torsor.sheaf.obj.obj (op W')) hG
  · have key : HEq (ConcreteCategory.hom ((@CategoryTheory.Functor.LaxMonoidal.μ _ _
        (((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal ⟨op V⟩) _ _
        ((PicardStackDiagram.ofArrow (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩)
        ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor)
        ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y).toIso.hom.hom.hom.app (op W'))).toFun
        ((cast (type_eq_of_heq hhomFun).symm (ConcreteCategory.hom ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _
        (fwdFunctor J d.left d.right d.hom U V) (Bf2.toMonoidal.toLaxMonoidal) x y).toIso.hom.hom.hom.app (op W')))).toFun) :=
      hhomFun.rec (motive := fun {β : Type w} (b : β) (hh : (ConcreteCategory.hom ((@CategoryTheory.Functor.LaxMonoidal.μ _ _
        (((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal ⟨op V⟩) _ _
        ((PicardStackDiagram.ofArrow (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩)
        ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor)
        ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y).toIso.hom.hom.hom.app (op W'))) ≍ b) =>
        HEq (ConcreteCategory.hom ((@CategoryTheory.Functor.LaxMonoidal.μ _ _
        (((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal ⟨op V⟩) _ _
        ((PicardStackDiagram.ofArrow (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩)
        ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor)
        ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y).toIso.hom.hom.hom.app (op W'))).toFun ((cast (type_eq_of_heq hh).symm b).toFun)) HEq.rfl
    refine key.trans ?_
    congr 1
    all_goals (try exact cast_heq _ _)
    all_goals (try exact (cast_heq _ _).trans HEq.rfl)
    all_goals (try exact hG)
    all_goals (try exact congrArg (fun G => (MonoidalCategoryStruct.tensorObj (G.obj x) (G.obj y)).torsor.sheaf.obj) hG)
    all_goals (try exact congrArg (fun G => (G.obj (@MonoidalCategoryStruct.tensorObj _ _
        (((PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).monoidal
          ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)).toMonoidalCategoryStruct) x y)).torsor.sheaf.obj) hG)
    all_goals (congr 1 <;> first
      | exact hG
      | rfl
      | exact congrArg (fun G => (@MonoidalCategoryStruct.tensorObj _ _
          (((PicardStackDiagram.ofArrow (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d.hom))).monoidal ⟨op V⟩).toMonoidalCategoryStruct) (G.obj x) (G.obj y)).torsor.sheaf.obj) hG
      | exact congrArg (fun G => (G.obj (@MonoidalCategoryStruct.tensorObj _ _
          (((PicardStackDiagram.ofArrow J (Arrow.mk d.hom)).monoidal
            ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)).toMonoidalCategoryStruct) x y)).torsor.sheaf.obj) hG)
  · exact hsec

end HodgeAtoms.Stack
