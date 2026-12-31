module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_braided
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_pushforward_fibre_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.pushforward_generator

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

/-- The tensorator of every braided structure on the forward functor for `e`
at `V` heterogeneously equal to the chosen slice braided structure sends
contracted products of forward transports to the forward transport of the
contracted product, in the fibre structures of
`quotient_picard_slice_pushforward_tensor_lhs`. This is
`abelianQuotientStackSliceRestriction_app_mu_apply_of_braided` with the
arrow `e` and the fibre structures written as in that theorem. -/
@[blueprint "quotient_picard_slice_pushforward_fwd_mu"]
theorem quotientPicard_slicePushforward_fwdMu
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (e : Arrow (Sheaf J AddCommGrpCat.{w})) (V : Over U) :
    letI : MonoidalCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
      (PicardStackDiagram.ofArrow J e).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
      (PicardStackDiagram.ofArrow J e).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J e.left e.right e.hom V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V)).toBraidedCategory
    ∀ (Bfe : (fwdFunctor J e.left e.right e.hom U V).Braided),
      HEq (Classical.choose (quotientPicard_sliceBraided J U e V)) Bfe →
    ∀ (a' b' : sliceQuotientObjects J e.left e.right e.hom V.left) (W : Over V)
      (p' : a'.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W)))
      (q' : b'.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))),
      ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ _ Bfe.toMonoidal.toLaxMonoidal
          a' b').toIso.hom.hom.hom.app (op W)
        (quotientPicardSection (J.over U) (e.left.over U) (e.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V
          ((fwdFunctor J e.left e.right e.hom U V).obj a')
          ((fwdFunctor J e.left e.right e.hom U V).obj b') W
          (fwdOfSection J e.left e.right e.hom U V a' W p')
          (fwdOfSection J e.left e.right e.hom U V b' W q')))
      = fwdOfSection J e.left e.right e.hom U V (a' ⊗ b') W
          (quotientPicardSection J e.left e.right e.hom V.left a' b'
            (V.iteratedSliceForward.obj W) p' q') := by
  intro Bfe hBfe a' b' W p' q'
  exact Classical.choose_spec (quotientPicard_sliceBraided J U e V)
    Bfe hBfe a' b' W p' q'

/-- The left tensor route at a single `V` over `U`: the tensorator of the
composite slice push-forward over `V.left` followed by the forward functor
for `e`, followed by the inverse fibre comparison of
`quotientPicard_slicePushforwardFibreIso`, sends the contracted product of
the forward transports of the pushed generators `[p, 0]` and `[q, 0]` to
the pushed forward transport of the contracted product of `p` and `q`. -/
@[blueprint "quotient_picard_slice_pushforward_tensor_lhs"]
theorem quotientPicard_slicePushforward_tensor_lhs
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e) (V : Over U) :
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
      (PicardStackDiagram.ofArrow J e).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
      (PicardStackDiagram.ofArrow J e).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J e.left e.right e.hom V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V)).toBraidedCategory
    ∀ (Bfe : (fwdFunctor J e.left e.right e.hom U V).Braided),
      HEq (Classical.choose (quotientPicard_sliceBraided J U e V)) Bfe →
    ∀ (BpL : (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).Braided),
      HEq BpL (Classical.choose (QuotientObject.pushforward_local_additive
        (J := J) (d := d.hom) (d' := e.hom) V.left
        ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left) 0
        ((J.overPullback AddCommGrpCat.{w} V.left).map sq.right) 0
        (((J.overPullback AddCommGrpCat.{w} V.left).map_commSq
          (CommSq.mk sq.w.symm)).w)
        ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1) →
    letI : (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).LaxMonoidal :=
      BpL.toMonoidal.toLaxMonoidal
    letI : (fwdFunctor J e.left e.right e.hom U V).LaxMonoidal :=
      Bfe.toMonoidal.toLaxMonoidal
    ∀ (a b : sliceQuotientObjects J d.left d.right d.hom V.left) (W : Over V)
      (p : a.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W)))
      (q : b.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))),
      (Functor.LaxMonoidal.μ
          (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left ⋙
            fwdFunctor J e.left e.right e.hom U V) a b ≫
        (Classical.choose (quotientPicard_slicePushforwardFibreIso J U sq V)).symm.hom.app
          (a ⊗ b)).toIso.hom.hom.hom.app (op W)
        (quotientPicardSection (J.over U) (e.left.over U) (e.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left ⋙
            fwdFunctor J e.left e.right e.hom U V).obj a)
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left ⋙
            fwdFunctor J e.left e.right e.hom U V).obj b) W
          (fwdOfSection J e.left e.right e.hom U V
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a) W
            ((a.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
              ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
              (op (V.iteratedSliceForward.obj W)) p))
          (fwdOfSection J e.left e.right e.hom U V
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b) W
            ((b.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
              ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
              (op (V.iteratedSliceForward.obj W)) q)))
      = (((fwdFunctor J d.left d.right d.hom U V).obj (a ⊗ b)).torsor.toMap
          ((abelianSheafToGrpSheaf ((J.over U).over V)).map
            (((J.over U).overPullback AddCommGrpCat.{w} V).map
              ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W)
          (fwdOfSection J d.left d.right d.hom U V (a ⊗ b) W
            (quotientPicardSection J d.left d.right d.hom V.left a b
              (V.iteratedSliceForward.obj W) p q)) := by
  intro Bfe hBfe BpL hBpL a b W p q
  letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (PicardStackDiagram.ofArrow J d).monoidal
      ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : MonoidalCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
    (PicardStackDiagram.ofArrow J e).monoidal
      ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : MonoidalCategory
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
  letI : MonoidalCategory
      (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).monoidal ⟨op V⟩
  letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (PicardStackDiagram.ofArrow J d).symmetric
      ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : SymmetricCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
    (PicardStackDiagram.ofArrow J e).symmetric
      ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : SymmetricCategory
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
  letI : SymmetricCategory
      (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).symmetric ⟨op V⟩
  letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (inferInstance : SymmetricCategory
      (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
  letI : BraidedCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
    (inferInstance : SymmetricCategory
      (sliceQuotientObjects J e.left e.right e.hom V.left)).toBraidedCategory
  letI : BraidedCategory
      (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
    (inferInstance : SymmetricCategory
      (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V)).toBraidedCategory
  letI : (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).LaxMonoidal :=
    BpL.toMonoidal.toLaxMonoidal
  letI : (fwdFunctor J e.left e.right e.hom U V).LaxMonoidal :=
    Bfe.toMonoidal.toLaxMonoidal
  have app_comp : ∀ {x' y' z' : sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V} (φ : x' ⟶ y') (ψ : y' ⟶ z')
      (s : x'.torsor.sheaf.obj.obj (op W)),
      ((φ ≫ ψ).toIso.hom.hom.hom.app (op W)) s =
        (ψ.toIso.hom.hom.hom.app (op W)) ((φ.toIso.hom.hom.hom.app (op W)) s) := by
    intro x' y' z' φ ψ s
    rfl
  have hμcomp := CategoryTheory.Functor.LaxMonoidal.comp_μ
    (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left)
    (fwdFunctor J e.left e.right e.hom U V) a b
  have h_fwd := quotientPicard_slicePushforward_fwdMu J U e V Bfe hBfe
    ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a)
    ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b) W
    ((a.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
      ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
      (op (V.iteratedSliceForward.obj W)) p)
    ((b.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
      ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
      (op (V.iteratedSliceForward.obj W)) q)
  have h_push := QuotientObject.pushforward_generator (J := J) V.left
    ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left)
    ((J.overPullback AddCommGrpCat.{w} V.left).map sq.right)
    (((J.overPullback AddCommGrpCat.{w} V.left).map_commSq (CommSq.mk sq.w.symm)).w)
    a b (V.iteratedSliceForward.obj W) p q
  have hBpLeq : BpL = Classical.choose (QuotientObject.pushforward_local_additive
      (J := J) (d := d.hom) (d' := e.hom) V.left
      ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left) 0
      ((J.overPullback AddCommGrpCat.{w} V.left).map sq.right) 0
      (((J.overPullback AddCommGrpCat.{w} V.left).map_commSq (CommSq.mk sq.w.symm)).w)
      ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1 := eq_of_heq hBpL
  subst hBpLeq
  have hθ := Classical.choose_spec (quotientPicard_slicePushforwardFibreIso J U sq V)
  have hθ1 := hθ (a ⊗ b) W (fwdOfSection J d.left d.right d.hom U V (a ⊗ b) W
    (quotientPicardSection J d.left d.right d.hom V.left a b
      (V.iteratedSliceForward.obj W) p q))
  have hred : fwdSection J d.left d.right d.hom U V (a ⊗ b) W
        (fwdOfSection J d.left d.right d.hom U V (a ⊗ b) W
          (quotientPicardSection J d.left d.right d.hom V.left a b
            (V.iteratedSliceForward.obj W) p q))
      = quotientPicardSection J d.left d.right d.hom V.left a b
          (V.iteratedSliceForward.obj W) p q :=
    fwdSection_fwdOfSection J d.left d.right d.hom U V (a ⊗ b) W _
  rw [hred] at hθ1
  have h_inv : ((Classical.choose
        (quotientPicard_slicePushforwardFibreIso J U sq V)).symm.hom.app (a ⊗ b)).toIso.hom.hom.hom.app
        (op W)
        (fwdOfSection J e.left e.right e.hom U V
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj (a ⊗ b)) W
          (((a ⊗ b).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
            ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
            (op (V.iteratedSliceForward.obj W))
            (quotientPicardSection J d.left d.right d.hom V.left a b
              (V.iteratedSliceForward.obj W) p q)))
      = (((fwdFunctor J d.left d.right d.hom U V).obj (a ⊗ b)).torsor.toMap
          ((abelianSheafToGrpSheaf ((J.over U).over V)).map
            (((J.over U).overPullback AddCommGrpCat.{w} V).map
              ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W)
          (fwdOfSection J d.left d.right d.hom U V (a ⊗ b) W
            (quotientPicardSection J d.left d.right d.hom V.left a b
              (V.iteratedSliceForward.obj W) p q)) := by
    rw [← hθ1]
    have hcomp : (Classical.choose
          (quotientPicard_slicePushforwardFibreIso J U sq V)).hom.app (a ⊗ b) ≫
        (Classical.choose
          (quotientPicard_slicePushforwardFibreIso J U sq V)).symm.hom.app (a ⊗ b) = 𝟙 _ := by
      simp only [Iso.symm_hom, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app]
    refine Eq.trans (app_comp _ _ _).symm ?_
    rw [hcomp]
    rfl
  have h_fwd' : ((Functor.LaxMonoidal.μ (fwdFunctor J e.left e.right e.hom U V)
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a)
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b)).toIso.hom.hom.hom.app
        (op W))
      (quotientPicardSection (J.over U) (e.left.over U) (e.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left ⋙
              fwdFunctor J e.left e.right e.hom U V).obj a)
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left ⋙
              fwdFunctor J e.left e.right e.hom U V).obj b) W
        (fwdOfSection J e.left e.right e.hom U V
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a) W
          ((a.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
            ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
            (op (V.iteratedSliceForward.obj W)) p))
        (fwdOfSection J e.left e.right e.hom U V
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b) W
          ((b.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
            ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
            (op (V.iteratedSliceForward.obj W)) q)))
    = fwdOfSection J e.left e.right e.hom U V
        (((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a) ⊗
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b)) W
        (quotientPicardSection J e.left e.right e.hom V.left
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a)
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b)
          (V.iteratedSliceForward.obj W)
          ((a.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
            ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
            (op (V.iteratedSliceForward.obj W)) p)
          ((b.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
            ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
            (op (V.iteratedSliceForward.obj W)) q)) := h_fwd
  have hmap : ((fwdFunctor J e.left e.right e.hom U V).map
        (Functor.LaxMonoidal.μ
          (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left) a b)).toIso.hom.hom.hom.app
        (op W)
      (fwdOfSection J e.left e.right e.hom U V
        (((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a) ⊗
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b)) W
        (quotientPicardSection J e.left e.right e.hom V.left
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a)
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b)
          (V.iteratedSliceForward.obj W)
          ((a.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
            ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
            (op (V.iteratedSliceForward.obj W)) p)
          ((b.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
            ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
            (op (V.iteratedSliceForward.obj W)) q)))
    = fwdOfSection J e.left e.right e.hom U V
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj (a ⊗ b)) W
        ((Functor.LaxMonoidal.μ
            (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left) a b).toIso.hom.hom.hom.app
          (op (V.iteratedSliceForward.obj W))
          (quotientPicardSection J e.left e.right e.hom V.left
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a)
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b)
            (V.iteratedSliceForward.obj W)
            ((a.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
              ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
              (op (V.iteratedSliceForward.obj W)) p)
            ((b.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
              ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
              (op (V.iteratedSliceForward.obj W)) q))) :=
    fwdFunctor_map_app J e.left e.right e.hom U V _ W _
  have hpush' : ((Functor.LaxMonoidal.μ
          (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left) a b).toIso.hom.hom.hom.app
        (op (V.iteratedSliceForward.obj W)))
      (quotientPicardSection J e.left e.right e.hom V.left
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a)
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b)
        (V.iteratedSliceForward.obj W)
        ((a.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
          ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
          (op (V.iteratedSliceForward.obj W)) p)
        ((b.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
          ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
          (op (V.iteratedSliceForward.obj W)) q))
    = (((a ⊗ b).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
        ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
        (op (V.iteratedSliceForward.obj W)))
      (quotientPicardSection J d.left d.right d.hom V.left a b
        (V.iteratedSliceForward.obj W) p q) := h_push
  refine Eq.trans (app_comp _ _ _) ?_
  rw [hμcomp, app_comp, h_fwd', hmap, hpush']
  exact h_inv

end HodgeAtoms.Stack
