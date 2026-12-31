module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_braided
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_pushforward_tensor_lhs
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.pushforward_generator

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

/-- The right tensor route at a single `V` over `U`: the tensorator of the
composite of the forward functor for `d` with the slice push-forward of the
restricted square over `V` sends the contracted product of the pushed
generators `[fwd p, 0]` and `[fwd q, 0]` to the pushed generator of the
forward transport of the contracted product of `p` and `q`. -/
@[blueprint "quotient_picard_slice_pushforward_tensor_rhs"]
theorem quotientPicard_slicePushforward_tensor_rhs
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e) (V : Over U) :
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).monoidal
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
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V)).toBraidedCategory
    ∀ (Bfd : (fwdFunctor J d.left d.right d.hom U V).Braided),
      HEq (Classical.choose (quotientPicard_sliceBraided J U d V)) Bfd →
    ∀ (BpU : (QuotientObject.slicePushforward
        ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
        ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
        (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).Braided),
      HEq BpU (Classical.choose (QuotientObject.pushforward_local_additive
        (J := J.over U) (d := (J.overPullback AddCommGrpCat.{w} U).map d.hom)
        (d' := (J.overPullback AddCommGrpCat.{w} U).map e.hom) V
        (((J.over U).overPullback AddCommGrpCat.{w} V).map
          ((J.overPullback AddCommGrpCat.{w} U).map sq.left)) 0
        (((J.over U).overPullback AddCommGrpCat.{w} V).map
          ((J.overPullback AddCommGrpCat.{w} U).map sq.right)) 0
        ((((J.over U).overPullback AddCommGrpCat.{w} V).map_commSq
          ((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm))).w)
        ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1) →
    letI : (fwdFunctor J d.left d.right d.hom U V).LaxMonoidal :=
      Bfd.toMonoidal.toLaxMonoidal
    letI : (QuotientObject.slicePushforward
        ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
        ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
        (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).LaxMonoidal :=
      BpU.toMonoidal.toLaxMonoidal
    ∀ (a b : sliceQuotientObjects J d.left d.right d.hom V.left) (W : Over V)
      (p : a.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W)))
      (q : b.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))),
      (Functor.LaxMonoidal.μ
          (fwdFunctor J d.left d.right d.hom U V ⋙
            QuotientObject.slicePushforward
              ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
              ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
              (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)
          a b).toIso.hom.hom.hom.app (op W)
        (quotientPicardSection (J.over U) (e.left.over U) (e.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V
          ((fwdFunctor J d.left d.right d.hom U V ⋙
            QuotientObject.slicePushforward
              ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
              ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
              (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).obj a)
          ((fwdFunctor J d.left d.right d.hom U V ⋙
            QuotientObject.slicePushforward
              ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
              ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
              (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).obj b)
          W
          ((((fwdFunctor J d.left d.right d.hom U V).obj a).torsor.toMap
            ((abelianSheafToGrpSheaf ((J.over U).over V)).map
              (((J.over U).overPullback AddCommGrpCat.{w} V).map
                ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W)
            (fwdOfSection J d.left d.right d.hom U V a W p))
          ((((fwdFunctor J d.left d.right d.hom U V).obj b).torsor.toMap
            ((abelianSheafToGrpSheaf ((J.over U).over V)).map
              (((J.over U).overPullback AddCommGrpCat.{w} V).map
                ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W)
            (fwdOfSection J d.left d.right d.hom U V b W q)))
      = (((fwdFunctor J d.left d.right d.hom U V).obj (a ⊗ b)).torsor.toMap
          ((abelianSheafToGrpSheaf ((J.over U).over V)).map
            (((J.over U).overPullback AddCommGrpCat.{w} V).map
              ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W)
          (fwdOfSection J d.left d.right d.hom U V (a ⊗ b) W
            (quotientPicardSection J d.left d.right d.hom V.left a b
              (V.iteratedSliceForward.obj W) p q)) := by
  intro Bfd hBfd BpU hBpU a b W p q
  letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (PicardStackDiagram.ofArrow J d).monoidal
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
  letI : BraidedCategory
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (inferInstance : SymmetricCategory
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
  letI : BraidedCategory
      (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
    (inferInstance : SymmetricCategory
      (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V)).toBraidedCategory
  have hBpUeq : BpU = Classical.choose (QuotientObject.pushforward_local_additive
      (J := J.over U) (d := (J.overPullback AddCommGrpCat.{w} U).map d.hom)
      (d' := (J.overPullback AddCommGrpCat.{w} U).map e.hom) V
      (((J.over U).overPullback AddCommGrpCat.{w} V).map
        ((J.overPullback AddCommGrpCat.{w} U).map sq.left)) 0
      (((J.over U).overPullback AddCommGrpCat.{w} V).map
        ((J.overPullback AddCommGrpCat.{w} U).map sq.right)) 0
      ((((J.over U).overPullback AddCommGrpCat.{w} V).map_commSq
        ((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm))).w)
      ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1 := eq_of_heq hBpU
  subst hBpUeq
  letI : (fwdFunctor J d.left d.right d.hom U V).LaxMonoidal :=
    Bfd.toMonoidal.toLaxMonoidal
  letI : (QuotientObject.slicePushforward
      ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
      ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
      (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).LaxMonoidal :=
    (Classical.choose (QuotientObject.pushforward_local_additive
      (J := J.over U) (d := (J.overPullback AddCommGrpCat.{w} U).map d.hom)
      (d' := (J.overPullback AddCommGrpCat.{w} U).map e.hom) V
      (((J.over U).overPullback AddCommGrpCat.{w} V).map
        ((J.overPullback AddCommGrpCat.{w} U).map sq.left)) 0
      (((J.over U).overPullback AddCommGrpCat.{w} V).map
        ((J.overPullback AddCommGrpCat.{w} U).map sq.right)) 0
      ((((J.over U).overPullback AddCommGrpCat.{w} V).map_commSq
        ((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm))).w)
      ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1).toMonoidal.toLaxMonoidal
  have app_comp : ∀ {x' y' z' : sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V} (φ : x' ⟶ y') (ψ : y' ⟶ z')
      (s : x'.torsor.sheaf.obj.obj (op W)),
      ((φ ≫ ψ).toIso.hom.hom.hom.app (op W)) s =
        (ψ.toIso.hom.hom.hom.app (op W)) ((φ.toIso.hom.hom.hom.app (op W)) s) := by
    intro x' y' z' φ ψ s
    rfl
  have hμcomp := CategoryTheory.Functor.LaxMonoidal.comp_μ
    (fwdFunctor J d.left d.right d.hom U V)
    (QuotientObject.slicePushforward
      ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
      ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
      (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V) a b
  have h_push := QuotientObject.pushforward_generator (J := J.over U) V
    (((J.over U).overPullback AddCommGrpCat.{w} V).map
      ((J.overPullback AddCommGrpCat.{w} U).map sq.left))
    (((J.over U).overPullback AddCommGrpCat.{w} V).map
      ((J.overPullback AddCommGrpCat.{w} U).map sq.right))
    ((((J.over U).overPullback AddCommGrpCat.{w} V).map_commSq
      ((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm))).w)
    ((fwdFunctor J d.left d.right d.hom U V).obj a)
    ((fwdFunctor J d.left d.right d.hom U V).obj b) W
    (fwdOfSection J d.left d.right d.hom U V a W p)
    (fwdOfSection J d.left d.right d.hom U V b W q)
  have h_push' : ((Functor.LaxMonoidal.μ (QuotientObject.slicePushforward
          ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
          ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
          (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)
        ((fwdFunctor J d.left d.right d.hom U V).obj a)
        ((fwdFunctor J d.left d.right d.hom U V).obj b)).toIso.hom.hom.hom.app (op W))
      (quotientPicardSection (J.over U) (e.left.over U) (e.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V
        ((fwdFunctor J d.left d.right d.hom U V ⋙
          QuotientObject.slicePushforward
            ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
            ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
            (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).obj a)
        ((fwdFunctor J d.left d.right d.hom U V ⋙
          QuotientObject.slicePushforward
            ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
            ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
            (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).obj b)
        W
        ((((fwdFunctor J d.left d.right d.hom U V).obj a).torsor.toMap
          ((abelianSheafToGrpSheaf ((J.over U).over V)).map
            (((J.over U).overPullback AddCommGrpCat.{w} V).map
              ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W)
          (fwdOfSection J d.left d.right d.hom U V a W p))
        ((((fwdFunctor J d.left d.right d.hom U V).obj b).torsor.toMap
          ((abelianSheafToGrpSheaf ((J.over U).over V)).map
            (((J.over U).overPullback AddCommGrpCat.{w} V).map
              ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W)
          (fwdOfSection J d.left d.right d.hom U V b W q)))
    = ((((fwdFunctor J d.left d.right d.hom U V).obj a) ⊗
          ((fwdFunctor J d.left d.right d.hom U V).obj b)).torsor.toMap
        ((abelianSheafToGrpSheaf ((J.over U).over V)).map
          (((J.over U).overPullback AddCommGrpCat.{w} V).map
            ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W)
        (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V
          ((fwdFunctor J d.left d.right d.hom U V).obj a)
          ((fwdFunctor J d.left d.right d.hom U V).obj b) W
          (fwdOfSection J d.left d.right d.hom U V a W p)
          (fwdOfSection J d.left d.right d.hom U V b W q)) := h_push
  have hmap : ∀ (s : (((fwdFunctor J d.left d.right d.hom U V).obj a) ⊗
        ((fwdFunctor J d.left d.right d.hom U V).obj b)).torsor.sheaf.obj.obj (op W)),
      ((QuotientObject.slicePushforward
          ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
          ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
          (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).map
        (Functor.LaxMonoidal.μ (fwdFunctor J d.left d.right d.hom U V) a b)).toIso.hom.hom.hom.app
          (op W)
        (((((fwdFunctor J d.left d.right d.hom U V).obj a) ⊗
            ((fwdFunctor J d.left d.right d.hom U V).obj b)).torsor.toMap
          ((abelianSheafToGrpSheaf ((J.over U).over V)).map
            (((J.over U).overPullback AddCommGrpCat.{w} V).map
              ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) s)
      = (((fwdFunctor J d.left d.right d.hom U V).obj (a ⊗ b)).torsor.toMap
          ((abelianSheafToGrpSheaf ((J.over U).over V)).map
            (((J.over U).overPullback AddCommGrpCat.{w} V).map
              ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W)
          ((Functor.LaxMonoidal.μ (fwdFunctor J d.left d.right d.hom U V) a b).toIso.hom.hom.hom.app
            (op W) s) := by
    intro s
    exact congrFun (congrArg (fun k => k.hom.app (op W))
      (QuotientIso.pushforwardCarrierMap_toMap
        (((J.over U).overPullback AddCommGrpCat.{w} V).map
          ((J.overPullback AddCommGrpCat.{w} U).map sq.left))
        (Functor.LaxMonoidal.μ (fwdFunctor J d.left d.right d.hom U V) a b))) s
  have h_fwd := quotientPicard_slicePushforward_fwdMu J U d V Bfd hBfd a b W p q
  have h_fwd' : (Functor.LaxMonoidal.μ (fwdFunctor J d.left d.right d.hom U V) a b).toIso.hom.hom.hom.app
        (op W)
        (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V
          ((fwdFunctor J d.left d.right d.hom U V).obj a)
          ((fwdFunctor J d.left d.right d.hom U V).obj b) W
          (fwdOfSection J d.left d.right d.hom U V a W p)
          (fwdOfSection J d.left d.right d.hom U V b W q))
      = fwdOfSection J d.left d.right d.hom U V (a ⊗ b) W
          (quotientPicardSection J d.left d.right d.hom V.left a b
            (V.iteratedSliceForward.obj W) p q) := h_fwd
  rw [hμcomp, app_comp, h_push', hmap, h_fwd']

end HodgeAtoms.Stack
