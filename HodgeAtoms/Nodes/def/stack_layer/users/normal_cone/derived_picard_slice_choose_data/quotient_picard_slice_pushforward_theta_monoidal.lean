module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_braided
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_pushforward_tensor_lhs
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_pushforward_tensor_rhs
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.pushforward_generator
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
import StacksFrontier.CategoryTheory.Monoidal.NatTransIsMonoidalOfTensor

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

/-- Extensionality for maps out of `G a ⊗ G b`: two maps agree once they agree on the
contracted products of the pushed generators of the forward transports of `a` and `b`. -/
private theorem thetaMonoidal_local_ext
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e) (V : Over U) :
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).monoidal ⟨op V⟩
    ∀ (a b : sliceQuotientObjects J d.left d.right d.hom V.left) {z : sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V}
    {φ ψ : ((fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)).obj a ⊗ ((fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)).obj b ⟶ z},
    (∀ (W : Over V) (s : ((fwdFunctor J d.left d.right d.hom U V).obj a).torsor.sheaf.obj.obj (op W))
      (t : ((fwdFunctor J d.left d.right d.hom U V).obj b).torsor.sheaf.obj.obj (op W)),
      φ.toIso.hom.hom.hom.app (op W)
          (quotientPicardSection (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V (((fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)).obj a) (((fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)).obj b) W ((((fwdFunctor J d.left d.right d.hom U V).obj a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over V)).map (((J.over U).overPullback AddCommGrpCat.{w} V).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) (s)) ((((fwdFunctor J d.left d.right d.hom U V).obj b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over V)).map (((J.over U).overPullback AddCommGrpCat.{w} V).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) (t))) =
        ψ.toIso.hom.hom.hom.app (op W)
          (quotientPicardSection (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V (((fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)).obj a) (((fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)).obj b) W ((((fwdFunctor J d.left d.right d.hom U V).obj a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over V)).map (((J.over U).overPullback AddCommGrpCat.{w} V).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) (s)) ((((fwdFunctor J d.left d.right d.hom U V).obj b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over V)).map (((J.over U).overPullback AddCommGrpCat.{w} V).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) (t)))) →
    φ = ψ := by
  letI : MonoidalCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).monoidal ⟨op V⟩
  intro a b z φ ψ test
  apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
  ext X x
  apply (z.torsor.sheaf.property.isSheafFor _
    (((J.over U).over V).intersection_covering
      (((fwdFunctor J d.left d.right d.hom U V).obj a).torsor.coversTop X.unop)
      (((fwdFunctor J d.left d.right d.hom U V).obj b).torsor.coversTop X.unop))).isSeparatedFor.ext
  rintro Z k ⟨⟨⟨X1, ⟨s⟩⟩, ⟨i⟩⟩, ⟨⟨Y2, ⟨t⟩⟩, ⟨j⟩⟩⟩
  change z.torsor.sheaf.obj.map k.op (φ.toIso.hom.hom.hom.app X x) =
    z.torsor.sheaf.obj.map k.op (ψ.toIso.hom.hom.hom.app X x)
  rw [← φ.toIso.hom.hom.hom.naturality_apply, ← ψ.toIso.hom.hom.hom.naturality_apply]
  have hq := test Z (((fwdFunctor J d.left d.right d.hom U V).obj a).torsor.sheaf.obj.map i.op s)
    (((fwdFunctor J d.left d.right d.hom U V).obj b).torsor.sheaf.obj.map j.op t)
  obtain ⟨a0, ha⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf ((J.over U).over V)).obj
      ((e.left.over U).over V)).obj.obj (op Z))
    (quotientPicardSection (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V (((fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)).obj a) (((fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)).obj b) Z ((((fwdFunctor J d.left d.right d.hom U V).obj a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over V)).map (((J.over U).overPullback AddCommGrpCat.{w} V).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op Z) (((fwdFunctor J d.left d.right d.hom U V).obj a).torsor.sheaf.obj.map i.op s)) ((((fwdFunctor J d.left d.right d.hom U V).obj b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over V)).map (((J.over U).overPullback AddCommGrpCat.{w} V).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op Z) (((fwdFunctor J d.left d.right d.hom U V).obj b).torsor.sheaf.obj.map j.op t)))
    ((((fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)).obj a ⊗ ((fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)).obj b).torsor.sheaf.obj.map k.op x)
  change φ.toIso.hom.hom.hom.app (op Z) _ = ψ.toIso.hom.hom.hom.app (op Z) _
  rw [← ha, φ.toIso.hom.map_smul, ψ.toIso.hom.map_smul, hq]

private theorem thetaMonoidal_pointwise
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e) (V : Over U) :
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).monoidal ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
      (PicardStackDiagram.ofArrow J e).monoidal ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).symmetric ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
      (PicardStackDiagram.ofArrow J e).symmetric ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
      (inferInstance : SymmetricCategory (sliceQuotientObjects J e.left e.right e.hom V.left)).toBraidedCategory
    letI : BraidedCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    letI : BraidedCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
      (inferInstance : SymmetricCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V)).toBraidedCategory
    ∀ (θ : (fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V) ≅ (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left ⋙ fwdFunctor J e.left e.right e.hom U V)),
      (∀ (x : sliceQuotientObjects J d.left d.right d.hom V.left) (W : Over V)
        (q : ((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.sheaf.obj.obj (op W)),
        ((θ.hom.app x).toIso.hom.hom.hom.app (op W) ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over V)).map (((J.over U).overPullback AddCommGrpCat.{w} V).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) (q))) =
          fwdOfSection J e.left e.right e.hom U V ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) W (((x).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app (op (V.iteratedSliceForward.obj W)) (fwdSection J d.left d.right d.hom U V x W q))) →
    ∀ (Bfd : (fwdFunctor J d.left d.right d.hom U V).Braided),
      HEq (quotientPicard_sliceBraidedSel J U d V) Bfd →
    ∀ (BpU : (QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).Braided),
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
    ∀ (BpL : (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).Braided),
      HEq BpL (Classical.choose (QuotientObject.pushforward_local_additive
      (d := d.hom) (d' := e.hom) V.left
      ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left) 0
      ((J.overPullback AddCommGrpCat.{w} V.left).map sq.right) 0
      (((J.overPullback AddCommGrpCat.{w} V.left).map_commSq (CommSq.mk sq.w.symm)).w)
      ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1) →
    ∀ (Bfe : (fwdFunctor J e.left e.right e.hom U V).Braided),
      HEq (quotientPicard_sliceBraidedSel J U e V) Bfe →
    letI : (fwdFunctor J d.left d.right d.hom U V).LaxMonoidal := Bfd.toMonoidal.toLaxMonoidal
    letI : (QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).LaxMonoidal := BpU.toMonoidal.toLaxMonoidal
    letI : (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).LaxMonoidal := BpL.toMonoidal.toLaxMonoidal
    letI : (fwdFunctor J e.left e.right e.hom U V).LaxMonoidal := Bfe.toMonoidal.toLaxMonoidal
    ∀ a b : sliceQuotientObjects J d.left d.right d.hom V.left, ∀ (W : Over V)
      (s : ((fwdFunctor J d.left d.right d.hom U V).obj a).torsor.sheaf.obj.obj (op W))
      (t : ((fwdFunctor J d.left d.right d.hom U V).obj b).torsor.sheaf.obj.obj (op W)),
      (Functor.LaxMonoidal.μ (fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V) a b ≫ θ.hom.app (a ⊗ b)).toIso.hom.hom.hom.app (op W)
          (quotientPicardSection (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V (((fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)).obj a) (((fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)).obj b) W ((((fwdFunctor J d.left d.right d.hom U V).obj a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over V)).map (((J.over U).overPullback AddCommGrpCat.{w} V).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) (s)) ((((fwdFunctor J d.left d.right d.hom U V).obj b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over V)).map (((J.over U).overPullback AddCommGrpCat.{w} V).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) (t))) =
        ((θ.hom.app a ⊗ₘ θ.hom.app b) ≫ Functor.LaxMonoidal.μ (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left ⋙ fwdFunctor J e.left e.right e.hom U V) a b).toIso.hom.hom.hom.app (op W)
          (quotientPicardSection (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V (((fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)).obj a) (((fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)).obj b) W ((((fwdFunctor J d.left d.right d.hom U V).obj a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over V)).map (((J.over U).overPullback AddCommGrpCat.{w} V).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) (s)) ((((fwdFunctor J d.left d.right d.hom U V).obj b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over V)).map (((J.over U).overPullback AddCommGrpCat.{w} V).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) (t))) := by
  intro θ hθ Bfd hBfd' BpU hBpU' BpL hBpL' Bfe hBfe
  letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (PicardStackDiagram.ofArrow J d).monoidal ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : MonoidalCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
    (PicardStackDiagram.ofArrow J e).monoidal ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : MonoidalCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
  letI : MonoidalCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).monoidal ⟨op V⟩
  letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (PicardStackDiagram.ofArrow J d).symmetric ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : SymmetricCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
    (PicardStackDiagram.ofArrow J e).symmetric ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : SymmetricCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
  letI : SymmetricCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).symmetric ⟨op V⟩
  letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (inferInstance : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
  letI : BraidedCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
    (inferInstance : SymmetricCategory (sliceQuotientObjects J e.left e.right e.hom V.left)).toBraidedCategory
  letI : BraidedCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (inferInstance : SymmetricCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
  letI : BraidedCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
    (inferInstance : SymmetricCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V)).toBraidedCategory
  letI : (fwdFunctor J d.left d.right d.hom U V).LaxMonoidal := Bfd.toMonoidal.toLaxMonoidal
  letI : (QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).LaxMonoidal := BpU.toMonoidal.toLaxMonoidal
  letI : (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).LaxMonoidal := BpL.toMonoidal.toLaxMonoidal
  letI : (fwdFunctor J e.left e.right e.hom U V).LaxMonoidal := Bfe.toMonoidal.toLaxMonoidal
  -- composition of section maps in the target fibre
  have app_comp : ∀ {x' y' z' : sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V} (φ : x' ⟶ y') (ψ : y' ⟶ z') (W : Over V)
      (s : x'.torsor.sheaf.obj.obj (op W)),
      ((φ ≫ ψ).toIso.hom.hom.hom.app (op W)) s =
        (ψ.toIso.hom.hom.hom.app (op W)) ((φ.toIso.hom.hom.hom.app (op W)) s) := by
    intro x' y' z' φ ψ W s
    rfl
  intro a b W s t
  obtain ⟨p, rfl⟩ : ∃ p, fwdOfSection J d.left d.right d.hom U V (a) W (p) = s :=
    ⟨_, fwdOfSection_fwdSection J d.left d.right d.hom U V a W s⟩
  obtain ⟨q, rfl⟩ : ∃ q, fwdOfSection J d.left d.right d.hom U V (b) W (q) = t :=
    ⟨_, fwdOfSection_fwdSection J d.left d.right d.hom U V b W t⟩
  rw [app_comp, app_comp]
  have hBfd'' := (heq_of_eq (quotientPicard_sliceBraidedSel_eq J U d V)).symm.trans hBfd'
  have h1 := quotientPicard_slicePushforward_tensor_rhs J U sq V Bfd hBfd'' BpU hBpU' a b W p q
  rw [h1]
  have h2 := hθ (a ⊗ b) W (fwdOfSection J d.left d.right d.hom U V (a ⊗ b) W (quotientPicardSection J d.left d.right d.hom V.left (a) (b) (V.iteratedSliceForward.obj W) (p) (q)))
  have hred : fwdSection J d.left d.right d.hom U V (a ⊗ b) W
      (fwdOfSection J d.left d.right d.hom U V (a ⊗ b) W (quotientPicardSection J d.left d.right d.hom V.left (a) (b) (V.iteratedSliceForward.obj W) (p) (q))) = quotientPicardSection J d.left d.right d.hom V.left (a) (b) (V.iteratedSliceForward.obj W) (p) (q) :=
    fwdSection_fwdOfSection J d.left d.right d.hom U V (a ⊗ b) W _
  rw [h2, hred]
  have h3 := ((quotientPicardSection_spec (J.over U) (e.left.over U) (e.right.over U)
    ((J.overPullback AddCommGrpCat.{w} U).map e.hom)).1 V).2.2.2.2.2.2.2.2
    (θ.hom.app a) (θ.hom.app b) W
    ((((fwdFunctor J d.left d.right d.hom U V).obj a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over V)).map (((J.over U).overPullback AddCommGrpCat.{w} V).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) (fwdOfSection J d.left d.right d.hom U V (a) W (p)))
    ((((fwdFunctor J d.left d.right d.hom U V).obj b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over V)).map (((J.over U).overPullback AddCommGrpCat.{w} V).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) (fwdOfSection J d.left d.right d.hom U V (b) W (q)))
  have hreda : fwdSection J d.left d.right d.hom U V a W (fwdOfSection J d.left d.right d.hom U V (a) W (p)) = p :=
    fwdSection_fwdOfSection J d.left d.right d.hom U V a W p
  have hredb : fwdSection J d.left d.right d.hom U V b W (fwdOfSection J d.left d.right d.hom U V (b) W (q)) = q :=
    fwdSection_fwdOfSection J d.left d.right d.hom U V b W q
  rw [h3, hθ a W, hθ b W, hreda, hredb]
  have hμcomp := CategoryTheory.Functor.LaxMonoidal.comp_μ (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left) (fwdFunctor J e.left e.right e.hom U V) a b
  rw [hμcomp, app_comp]
  have h_fwd := quotientPicard_sliceBraidedSel_spec J U e V Bfe hBfe
    ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a) ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b) W (((a).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app (op (V.iteratedSliceForward.obj W)) (p)) (((b).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app (op (V.iteratedSliceForward.obj W)) (q))
  have h_fwd' : (Functor.LaxMonoidal.μ (fwdFunctor J e.left e.right e.hom U V) ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a) ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b)).toIso.hom.hom.hom.app
        (op W)
        (quotientPicardSection (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V (((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left ⋙ fwdFunctor J e.left e.right e.hom U V)).obj a) (((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left ⋙ fwdFunctor J e.left e.right e.hom U V)).obj b) W (fwdOfSection J e.left e.right e.hom U V ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a) W (((a).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app (op (V.iteratedSliceForward.obj W)) (p))) (fwdOfSection J e.left e.right e.hom U V ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b) W (((b).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app (op (V.iteratedSliceForward.obj W)) (q))))
      = fwdOfSection J e.left e.right e.hom U V ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a ⊗ (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b) W (quotientPicardSection J e.left e.right e.hom V.left ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a) ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b) (V.iteratedSliceForward.obj W) (((a).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app (op (V.iteratedSliceForward.obj W)) (p)) (((b).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app (op (V.iteratedSliceForward.obj W)) (q))) :=
    h_fwd
  rw [h_fwd']
  have hmap : ((fwdFunctor J e.left e.right e.hom U V).map (Functor.LaxMonoidal.μ (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left) a b)).toIso.hom.hom.hom.app (op W)
        (fwdOfSection J e.left e.right e.hom U V ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a ⊗ (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b) W (quotientPicardSection J e.left e.right e.hom V.left ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a) ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b) (V.iteratedSliceForward.obj W) (((a).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app (op (V.iteratedSliceForward.obj W)) (p)) (((b).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app (op (V.iteratedSliceForward.obj W)) (q))))
      = fwdOfSection J e.left e.right e.hom U V ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj (a ⊗ b)) W (((Functor.LaxMonoidal.μ (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left) a b).toIso.hom.hom.hom.app (op (V.iteratedSliceForward.obj W)) (quotientPicardSection J e.left e.right e.hom V.left ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a) ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b) (V.iteratedSliceForward.obj W) (((a).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app (op (V.iteratedSliceForward.obj W)) (p)) (((b).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app (op (V.iteratedSliceForward.obj W)) (q))))) :=
    fwdFunctor_map_app J e.left e.right e.hom U V _ W _
  rw [hmap]
  have h_push' : ((Functor.LaxMonoidal.μ (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left) a b).toIso.hom.hom.hom.app (op (V.iteratedSliceForward.obj W)) (quotientPicardSection J e.left e.right e.hom V.left ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj a) ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj b) (V.iteratedSliceForward.obj W) (((a).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app (op (V.iteratedSliceForward.obj W)) (p)) (((b).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app (op (V.iteratedSliceForward.obj W)) (q))))
      = ((a ⊗ b).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app (op (V.iteratedSliceForward.obj W)) (quotientPicardSection J d.left d.right d.hom V.left (a) (b) (V.iteratedSliceForward.obj W) (p) (q)) := by
    obtain rfl := eq_of_heq hBpL'
    exact QuotientObject.pushforward_generator (J := J) V.left
      ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left)
      ((J.overPullback AddCommGrpCat.{w} V.left).map sq.right)
      (((J.overPullback AddCommGrpCat.{w} V.left).map_commSq (CommSq.mk sq.w.symm)).w)
      a b (V.iteratedSliceForward.obj W) p q
  rw [h_push']

private theorem thetaMonoidal_tensor
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e) (V : Over U)
    {F : QuotientObject.MonoidalStackMorphism J d.left d.right e.left e.right d.hom e.hom
      (fun U => quotientPicardMonoidal J d ⟨op U⟩)
      (fun U => quotientPicardMonoidal J e ⟨op U⟩)
      (fun U => quotientPicardSymmetric J d ⟨op U⟩)
      (fun U => quotientPicardSymmetric J e ⟨op U⟩)}
    {FU : QuotientObject.MonoidalStackMorphism (J.over U)
      (((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).left)
      (((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).right)
      (((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e).left)
      (((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e).right)
      (((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).hom)
      (((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e).hom)
      (fun Y => quotientPicardMonoidal (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d) ⟨op Y⟩)
      (fun Y => quotientPicardMonoidal (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e) ⟨op Y⟩)
      (fun Y => quotientPicardSymmetric (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d) ⟨op Y⟩)
      (fun Y => quotientPicardSymmetric (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e) ⟨op Y⟩)}
    (hFcomp : QuotientObject.MonoidalStackMorphism.fiberCompatible d.hom e.hom F)
    (hFUcomp : QuotientObject.MonoidalStackMorphism.fiberCompatible
      (((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).hom)
      (((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e).hom) FU) :
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).monoidal ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
      (PicardStackDiagram.ofArrow J e).monoidal ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).symmetric ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
      (PicardStackDiagram.ofArrow J e).symmetric ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
      (inferInstance : SymmetricCategory (sliceQuotientObjects J e.left e.right e.hom V.left)).toBraidedCategory
    letI : BraidedCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    letI : BraidedCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
      (inferInstance : SymmetricCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V)).toBraidedCategory
    ∀ (θ : (fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V) ≅ (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left ⋙ fwdFunctor J e.left e.right e.hom U V)),
      (∀ (x : sliceQuotientObjects J d.left d.right d.hom V.left) (W : Over V)
        (q : ((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.sheaf.obj.obj (op W)),
        ((θ.hom.app x).toIso.hom.hom.hom.app (op W) ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over V)).map (((J.over U).overPullback AddCommGrpCat.{w} V).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) (q))) =
          fwdOfSection J e.left e.right e.hom U V ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) W (((x).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app (op (V.iteratedSliceForward.obj W)) (fwdSection J d.left d.right d.hom U V x W q))) →
    ∀ (Bfd : (fwdFunctor J d.left d.right d.hom U V).Braided),
      HEq (quotientPicard_sliceBraidedSel J U d V) Bfd →
    ∀ (BpU : (QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).Braided),
      HEq BpU (FU.fiber ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map sq).left
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map sq).right
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map sq).w.symm V) →
    ∀ (BpL : (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).Braided),
      HEq BpL (F.fiber sq.left sq.right sq.w.symm V.left) →
    ∀ (Bfe : (fwdFunctor J e.left e.right e.hom U V).Braided),
      HEq (quotientPicard_sliceBraidedSel J U e V) Bfe →
    letI : (fwdFunctor J d.left d.right d.hom U V).LaxMonoidal := Bfd.toMonoidal.toLaxMonoidal
    letI : (QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).LaxMonoidal := BpU.toMonoidal.toLaxMonoidal
    letI : (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).LaxMonoidal := BpL.toMonoidal.toLaxMonoidal
    letI : (fwdFunctor J e.left e.right e.hom U V).LaxMonoidal := Bfe.toMonoidal.toLaxMonoidal
    ∀ a b : sliceQuotientObjects J d.left d.right d.hom V.left,
      Functor.LaxMonoidal.μ (fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V) a b ≫ θ.hom.app (a ⊗ b) =
        (θ.hom.app a ⊗ₘ θ.hom.app b) ≫ Functor.LaxMonoidal.μ (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left ⋙ fwdFunctor J e.left e.right e.hom U V) a b := by
  intro θ hθ Bfd hBfd BpU hBpU BpL hBpL Bfe hBfe
  letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (PicardStackDiagram.ofArrow J d).monoidal ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : MonoidalCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
    (PicardStackDiagram.ofArrow J e).monoidal ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : MonoidalCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
  letI : MonoidalCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).monoidal ⟨op V⟩
  letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (PicardStackDiagram.ofArrow J d).symmetric ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : SymmetricCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
    (PicardStackDiagram.ofArrow J e).symmetric ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : SymmetricCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
  letI : SymmetricCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).symmetric ⟨op V⟩
  letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (inferInstance : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
  letI : BraidedCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
    (inferInstance : SymmetricCategory (sliceQuotientObjects J e.left e.right e.hom V.left)).toBraidedCategory
  letI : BraidedCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (inferInstance : SymmetricCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
  letI : BraidedCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
    (inferInstance : SymmetricCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V)).toBraidedCategory
  -- the selected structures, as named by the landed generator formulas
  have hBfd' := (heq_of_eq (quotientPicard_sliceBraidedSel_eq J U d V)).symm.trans hBfd
  have hBpU' : HEq BpU (Classical.choose (QuotientObject.pushforward_local_additive
      (J := J.over U) (d := (J.overPullback AddCommGrpCat.{w} U).map d.hom)
      (d' := (J.overPullback AddCommGrpCat.{w} U).map e.hom) V
      (((J.over U).overPullback AddCommGrpCat.{w} V).map
        ((J.overPullback AddCommGrpCat.{w} U).map sq.left)) 0
      (((J.over U).overPullback AddCommGrpCat.{w} V).map
        ((J.overPullback AddCommGrpCat.{w} U).map sq.right)) 0
      ((((J.over U).overPullback AddCommGrpCat.{w} V).map_commSq
        ((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm))).w)
      ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1) :=
    hBpU.trans (hFUcomp.2.1
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map sq).left
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map sq).right
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map sq).w.symm V)
  have hBpL' : HEq BpL (Classical.choose (QuotientObject.pushforward_local_additive
      (d := d.hom) (d' := e.hom) V.left
      ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left) 0
      ((J.overPullback AddCommGrpCat.{w} V.left).map sq.right) 0
      (((J.overPullback AddCommGrpCat.{w} V.left).map_commSq (CommSq.mk sq.w.symm)).w)
      ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1) :=
    hBpL.trans (hFcomp.2.1 sq.left sq.right sq.w.symm V.left)
  letI : (fwdFunctor J d.left d.right d.hom U V).LaxMonoidal := Bfd.toMonoidal.toLaxMonoidal
  letI : (QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).LaxMonoidal := BpU.toMonoidal.toLaxMonoidal
  letI : (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).LaxMonoidal := BpL.toMonoidal.toLaxMonoidal
  letI : (fwdFunctor J e.left e.right e.hom U V).LaxMonoidal := Bfe.toMonoidal.toLaxMonoidal
  intro a b
  apply thetaMonoidal_local_ext J U sq V a b
  intro W s t
  exact thetaMonoidal_pointwise J U sq V θ hθ Bfd hBfd BpU hBpU' BpL hBpL' Bfe hBfe a b W s t

/-- At a single `V` over `U`, any fibre comparison `θ` from forward-then-push
to push-then-forward that sends pushed generators to transported pushed
generators has a monoidal inverse, for the chosen braided structures on the
four factor functors. -/
@[blueprint "quotient_picard_slice_pushforward_theta_monoidal"]
theorem quotientPicard_slicePushforward_thetaMonoidal
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e) (V : Over U)
    {F : QuotientObject.MonoidalStackMorphism J d.left d.right e.left e.right d.hom e.hom
      (fun U => quotientPicardMonoidal J d ⟨op U⟩)
      (fun U => quotientPicardMonoidal J e ⟨op U⟩)
      (fun U => quotientPicardSymmetric J d ⟨op U⟩)
      (fun U => quotientPicardSymmetric J e ⟨op U⟩)}
    {FU : QuotientObject.MonoidalStackMorphism (J.over U)
      (((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).left)
      (((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).right)
      (((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e).left)
      (((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e).right)
      (((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).hom)
      (((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e).hom)
      (fun Y => quotientPicardMonoidal (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d) ⟨op Y⟩)
      (fun Y => quotientPicardMonoidal (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e) ⟨op Y⟩)
      (fun Y => quotientPicardSymmetric (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d) ⟨op Y⟩)
      (fun Y => quotientPicardSymmetric (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e) ⟨op Y⟩)}
    (hFcomp : QuotientObject.MonoidalStackMorphism.fiberCompatible d.hom e.hom F)
    (hFUcomp : QuotientObject.MonoidalStackMorphism.fiberCompatible
      (((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).hom)
      (((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e).hom) FU) :
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).monoidal ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
      (PicardStackDiagram.ofArrow J e).monoidal ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).symmetric ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
      (PicardStackDiagram.ofArrow J e).symmetric ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
      (inferInstance : SymmetricCategory (sliceQuotientObjects J e.left e.right e.hom V.left)).toBraidedCategory
    letI : BraidedCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    letI : BraidedCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
      (inferInstance : SymmetricCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V)).toBraidedCategory
    ∀ (θ : (fwdFunctor J d.left d.right d.hom U V ⋙ QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V) ≅ (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left ⋙ fwdFunctor J e.left e.right e.hom U V)),
      (∀ (x : sliceQuotientObjects J d.left d.right d.hom V.left) (W : Over V)
        (q : ((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.sheaf.obj.obj (op W)),
        ((θ.hom.app x).toIso.hom.hom.hom.app (op W) ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over V)).map (((J.over U).overPullback AddCommGrpCat.{w} V).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) (q))) =
          fwdOfSection J e.left e.right e.hom U V ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) W (((x).torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app (op (V.iteratedSliceForward.obj W)) (fwdSection J d.left d.right d.hom U V x W q))) →
    ∀ (Bfd : (fwdFunctor J d.left d.right d.hom U V).Braided),
      HEq (quotientPicard_sliceBraidedSel J U d V) Bfd →
    ∀ (BpU : (QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).Braided),
      HEq BpU (FU.fiber ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map sq).left
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map sq).right
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map sq).w.symm V) →
    ∀ (BpL : (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).Braided),
      HEq BpL (F.fiber sq.left sq.right sq.w.symm V.left) →
    ∀ (Bfe : (fwdFunctor J e.left e.right e.hom U V).Braided),
      HEq (quotientPicard_sliceBraidedSel J U e V) Bfe →
    letI : (fwdFunctor J d.left d.right d.hom U V).LaxMonoidal := Bfd.toMonoidal.toLaxMonoidal
    letI : (QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).LaxMonoidal := BpU.toMonoidal.toLaxMonoidal
    letI : (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).LaxMonoidal := BpL.toMonoidal.toLaxMonoidal
    letI : (fwdFunctor J e.left e.right e.hom U V).LaxMonoidal := Bfe.toMonoidal.toLaxMonoidal
    NatTrans.IsMonoidal θ.inv := by
  intro θ hθ Bfd hBfd BpU hBpU BpL hBpL Bfe hBfe
  letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (PicardStackDiagram.ofArrow J d).monoidal ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : MonoidalCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
    (PicardStackDiagram.ofArrow J e).monoidal ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : MonoidalCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
  letI : MonoidalCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).monoidal ⟨op V⟩
  letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (PicardStackDiagram.ofArrow J d).symmetric ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : SymmetricCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
    (PicardStackDiagram.ofArrow J e).symmetric ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
  letI : SymmetricCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
  letI : SymmetricCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
    (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).symmetric ⟨op V⟩
  letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
    (inferInstance : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
  letI : BraidedCategory (sliceQuotientObjects J e.left e.right e.hom V.left) :=
    (inferInstance : SymmetricCategory (sliceQuotientObjects J e.left e.right e.hom V.left)).toBraidedCategory
  letI : BraidedCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
    (inferInstance : SymmetricCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
  letI : BraidedCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V) :=
    (inferInstance : SymmetricCategory (sliceQuotientObjects (J.over U) (e.left.over U) (e.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map e.hom) V)).toBraidedCategory
  -- the selected structures, as named by the landed generator formulas
  letI : (fwdFunctor J d.left d.right d.hom U V).LaxMonoidal := Bfd.toMonoidal.toLaxMonoidal
  letI : (QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).LaxMonoidal := BpU.toMonoidal.toLaxMonoidal
  letI : (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).LaxMonoidal := BpL.toMonoidal.toLaxMonoidal
  letI : (fwdFunctor J e.left e.right e.hom U V).LaxMonoidal := Bfe.toMonoidal.toLaxMonoidal
  haveI : NatTrans.IsMonoidal θ.hom := by
    letI : (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).Monoidal := BpL.toMonoidal
    letI : (fwdFunctor J e.left e.right e.hom U V).Monoidal := Bfe.toMonoidal
    exact Stacks.CategoryTheory.NatTrans.isMonoidal_of_tensor θ.hom
      (thetaMonoidal_tensor J U sq V hFcomp hFUcomp θ hθ Bfd hBfd BpU hBpU BpL hBpL Bfe hBfe)
  infer_instance

end HodgeAtoms.Stack
