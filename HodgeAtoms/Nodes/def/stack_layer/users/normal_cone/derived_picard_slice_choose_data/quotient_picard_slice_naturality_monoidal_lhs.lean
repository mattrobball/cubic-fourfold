module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_braided
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor.api

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

/-- Generic form of step `h2` of `quotient_picard_slice_naturality_monoidal_lhs`,
in abstract `Y`-fibre objects and sections: the tensorator of the slice
restriction component at `V`, applied to a contracted product, is the cast
(`abelianQuotientStackSliceRestriction_app_toFunctor`) of the forward
transport of the contracted product of the forward transports. It is the
statement of `abelianQuotientStackSliceRestriction_app_mu_apply` with the
arrow `d` and the chosen braided structure written as in the main theorem. -/
private theorem lhsSliceApp_mu_apply
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (V : Over U) :
    letI : MonoidalCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J d.left d.right d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow J d).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
    letI : SymmetricCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J d.left d.right d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow J d).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J d.left d.right d.hom V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V)).toBraidedCategory
    letI := Classical.choose (quotientPicard_sliceBraided J U d V)
    ∀ (a' b' : sliceQuotientObjects J d.left d.right d.hom V.left) (W : Over V)
      (p' : (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app
        ⟨op V⟩).toFunctor.obj a').torsor.sheaf.obj.obj (op W))
      (q' : (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app
        ⟨op V⟩).toFunctor.obj b').torsor.sheaf.obj.obj (op W)),
      ((Functor.LaxMonoidal.μ ((abelianQuotientStackSliceRestriction
          J d.left d.right d.hom U).app ⟨op V⟩).toFunctor a' b').toIso.hom.hom.hom.app
        (op W)
        (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V
          (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app
            ⟨op V⟩).toFunctor.obj a')
          (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app
            ⟨op V⟩).toFunctor.obj b') W p' q'))
      = cast (congrArg (fun H => (H.obj (a' ⊗ b')).torsor.sheaf.obj.obj (op W))
          (abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right
            d.hom U V)).symm
          (fwdOfSection J d.left d.right d.hom U V (a' ⊗ b') W
            (quotientPicardSection J d.left d.right d.hom V.left a' b'
              (V.iteratedSliceForward.obj W)
              (fwdSection J d.left d.right d.hom U V a' W
                (cast (congrArg (fun H => (H.obj a').torsor.sheaf.obj.obj (op W))
                  (abelianQuotientStackSliceRestriction_app_toFunctor
                    J d.left d.right d.hom U V)) p'))
              (fwdSection J d.left d.right d.hom U V b' W
                (cast (congrArg (fun H => (H.obj b').torsor.sheaf.obj.obj (op W))
                  (abelianQuotientStackSliceRestriction_app_toFunctor
                    J d.left d.right d.hom U V)) q')))) := by
  intro a' b' W p' q'
  exact abelianQuotientStackSliceRestriction_app_mu_apply J d.left d.right d.hom U V
    a' b' W p' q'

/-- The left composite in `quotient_picard_slice_naturality_monoidal`, after
forward transport to the source slice, is the contracted product of the
forward transports of the naturality images: the tensorator of the
composite restriction functor followed by naturality is computed by the
tensorator of the slice restriction at the target, the tensorator of the
restriction along `f`, and the naturality identity on sections. -/
@[blueprint "quotient_picard_slice_naturality_monoidal_lhs"]
theorem quotientPicard_sliceNaturalityMonoidal_lhs
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    {X Y : LocallyDiscrete (Over U)ᵒᵖ} (f : X ⟶ Y) :
    letI : MonoidalCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J d.left d.right d.hom)).obj X) :=
      ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal X
    letI : MonoidalCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J d.left d.right d.hom)).obj Y) :=
      ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal Y
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj X) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal X
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj Y) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal Y
    letI : SymmetricCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J d.left d.right d.hom)).obj X) :=
      ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).symmetric X
    letI : SymmetricCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J d.left d.right d.hom)).obj Y) :=
      ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).symmetric Y
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj X) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric X
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj Y) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric Y
    letI : (((Over.forget U).op.toPseudofunctor.comp
        (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.Monoidal :=
      PicardStackDiagram.reindexTransition (Over.forget U).op
        (quotientPicardRestriction J d) f
    letI : ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor.Monoidal :=
      quotientPicardRestriction (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d) f
    letI := Classical.choose (quotientPicard_sliceBraided J U d X.as.unop)
    letI := Classical.choose (quotientPicard_sliceBraided J U d Y.as.unop)
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom X.as.unop.left) :=
      (PicardStackDiagram.ofArrow J d).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op X.as.unop⟩)
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom Y.as.unop.left) :=
      (PicardStackDiagram.ofArrow J d).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op Y.as.unop⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) X.as.unop) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op X.as.unop⟩
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op Y.as.unop⟩
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom X.as.unop.left) :=
      (PicardStackDiagram.ofArrow J d).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op X.as.unop⟩)
    letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom Y.as.unop.left) :=
      (PicardStackDiagram.ofArrow J d).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op Y.as.unop⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) X.as.unop) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op X.as.unop⟩
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op Y.as.unop⟩
    ∀ (a b : (((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).obj X))
      (W : Over Y.as.unop)
      (p : (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj a).torsor.sheaf.obj.obj (op W))
      (q : (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj b).torsor.sheaf.obj.obj (op W)),
      fwdSection J d.left d.right d.hom U X.as.unop (a ⊗ b) ((Over.map f.as.unop).obj W) (cast (congrArg (fun H => (H.obj (a ⊗ b)).torsor.sheaf.obj.obj (op ((Over.map f.as.unop).obj W))) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U X.as.unop))) (((Functor.LaxMonoidal.μ ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor) a b ≫ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app (a ⊗ b)).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj a) (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj b) W p q)))) =
        quotientPicardSection J d.left d.right d.hom X.as.unop.left a b
      (X.as.unop.iteratedSliceForward.obj ((Over.map f.as.unop).obj W))
      (fwdSection J d.left d.right d.hom U X.as.unop a ((Over.map f.as.unop).obj W) (cast (congrArg (fun H => (H.obj a).torsor.sheaf.obj.obj (op ((Over.map f.as.unop).obj W))) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U X.as.unop))) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p)))
      (fwdSection J d.left d.right d.hom U X.as.unop b ((Over.map f.as.unop).obj W) (cast (congrArg (fun H => (H.obj b).torsor.sheaf.obj.obj (op ((Over.map f.as.unop).obj W))) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U X.as.unop))) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q))) := by
  intro a b W p q
  letI : MonoidalCategory
      (((Over.forget U).op.toPseudofunctor.comp
        (abelianQuotientStack J d.left d.right d.hom)).obj X) :=
    ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal X
  letI : MonoidalCategory
      (((Over.forget U).op.toPseudofunctor.comp
        (abelianQuotientStack J d.left d.right d.hom)).obj Y) :=
    ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).monoidal Y
  letI : MonoidalCategory
      ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj X) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal X
  letI : MonoidalCategory
      ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj Y) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal Y
  letI : SymmetricCategory
      (((Over.forget U).op.toPseudofunctor.comp
        (abelianQuotientStack J d.left d.right d.hom)).obj X) :=
    ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).symmetric X
  letI : SymmetricCategory
      (((Over.forget U).op.toPseudofunctor.comp
        (abelianQuotientStack J d.left d.right d.hom)).obj Y) :=
    ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).symmetric Y
  letI : SymmetricCategory
      ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj X) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric X
  letI : SymmetricCategory
      ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).obj Y) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric Y
  letI : (((Over.forget U).op.toPseudofunctor.comp
      (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.Monoidal :=
    PicardStackDiagram.reindexTransition (Over.forget U).op
      (quotientPicardRestriction J d) f
  letI : ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
      ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor.Monoidal :=
    quotientPicardRestriction (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d) f
  letI := Classical.choose (quotientPicard_sliceBraided J U d X.as.unop)
  letI := Classical.choose (quotientPicard_sliceBraided J U d Y.as.unop)
  letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom X.as.unop.left) :=
    (PicardStackDiagram.ofArrow J d).monoidal
      ((Over.forget U).op.toPseudofunctor.obj ⟨op X.as.unop⟩)
  letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom Y.as.unop.left) :=
    (PicardStackDiagram.ofArrow J d).monoidal
      ((Over.forget U).op.toPseudofunctor.obj ⟨op Y.as.unop⟩)
  letI : MonoidalCategory
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) X.as.unop) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op X.as.unop⟩
  letI : MonoidalCategory
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op Y.as.unop⟩
  letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom X.as.unop.left) :=
    (PicardStackDiagram.ofArrow J d).symmetric
      ((Over.forget U).op.toPseudofunctor.obj ⟨op X.as.unop⟩)
  letI : SymmetricCategory (sliceQuotientObjects J d.left d.right d.hom Y.as.unop.left) :=
    (PicardStackDiagram.ofArrow J d).symmetric
      ((Over.forget U).op.toPseudofunctor.obj ⟨op Y.as.unop⟩)
  letI : SymmetricCategory
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) X.as.unop) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op X.as.unop⟩
  letI : SymmetricCategory
      (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop) :=
    (PicardStackDiagram.ofArrow (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).symmetric ⟨op Y.as.unop⟩
  have cast_self : ∀ {α β : Type w} (h : α = β) (x : β), cast h (cast h.symm x) = x := by
    intro α β h x
    cases h
    rfl
  have app_comp : ∀ {a' b' c' : sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop} (φ : a' ⟶ b') (ψ : b' ⟶ c')
      (s : a'.torsor.sheaf.obj.obj (op W)),
      ((φ ≫ ψ).toIso.hom.hom.hom.app (op W)) s =
        (ψ.toIso.hom.hom.hom.app (op W)) ((φ.toIso.hom.hom.hom.app (op W)) s) := by
    intro a' b' c' φ ψ s
    rfl
  have cast_mapSY : ∀ {F G : sliceQuotientObjects J d.left d.right d.hom Y.as.unop.left ⥤
        sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop}
      (h : F = G) {a' b' : sliceQuotientObjects J d.left d.right d.hom Y.as.unop.left}
      (φ : a' ⟶ b') (s : (G.obj a').torsor.sheaf.obj.obj (op W)),
      cast (congrArg (fun H => (H.obj b').torsor.sheaf.obj.obj (op W)) h).symm
          (((G.map φ).toIso.hom.hom.hom.app (op W)) s)
        = ((F.map φ).toIso.hom.hom.hom.app (op W))
          (cast (congrArg (fun H => (H.obj a').torsor.sheaf.obj.obj (op W)) h.symm) s) := by
    intro F G h a' b' φ s
    cases h
    rfl
  have hμF : (Functor.LaxMonoidal.μ ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor) a b)
      = (Functor.LaxMonoidal.μ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a) ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b)) ≫ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor.map (Functor.LaxMonoidal.μ (((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor a b) :=
    CategoryTheory.Functor.LaxMonoidal.comp_μ _ _ _ _
  have h2 := lhsSliceApp_mu_apply J U d Y.as.unop
    ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a)
    ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b) W p q
  have h5 : (((Functor.LaxMonoidal.μ (((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor a b)).toIso.hom.hom.hom.app (op (Y.as.unop.iteratedSliceForward.obj W)) (quotientPicardSection J d.left d.right d.hom Y.as.unop.left ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a) ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b) (Y.as.unop.iteratedSliceForward.obj W) (fwdSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a) W (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))) p)) (fwdSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b) W (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))) q)))) = (quotientPicardSection J d.left d.right d.hom X.as.unop.left a b ((Over.map f.as.unop.left).obj (Y.as.unop.iteratedSliceForward.obj W)) (fwdSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a) W (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))) p)) (fwdSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b) W (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))) q))) := by
    have hQ := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (abelianQuotientStack_picardStructure J d.left d.right d.hom)))).2 f.as.unop.left
    simp only [quotientPicardSection_eq_choose]
    exact Classical.choose_spec hQ a b _ _ _
  have hμF_chain : (((Functor.LaxMonoidal.μ ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor) a b)).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj a) (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj b) W p q)) = (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj (a ⊗ b))).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))).symm (fwdOfSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj (a ⊗ b)) W (quotientPicardSection J d.left d.right d.hom X.as.unop.left a b ((Over.map f.as.unop.left).obj (Y.as.unop.iteratedSliceForward.obj W)) (fwdSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a) W (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))) p)) (fwdSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b) W (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))) q))))) := by
    calc (((Functor.LaxMonoidal.μ ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor) a b)).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj a) (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj b) W p q))
        = (((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor.map (Functor.LaxMonoidal.μ (((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor a b))).toIso.hom.hom.hom.app (op W) (((Functor.LaxMonoidal.μ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a) ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b))).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj a) (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj b) W p q))) := by
          rw [hμF]
          exact app_comp _ _ _
      _ = (((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor.map (Functor.LaxMonoidal.μ (((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor a b))).toIso.hom.hom.hom.app (op W) (cast (congrArg (fun H => (H.obj (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a) ⊗ ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b))).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))).symm (fwdOfSection J d.left d.right d.hom U Y.as.unop (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a) ⊗ ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b)) W (quotientPicardSection J d.left d.right d.hom Y.as.unop.left ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a) ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b) (Y.as.unop.iteratedSliceForward.obj W) (fwdSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a) W (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))) p)) (fwdSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b) W (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))) q)))))) := by
          exact congrArg (fun s => ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor.map (Functor.LaxMonoidal.μ (((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor a b)).toIso.hom.hom.hom.app (op W)) s) h2
      _ = (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj (a ⊗ b))).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))).symm ((((fwdFunctor J d.left d.right d.hom U Y.as.unop).map (Functor.LaxMonoidal.μ (((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor a b))).toIso.hom.hom.hom.app (op W) (fwdOfSection J d.left d.right d.hom U Y.as.unop (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a) ⊗ ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b)) W (quotientPicardSection J d.left d.right d.hom Y.as.unop.left ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a) ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b) (Y.as.unop.iteratedSliceForward.obj W) (fwdSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a) W (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))) p)) (fwdSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b) W (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))) q)))))) := by
          exact (cast_mapSY ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop)) (Functor.LaxMonoidal.μ (((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor a b) _).symm
      _ = (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj (a ⊗ b))).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))).symm (fwdOfSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj (a ⊗ b)) W (((Functor.LaxMonoidal.μ (((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor a b)).toIso.hom.hom.hom.app (op (Y.as.unop.iteratedSliceForward.obj W)) (quotientPicardSection J d.left d.right d.hom Y.as.unop.left ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a) ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b) (Y.as.unop.iteratedSliceForward.obj W) (fwdSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a) W (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))) p)) (fwdSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b) W (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))) q)))))) := by
          exact congrArg _ (fwdFunctor_map_app J d.left d.right d.hom U Y.as.unop
            (Functor.LaxMonoidal.μ (((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor a b) W _)
      _ = (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj (a ⊗ b))).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))).symm (fwdOfSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj (a ⊗ b)) W (quotientPicardSection J d.left d.right d.hom X.as.unop.left a b ((Over.map f.as.unop.left).obj (Y.as.unop.iteratedSliceForward.obj W)) (fwdSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a) W (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))) p)) (fwdSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b) W (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))) q))))) := by
          exact congrArg _ (congrArg (fwdOfSection J d.left d.right d.hom U Y.as.unop
            ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj (a ⊗ b)) W) h5)
  have hτa : (fwdSection J d.left d.right d.hom U X.as.unop a ((Over.map f.as.unop).obj W) (cast (congrArg (fun H => (H.obj a).torsor.sheaf.obj.obj (op ((Over.map f.as.unop).obj W))) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U X.as.unop))) (((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a)).toIso.hom.hom.hom.app (op W) p))) = (fwdSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a) W (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj a)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))) p)) :=
    abelianQuotientStackSliceRestriction_naturality_app_apply J d.left d.right d.hom U f a W p
  have hτb : (fwdSection J d.left d.right d.hom U X.as.unop b ((Over.map f.as.unop).obj W) (cast (congrArg (fun H => (H.obj b).torsor.sheaf.obj.obj (op ((Over.map f.as.unop).obj W))) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U X.as.unop))) (((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b)).toIso.hom.hom.hom.app (op W) q))) = (fwdSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b) W (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj b)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))) q)) :=
    abelianQuotientStackSliceRestriction_naturality_app_apply J d.left d.right d.hom U f b W q
  have step12 : (fwdSection J d.left d.right d.hom U X.as.unop (a ⊗ b) ((Over.map f.as.unop).obj W) (cast (congrArg (fun H => (H.obj (a ⊗ b)).torsor.sheaf.obj.obj (op ((Over.map f.as.unop).obj W))) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U X.as.unop))) ((((Functor.LaxMonoidal.μ ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor) a b) ≫ (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app (a ⊗ b)))).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj a) (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj b) W p q)))) = (fwdSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj (a ⊗ b)) W (cast (congrArg (fun H => (H.obj ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj (a ⊗ b))).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U Y.as.unop))) (((Functor.LaxMonoidal.μ ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor) a b)).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj a) (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj b) W p q)))) := by
    refine Eq.trans (b := (fwdSection J d.left d.right d.hom U X.as.unop (a ⊗ b) ((Over.map f.as.unop).obj W) (cast (congrArg (fun H => (H.obj (a ⊗ b)).torsor.sheaf.obj.obj (op ((Over.map f.as.unop).obj W))) (abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U X.as.unop)) (((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app (a ⊗ b))).toIso.hom.hom.hom.app (op W) (((Functor.LaxMonoidal.μ ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor) a b)).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj a) (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj b) W p q)))))) ?_ ?_
    · exact congrArg (fun s : (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj (a ⊗ b)).torsor.sheaf.obj.obj (op ((Over.map f.as.unop).obj W)) => fwdSection J d.left d.right d.hom U X.as.unop (a ⊗ b) ((Over.map f.as.unop).obj W) (cast (congrArg (fun H => (H.obj (a ⊗ b)).torsor.sheaf.obj.obj (op ((Over.map f.as.unop).obj W))) (abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U X.as.unop)) s)) (app_comp (Functor.LaxMonoidal.μ ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor) a b) (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app (a ⊗ b)) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj a) (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj b) W p q))
    · exact abelianQuotientStackSliceRestriction_naturality_app_apply J d.left d.right d.hom U
        f (a ⊗ b) W _
  refine Eq.trans step12 ?_
  rw [hμF_chain, cast_self]
  refine Eq.trans (fwdSection_fwdOfSection J d.left d.right d.hom U Y.as.unop ((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor.obj (a ⊗ b)) W _) ?_
  simp only [← hτa, ← hτb]
  rfl

end HodgeAtoms.Stack
