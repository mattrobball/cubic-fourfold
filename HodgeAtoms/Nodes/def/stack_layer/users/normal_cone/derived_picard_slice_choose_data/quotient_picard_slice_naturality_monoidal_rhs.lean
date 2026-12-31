module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_braided
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

/-- Generic form of the last step of `quotient_picard_slice_naturality_monoidal_rhs`,
in abstract fibres at `V`: the tensorator of the slice restriction component
at `V`, applied to a contracted product, is the cast
(`abelianQuotientStackSliceRestriction_app_toFunctor`) of the forward
transport of the contracted product of the forward transports. It is the
statement of `abelianQuotientStackSliceRestriction_app_mu_apply` with the
arrow `d` and the chosen braided structure written as in the main theorem. -/
private theorem rhsSliceApp_mu_apply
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


/-- Generic form of the restriction step of
`quotient_picard_slice_naturality_monoidal_rhs`, in abstract slice-fibre
objects and sections: the tensorator of the restriction along `f` on the
slice quotient, applied to a contracted product over the target, is the
contracted product over the source. It is the `∀ g` clause of
`quotientPicardSection_spec` for the slice site, with the monoidal and
restriction structures written as in the main theorem. -/
private theorem rhsRestriction_mu_apply
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    {X Y : LocallyDiscrete (Over U)ᵒᵖ} (f : X ⟶ Y) :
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
    letI : ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor.Monoidal :=
      quotientPicardRestriction (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d) f
    ∀ (x y : sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) X.as.unop)
      (W : Over Y.as.unop)
      (p : x.torsor.sheaf.obj.obj (op ((Over.map f.as.unop).obj W)))
      (q : y.torsor.sheaf.obj.obj (op ((Over.map f.as.unop).obj W))),
      ((Functor.LaxMonoidal.μ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor x y).toIso.hom.hom.hom.app
        (op W)
        (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop
          (((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
            ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor.obj x)
          (((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
            ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor.obj y) W p q))
      = quotientPicardSection (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) X.as.unop x y
          ((Over.map f.as.unop).obj W) p q := by
  intro x y W p q
  have hQ := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (abelianQuotientStack_picardStructure (J.over U) (d.left.over U) (d.right.over U)
      ((J.overPullback AddCommGrpCat.{w} U).map d.hom))))).2 f.as.unop
  simp only [quotientPicardSection_eq_choose]
  exact Classical.choose_spec hQ x y W p q


/-- The right composite in `quotient_picard_slice_naturality_monoidal`, after
forward transport to the source slice, is the contracted product of the
forward transports of the naturality images: tensoring the naturality
images and then applying the tensorator of the composite restriction is
computed by the tensorator of the restriction along `f` on the slice
quotient, the contracted-product section law for tensor products of
morphisms, and the tensorator of the slice restriction at the source. -/
@[blueprint "quotient_picard_slice_naturality_monoidal_rhs"]
theorem quotientPicard_sliceNaturalityMonoidal_rhs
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
      fwdSection J d.left d.right d.hom U X.as.unop (a ⊗ b) ((Over.map f.as.unop).obj W) (cast (congrArg (fun H => (H.obj (a ⊗ b)).torsor.sheaf.obj.obj (op ((Over.map f.as.unop).obj W))) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U X.as.unop))) ((((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a ⊗ₘ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b) ≫ Functor.LaxMonoidal.μ (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor ⋙ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor) a b).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj a) (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj b) W p q)))) =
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
  have hμcomp : (Functor.LaxMonoidal.μ (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor ⋙ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor) a b)
      = (Functor.LaxMonoidal.μ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj a) (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj b)) ≫ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor.map (Functor.LaxMonoidal.μ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor a b) :=
    CategoryTheory.Functor.LaxMonoidal.comp_μ _ _ _ _
  have hT : ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a ⊗ₘ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj a) (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj b) W p q))
      = quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor ⋙ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor).obj a) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor ⋙ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor).obj b) W ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q) := by
    have hspec := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (abelianQuotientStack_picardStructure (J.over U) (d.left.over U) (d.right.over U)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom))))).1 Y.as.unop
    simp only [quotientPicardSection_eq_choose]
    exact hspec.2.2.2.2.2.2.2.2 _ _ _ _ _
  have hR : ((Functor.LaxMonoidal.μ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj a) (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj b)).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor ⋙ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor).obj a) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor ⋙ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor).obj b) W ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q)))
      = quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) X.as.unop (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj a) (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj b) ((Over.map f.as.unop).obj W) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q) := by
    exact rhsRestriction_mu_apply J U d f (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj a) (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj b) W ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q)
  have hM : ∀ s : ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj a) ⊗ (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj b)).torsor.sheaf.obj.obj (op ((Over.map f.as.unop).obj W)),
      (((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor.map (Functor.LaxMonoidal.μ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor a b)).toIso.hom.hom.hom.app (op W) s =
        ((Functor.LaxMonoidal.μ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor a b).toIso.hom.hom.hom.app (op ((Over.map f.as.unop).obj W))) s := by
    intro s
    have h := QuotientObject.pullbackFunctor_map_hom (J.over U) (d.left.over U) (d.right.over U)
      ((J.overPullback AddCommGrpCat.{w} U).map d.hom) f.as.unop
      (Functor.LaxMonoidal.μ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor a b)
    exact congrFun (congrArg (fun ψ => ψ.hom.app (op W)) h) s
  have hS := rhsSliceApp_mu_apply J U d X.as.unop a b ((Over.map f.as.unop).obj W)
    ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p)
    ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q)
  have step1 : ((((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a ⊗ₘ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b) ≫ Functor.LaxMonoidal.μ (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor ⋙ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor) a b).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj a) (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj b) W p q)))
      = (((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor.map (Functor.LaxMonoidal.μ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor a b)).toIso.hom.hom.hom.app (op W) (((Functor.LaxMonoidal.μ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj a) (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj b)).toIso.hom.hom.hom.app (op W)) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a ⊗ₘ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj a) (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj b) W p q))) := by
    rw [hμcomp]
    exact app_comp _ _ _
  have step2 : (((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor.map (Functor.LaxMonoidal.μ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor a b)).toIso.hom.hom.hom.app (op W) (((Functor.LaxMonoidal.μ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj a) (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj b)).toIso.hom.hom.hom.app (op W)) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a ⊗ₘ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj a) (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj b) W p q)))
      = (((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor.map (Functor.LaxMonoidal.μ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor a b)).toIso.hom.hom.hom.app (op W) (((Functor.LaxMonoidal.μ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj a) (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj b)).toIso.hom.hom.hom.app (op W)) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor ⋙ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor).obj a) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor ⋙ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor).obj b) W ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q))) := by
    rw [hT]
  have step3 : (((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor.map (Functor.LaxMonoidal.μ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor a b)).toIso.hom.hom.hom.app (op W) (((Functor.LaxMonoidal.μ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj a) (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj b)).toIso.hom.hom.hom.app (op W)) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor ⋙ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor).obj a) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor ⋙ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor).obj b) W ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q)))
      = (((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor.map (Functor.LaxMonoidal.μ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor a b)).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) X.as.unop (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj a) (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj b) ((Over.map f.as.unop).obj W) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q)) := by
    rw [hR]
  have step4 : (((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor.map (Functor.LaxMonoidal.μ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor a b)).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) X.as.unop (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj a) (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj b) ((Over.map f.as.unop).obj W) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q))
      = ((Functor.LaxMonoidal.μ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor a b).toIso.hom.hom.hom.app (op ((Over.map f.as.unop).obj W))) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) X.as.unop (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj a) (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor.obj b) ((Over.map f.as.unop).obj W) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q)) :=
    hM _
  have h_inner := step1.trans (step2.trans (step3.trans (step4.trans hS)))
  have hcast : cast (congrArg (fun H => (H.obj (a ⊗ b)).torsor.sheaf.obj.obj (op ((Over.map f.as.unop).obj W))) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U X.as.unop))) ((((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a ⊗ₘ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b) ≫ Functor.LaxMonoidal.μ (((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor ⋙ ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor) a b).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) Y.as.unop (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj a) (((((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙ ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor).obj b) W p q)))
      = fwdOfSection J d.left d.right d.hom U X.as.unop (a ⊗ b) ((Over.map f.as.unop).obj W) (quotientPicardSection J d.left d.right d.hom X.as.unop.left a b (X.as.unop.iteratedSliceForward.obj ((Over.map f.as.unop).obj W)) (fwdSection J d.left d.right d.hom U X.as.unop a ((Over.map f.as.unop).obj W) (cast (congrArg (fun H => (H.obj a).torsor.sheaf.obj.obj (op ((Over.map f.as.unop).obj W))) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U X.as.unop))) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p))) (fwdSection J d.left d.right d.hom U X.as.unop b ((Over.map f.as.unop).obj W) (cast (congrArg (fun H => (H.obj b).torsor.sheaf.obj.obj (op ((Over.map f.as.unop).obj W))) ((abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U X.as.unop))) ((((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q)))) := by
    rw [h_inner]
    exact cast_self _ _
  exact (congrArg _ hcast).trans (fwdSection_fwdOfSection J d.left d.right d.hom U X.as.unop (a ⊗ b) ((Over.map f.as.unop).obj W) _)

end HodgeAtoms.Stack
