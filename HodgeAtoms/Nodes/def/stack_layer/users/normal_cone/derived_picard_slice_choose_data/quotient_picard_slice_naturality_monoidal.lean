module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_braided
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_tensor_hom_ext
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_naturality_monoidal_lhs
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_naturality_monoidal_rhs
import StacksFrontier.CategoryTheory.Monoidal.NatTransIsMonoidalOfTensor

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

/-- The naturality isomorphisms of the quotient stack slice restriction are
monoidal for the chosen braided fibre structures of
`quotient_picard_slice_braided` and the chosen strong monoidal restriction
functors: restricting a contracted product to a slice and then transporting is
transporting and then restricting. -/
@[blueprint "quotient_picard_slice_naturality_monoidal"]
theorem quotientPicard_sliceNaturalityMonoidal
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
    NatTrans.IsMonoidal
      (show (((Over.forget U).op.toPseudofunctor.comp
            (abelianQuotientStack J d.left d.right d.hom)).map f).toFunctor ⋙
            ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app Y).toFunctor ⟶
          ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).app X).toFunctor ⋙
            ((abelianQuotientStack (J.over U) (d.left.over U) (d.right.over U)
              ((J.overPullback AddCommGrpCat.{w} U).map d.hom)).map f).toFunctor
        from ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality f).hom.toNatTrans) := by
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
    have cast_inj : ∀ {α β : Type w} (h : α = β) {a b : α}, cast h a = cast h b → a = b := by
      intro α β h a b hh
      cases h
      exact hh
    refine Stacks.CategoryTheory.NatTrans.isMonoidal_of_tensor _ ?_
    intro a b
    apply quotientPicard_tensorHomExt J U d Y.as.unop
    intro W p q
    have hB := quotientPicard_sliceNaturalityMonoidal_lhs J U d f a b W p q
    have hC := quotientPicard_sliceNaturalityMonoidal_rhs J U d f a b W p q
    have hcomb := hB.trans hC.symm
    have hcast := congrArg (fwdOfSection J d.left d.right d.hom U X.as.unop (a ⊗ b)
      ((Over.map f.as.unop).obj W)) hcomb
    rw [fwdOfSection_fwdSection, fwdOfSection_fwdSection] at hcast
    exact cast_inj _ hcast

end HodgeAtoms.Stack