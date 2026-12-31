module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_sections
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_tensor_law
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_tensor_law
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor

/-!
# The braided slice transport carries sections
-/

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)

/-- The quotient stack slice restriction carries sections: a section of a torsor over the
iterated slice is a section of its transport. -/
@[blueprint "slice_restriction_sections"]
noncomputable def sliceRestrictionSections (d : Arrow (Sheaf J AddCommGrpCat.{w})) :
    SliceSections J U d (𝟙 ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))
      (abelianQuotientStackSliceRestriction J d.left d.right d.hom U) where
  left_surjective _ _ a := ⟨a, rfl⟩
  sec _ _ _ p := p
  sec_bijective _ _ _ := Function.bijective_id
  sec_res V x _ _ g p := fwdOfSection_map J d.left d.right d.hom U V x g p
  sec_smul V x W a p := (fwdOfSection_smul J d.left d.right d.hom U V x W a p).symm
  sec_toB V x W p := fwdFunctor_toB J d.left d.right d.hom U V x W p
  sec_map V _ _ f W p := fwdFunctor_map_app J d.left d.right d.hom U V f W p
  sec_naturality g x W p :=
    congrArg (fun k => (k.toNatTrans.app x).toIso.hom.hom.hom.app (op W) p)
      ((abelianQuotientStackSliceRestriction J d.left d.right d.hom U).naturality
        g.op.toLoc).hom_inv_id

variable [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
  [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]

/-- A braided slice transport satisfying the tensorator law carries sections, and its tensorator
carries the contracted section of two transported sections to the transport of their contracted
section. -/
@[blueprint "slice_sections_of_tensor_law"]
theorem exists_sliceSections (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    (ηcan : ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U) ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d))
      (quotientPicardRestriction (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)))
    (h : quotientPicardSliceTensorLaw J U d ηcan) :
    ∃ S : SliceSections J U d (𝟙 ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))
        ηcan.toStrongTrans,
      ∀ (V : Over U) (x y : sliceQuotientObjects J d.left d.right d.hom V.left) (W : Over V),
        letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
          (PicardStackDiagram.ofArrow J d).monoidal ⟨op V.left⟩
        letI : MonoidalCategory (sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
            ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V) :=
          (PicardStackDiagram.ofArrow (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).monoidal ⟨op V⟩
        let F : sliceQuotientObjects J d.left d.right d.hom V.left ⥤
            sliceQuotientObjects (J.over U) (d.left.over U) (d.right.over U)
              ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V :=
          (ηcan.toStrongTrans.app ⟨op V⟩).toFunctor
        ∀ (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W)))
          (q : y.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))),
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ F
            ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y).toIso.hom.hom.hom.app (op W)
              (quotientPicardSection (J.over U) (d.left.over U) (d.right.over U)
                ((J.overPullback AddCommGrpCat.{w} U).map d.hom) V (F.obj x) (F.obj y) W
                (S.sec V x W p) (S.sec V y W q)) =
            S.sec V (MonoidalCategoryStruct.tensorObj x y) W
              (quotientPicardSection J d.left d.right d.hom V.left x y
                (V.iteratedSliceForward.obj W) p q) := by
  obtain ⟨T, br, hn⟩ := ηcan
  obtain ⟨h₁, h₂⟩ := h
  change T = abelianQuotientStackSliceRestriction J d.left d.right d.hom U at h₁
  subst h₁
  refine ⟨sliceRestrictionSections J U d, fun V x y W p q => ?_⟩
  exact eq_of_heq (h₂ V x y W p q p q HEq.rfl HEq.rfl)

end HodgeAtoms.Stack
