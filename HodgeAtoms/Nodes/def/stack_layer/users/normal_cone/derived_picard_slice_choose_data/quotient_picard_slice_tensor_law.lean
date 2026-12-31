module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSection

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

/-- The tensorator law fixing a braided slice transport over `U` for an arrow `d`: the
underlying strong transformation is the quotient stack slice restriction, and on every
iterated slice the tensorator carries the chosen contracted-product section of the
transported pair to the transport of the chosen contracted-product section of the original
pair. -/
noncomputable def quotientPicardSliceTensorLaw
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
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))) : Prop :=
  let dU : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d
  ηcan.toStrongTrans =
    abelianQuotientStackSliceRestriction J d.left d.right d.hom U ∧
  (∀ (V : Over U) (x y : sliceQuotientObjects J d.left d.right d.hom V.left)
    (W' : Over V),
    letI : MonoidalCategory (sliceQuotientObjects J d.left d.right d.hom V.left) :=
      (PicardStackDiagram.ofArrow J d).monoidal ⟨op V.left⟩
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) dU.left dU.right dU.hom V) :=
      (PicardStackDiagram.ofArrow (J.over U) dU).monoidal ⟨op V⟩
    let F : sliceQuotientObjects J d.left d.right d.hom V.left ⥤
        sliceQuotientObjects (J.over U) dU.left dU.right dU.hom V :=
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
          (quotientPicardSection (J.over U) dU.left dU.right dU.hom V
            (F.obj x) (F.obj y) W' pF qF))
        (quotientPicardSection J d.left d.right d.hom V.left x y
          (V.iteratedSliceForward.obj W') pS qS))

end HodgeAtoms.Stack
