module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_extension_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor

public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

/-- Compatibility of a slice comparison `η` between scalar Picard extensions with the
global and slice quotient-stack fibre presentations via slice transport and quotient pushforward. -/
@[blueprint "scalar_picard_slice_fibre_presentation"]
structure ScalarPicardExtensionData.IsSliceFibrePresentation
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    (O : Sheaf J RingCat.{w}) (U : C)
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {X XU D DU : Type*} [Category* X] [Category* XU] [Category* D] [Category* DU]
    {T : X ⥤ Arrow (SheafOfModules.{w} O)}
    {TU : XU ⥤ Arrow (SheafOfModules.{w} (O.over U))}
    {Q : X ⥤ D} {QU : XU ⥤ DU}
    (R : X ⥤ XU)
    (E : ScalarPicardExtensionData T Q)
    (EU : ScalarPicardExtensionData TU QU)
    (truncation : (T ⋙ (SheafOfModules.toSheaf O).mapArrow) ⋙
        (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅
      R ⋙ (TU ⋙ (SheafOfModules.toSheaf (O.over U)).mapArrow))
    (η : ∀ K, ((E.diagram K).reindex
        (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)).Hom
      (EU.diagram (R.obj K))
      (PicardStackDiagram.reindexTransition
        (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op) (E.transition K))
      (EU.transition (R.obj K))) : Prop where
  fibreIso :
    ∀ (K : X) (V : Over U),
      let Kᵤ := R.obj K
      let d := ((SheafOfModules.toSheaf O).mapArrow).obj (T.obj K)
      let pullback := (J.over U).overPullback AddCommGrpCat.{w} V
      let sq := pullback.mapArrow.map (truncation.hom.app K)
      let transport := fwdFunctor J d.left d.right d.hom U V
      let push := QuotientObject.pushforward (J := (J.over U).over V)
        sq.left sq.right sq.w.symm
      let globalPresentation := (E.comparison K).toStrongTrans.app ⟨op V.left⟩
      let slicePresentation := (EU.comparison Kᵤ).toStrongTrans.app ⟨op V⟩
      let comparison :=
        (η K).toStrongTrans.app
          ⟨(multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor.obj (op V)⟩
      Nonempty (comparison.toFunctor ⋙ slicePresentation.toFunctor ≅
        globalPresentation.toFunctor ⋙ transport ⋙ push)

end HodgeAtoms.Stack
