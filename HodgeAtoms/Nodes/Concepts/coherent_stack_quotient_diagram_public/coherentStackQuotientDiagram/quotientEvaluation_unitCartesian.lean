module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.unitCartesianAssembly
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.unitCartesian.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] {X Y : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val}

theorem quotientEvaluation_unitCartesian
    (qA : A.action ⟶ (Grothendieck.forget
      (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
      (stackActionQuotientSlicePresentation G X A).1)
    (qB : B.action ⟶ (Grothendieck.forget
      (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
      (stackActionQuotientSlicePresentation G Y B).1)
    (hA : IsTorsorQuotientCoconeEvaluationId G X
      ⟨(stackActionQuotientSlicePresentation G X A).1,
        stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property⟩
      A qA (𝟙 _))
    (hB : IsTorsorQuotientCoconeEvaluationId G Y
      ⟨(stackActionQuotientSlicePresentation G Y B).1,
        stackActionQuotient_isStack G Y B _ _ (stackActionQuotientSlicePresentation G Y B).2.property⟩
      B qB (𝟙 _))
    (α : A.action ⟶ B.action) :
    let PA := stackActionQuotientSlicePresentation G X A
    let hPA := stackActionQuotient_isStack G X A PA.1 PA.2.val PA.2.property
    let jA : X.val ⟶ PA.1 := Eq.mp
      (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D)
        A.restrict (identityLabelProjection G PA.1))
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft qA)
    let kA : StackOver.Hom (OnBase X) (stackActionQuotient G X A) :=
      StackOver.ofSliceMap X.property.1 hPA.1 X.property.2 hPA.2 jA
    let PB := stackActionQuotientSlicePresentation G Y B
    let hPB := stackActionQuotient_isStack G Y B PB.1 PB.2.val PB.2.property
    let jB : Y.val ⟶ PB.1 := Eq.mp
      (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D)
        B.restrict (identityLabelProjection G PB.1))
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft qB)
    let kB : StackOver.Hom (OnBase Y) (stackActionQuotient G Y B) :=
      StackOver.ofSliceMap Y.property.1 hPB.1 Y.property.2 hPB.2 jB
    IsTwoCartesian kA.left (coherentActionUnderlyingMap G X A Y B α).left
      (stackActionQuotientMap G X Y A B α).left kB.left := by
  intro PA hPA jA kA PB hPB jB kB
  obtain ⟨LA, iA, LB, iB, N, hiA, hLA, hiB, hLB, hN, fullA, essA, fullB⟩ :=
    exists_equivariantUnitLift_natural G A B X.property.1 Y.property.1 α
  obtain ⟨θA, hθA⟩ := exists_unitLift_iso_of_evaluationId G X A qA hA LA iA hiA hLA
  obtain ⟨θB, hθB⟩ := exists_unitLift_iso_of_evaluationId G Y B qB hB LB iB hiB hLB
  exact quotientEvaluation_unitCartesian_of_unitLifts G X Y A B α jA jB
    LA.functor LB.functor LA.functor_forget LB.functor_forget N hN fullA essA fullB
    θA hθA θB hθB

end HodgeAtoms.Stack
