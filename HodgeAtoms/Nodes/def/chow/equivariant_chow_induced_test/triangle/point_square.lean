module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.chartmap.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.quotient_square
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.op_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.label_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.point
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.precomp_descent
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "Q(" G "," X "," A ")" => stackActionQuotientSliceStack G X A

set_option quotPrecheck false in
local notation "Rev(" J "," Z ")" => (J).rightOp ⋙ coGrothendieckReverseFunctor (Z).val (Z).property.1
set_option quotPrecheck false in
local notation "Chart(" G "," c "," Z ")" => Pseudofunctor.Grothendieck.map c ⋙
  grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) (Z).val

section
variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom]

/-- The chart of a specified identity evaluation is fully faithful, fibred
over the labels and locally covers all quotient objects. -/
theorem markedChart_full_cover (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Q(G,X,A).val).action)
    (hc : IsTorsorQuotientCoconeEvaluationId G X Q(G,X,A) A c (𝟙 _)) :
    let P := stackActionQuotientSlicePresentation G X A
    ∃ J : A.action.Grothendieckᵒᵖ ⥤ Q(G,X,A).val.CoGrothendieck,
      Rev(J,Q(G,X,A)) = Chart(G,c,Q(G,X,A)) ∧
      J ⋙ Pseudofunctor.CoGrothendieck.forget P.1 =
        (Pseudofunctor.Grothendieck.forget A.action ⋙
          Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).op ⋙ unopUnop (Over S) ∧
      J.Full ∧ J.Faithful ∧
      Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (J ⋙ Pseudofunctor.CoGrothendieck.forget P.1) ∧
      ∀ U (b : (Pseudofunctor.CoGrothendieck.forget P.1).Fiber U), ∃ R ∈ (Scheme.fppfTopology.over S) U,
        ∀ ⦃V : Over S⦄ ⦃l : V ⟶ U⦄, R l → ∃ y, ∃ m : J.obj y ⟶ b.val,
          (Pseudofunctor.CoGrothendieck.forget P.1).IsHomLift l m := by
  intro P
  obtain ⟨I, e, p, f, g, h⟩ := markedChart_identity G X A c hc
  exact ⟨I, e, p, f, g, markedChart_over_labels G X A I p h⟩

end

end HodgeAtoms.Stack
