module

public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecomp.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcomp.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} (G : Grp (Over S))
variable [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- A compatible square of equivariant cocones yields a vertical comparison of the
two composites of descended functors. -/
theorem descentEvaluation_square {X Y Z W : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val}
    {c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action}
    {c' : B.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) W.val).action}
    {d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val}
    {d' : (stackActionQuotientSlicePresentation G Y B).1 ⟶ W.val}
    (α : A.action ⟶ B.action) (m : Z.val ⟶ W.val)
    (sq : c ≫ (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft m ≅
      α ≫ c')
    (hd : IsTorsorQuotientCoconeEvaluationId G X Z A c d)
    (hd' : IsTorsorQuotientCoconeEvaluationId G Y W B c' d') :
    ∃ e : Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A B α ≫ d') ≅
        Pseudofunctor.CoGrothendieck.map (d ≫ m),
      ∀ x, (Pseudofunctor.CoGrothendieck.forget W.val).map (e.hom.app x) = 𝟙 x.base :=
  IsTorsorQuotientCoconeEvaluationId.existsIso G
    (IsTorsorQuotientCoconeEvaluationId.precomp_sliceMap G (X := X) (A := A) α hd')
    (IsTorsorQuotientCoconeEvaluationId.postcomp G (W := W) m sq hd)

end HodgeAtoms.Stack
