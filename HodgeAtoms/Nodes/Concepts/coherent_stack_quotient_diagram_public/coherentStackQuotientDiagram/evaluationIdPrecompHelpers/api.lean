module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The defining formula for `totalFiberApp`: evaluating the fibre inclusion of the fibre
morphism at the given labelled point. -/
theorem totalFiberApp_def {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {x y : StackActionQuotientTotal G A} (u : x ⟶ y)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj x.base)) :
    totalFiberApp G u l = (Functor.Fiber.fiberInclusion.map u.fiber).app l := by
  rfl

end HodgeAtoms.Stack
