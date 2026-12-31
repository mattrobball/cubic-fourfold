module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_map
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient_public.edidinGrahamMixedQuotient

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

/-- The mixed quotient of a coherent action and a specified left fppf torsor,
using the quotient's forgetful map to BG and the torsor's classifying map. -/
@[blueprint "stack_action_mixed_quotient"]
def stackActionMixedQuotient {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B) : StackOver S :=
  let classifies := torsor_classifyingMap_exists G.X B P
  edidinGrahamMixedQuotient B (stackActionQuotientForget G X A) P
    (Classical.choose classifies) (Classical.choose_spec classifies)

end HodgeAtoms.Stack
