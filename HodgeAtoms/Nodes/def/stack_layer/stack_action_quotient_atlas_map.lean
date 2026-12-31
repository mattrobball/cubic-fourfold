module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_public.stackActionQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_marked
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- The atlas map of the torsor presentation of the quotient by a coherent action. -/
@[blueprint "stack_action_quotient_atlas_map"]
def stackActionQuotientAtlasMap {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    StackOver.Hom (StackOver.ofSlice X.val X.property.1 X.property.2)
      (stackActionQuotient G X A) := by
  let P := stackActionQuotientSlicePresentation G X A
  have hP := stackActionQuotient_isStack G X A P.1 P.2.val P.2.property
  exact (StackOver.ofSlice_map_exists X.property.1 hP.1 X.property.2 hP.2
    (stackActionQuotient_unit_marked_exists G X A).choose).choose

end HodgeAtoms.Stack
