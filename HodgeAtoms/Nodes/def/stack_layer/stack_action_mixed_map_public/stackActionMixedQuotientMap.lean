module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_quotient
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
  (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)







/-- The mixed map obtained from equivariant postcomposition, over the fixed torsor base,
constructed by the 2-universal property of the 2-fibre product from the forgetful compatibility
of equivariant postcomposition over `BG` and the identity on the torsor base. -/
def stackActionMixedQuotientMap
    (Y : FppfSliceStack S) (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    StackOver.Hom (stackActionMixedQuotient G X A B P) (stackActionMixedQuotient G Y D B P) :=
  stackActionMixedQuotientMapAlong G X A
    (Classical.choose (torsor_classifyingMap_exists G.X B P)) Y D f


end HodgeAtoms.Stack
