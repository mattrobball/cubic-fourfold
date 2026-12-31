module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType
public import TauCeti.GroupTheory.Finiteness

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

/-- The mixed quotient's map to the base scheme of the torsor. -/
def stackActionMixedQuotientToBase :
    StackOver.Hom (stackActionMixedQuotient G X A B P)
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))) :=
  StackOver.twoFibreProductSnd (stackActionQuotientForget G X A)
    (Classical.choose (torsor_classifyingMap_exists G.X B P))








end HodgeAtoms.Stack
