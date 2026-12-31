module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.GroupTheory.Finiteness

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
  (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)








/-- The morphism underlying an equivariant map, obtained by restricting to identity labels. -/
def coherentActionUnderlyingMap
    (Y : FppfSliceStack S) (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    StackOver.Hom (StackOver.ofSlice X.val X.property.1 X.property.2)
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2) := by
  let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
  let f' : X.val ⟶ Y.val := A.restrict ▸ D.restrict ▸ J.whiskerLeft f
  exact StackOver.ofSliceMap X.property.1 Y.property.1
    X.property.2 Y.property.2 f'

end HodgeAtoms.Stack
