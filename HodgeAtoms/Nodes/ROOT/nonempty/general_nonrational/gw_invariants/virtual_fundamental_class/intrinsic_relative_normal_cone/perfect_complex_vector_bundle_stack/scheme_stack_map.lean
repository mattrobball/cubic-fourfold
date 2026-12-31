module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete

@[expose] public section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory

universe u
namespace HodgeAtoms

/-- The morphism of scheme stacks induced by a morphism `φ : V' ⟶ V` of schemes. -/
def schemeStackMap {V' V : Scheme.{u}} (φ : V' ⟶ V) :
    StackInGroupoids.Hom (schemeStack V') (schemeStack V) :=
  CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map φ)

end HodgeAtoms
