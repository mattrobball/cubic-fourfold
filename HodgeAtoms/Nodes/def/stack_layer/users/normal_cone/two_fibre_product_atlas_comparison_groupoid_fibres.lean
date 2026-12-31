module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The source and target of the atlas comparison have groupoid fibres. -/
@[blueprint "def.stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_groupoid_fibres"]
theorem twoFibreProduct_atlasComparison_groupoidFibres
    {X Y Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
    (g : StackInGroupoids.Hom Z Y)
    {U V : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (b : StackInGroupoids.Hom (schemeStack V) Z)
    (R : SpaceRep (a.vcomp f) (b.vcomp g)) :
    IsGroupoidValued (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) ∧ IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} f g) := by
  constructor
  · intro T
    exact inferInstance
  · exact (twoFibreProductStack f g).isGroupoid

end HodgeAtoms.Stack
