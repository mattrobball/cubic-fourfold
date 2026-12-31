module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- A homotopy fiber of a morphism `φ : Y ⟶ Z` in the derived category of sheaves of
`R`-modules on the small étale site of a stack: an object `fiber` with maps
`fiber ⟶ Y` and `Z ⟶ fiber[1]` completing the distinguished triangle
`fiber → Y → Z → fiber[1]` with middle map `φ`. -/
@[blueprint "homotopy_fiber_of_morphism"]
structure HomotopyFiberOfMorphism {X : StackInGroupoids.{u}}
    {Y Z : DerivedCategory (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))}
    (φ : Y ⟶ Z) where
  fiber : DerivedCategory (SheafOfModules.{u + 1}
    (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
  inclusion : fiber ⟶ Y
  out : Z ⟶ fiber⟦(1 : ℤ)⟧
  distinguished : CategoryTheory.Pretriangulated.Triangle.mk inclusion φ out ∈
    distTriang _

end HodgeAtoms.Stack
