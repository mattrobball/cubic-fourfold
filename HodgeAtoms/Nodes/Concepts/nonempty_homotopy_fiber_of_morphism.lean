module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.homotopy_fiber_of_morphism

public noncomputable section

open CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- Every morphism in the small-étale derived category of a stack has a homotopy fiber: the
distinguished triangle completing it exists in the pretriangulated derived category. -/
theorem nonemptyHomotopyFiberOfMorphism {X : StackInGroupoids.{u}}
    {Y Z : DerivedCategory (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))}
    (φ : Y ⟶ Z) : Nonempty (HomotopyFiberOfMorphism φ) := by
  obtain ⟨W, g, h, hT⟩ := CategoryTheory.Pretriangulated.distinguished_cocone_triangle₁ φ
  exact ⟨⟨W, g, h, hT⟩⟩

end HodgeAtoms.Stack
