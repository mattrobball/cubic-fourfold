module

public import HodgeAtoms.Nodes.«def».stack_layer.relative_obstruction_theory_of_two_term_morphism
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import all HodgeAtoms.Nodes.«def».stack_layer.relative_obstruction_theory_of_two_term_morphism

/-!
# The parts of the obstruction theory of a two-term morphism
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- A property of a cotangent presentation, a complex and a morphism to the cotangent complex holds
for the obstruction theory of a two-term morphism, if it holds for that morphism composed with every
isomorphism from another complex. -/
theorem relativeObstructionTheoryOfTwoTermMorphism_induction
    {X B : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X B}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (A : RelativeDmCotangentPresentation f)
    {E : DerivedCategory (DifferentialStackModules X)}
    (P : GlobalTwoTermPresentation X hX E) (φ : E ⟶ A.cotangentObject hX hB)
    [IsIso ((DerivedCategory.homologyFunctor _ 0).map φ)]
    [Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ)]
    (motive : ∀ (A' : RelativeDmCotangentPresentation f)
      (M : DerivedCategory (DifferentialStackModules X)), (M ⟶ A'.cotangentObject hX hB) → Prop)
    (h : ∀ (M : DerivedCategory (DifferentialStackModules X)) (e : M ≅ E),
      motive A M (e.hom ≫ φ)) :
    motive (relativeObstructionTheoryOfTwoTermMorphism hX hB A P φ).presentation
      (DerivedCategory.Q.obj (relativeObstructionTheoryOfTwoTermMorphism hX hB A P φ).resolution)
      (relativeObstructionTheoryOfTwoTermMorphism hX hB A P φ).morphism :=
  h _ P.iso

end HodgeAtoms.Stack
