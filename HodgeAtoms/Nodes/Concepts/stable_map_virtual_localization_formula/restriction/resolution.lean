module

public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory

/-!
# The terms of the resolution of an obstruction theory

The resolution is concentrated in degrees `-1` and `0`, and all its terms are vector bundles.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {X B : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X B} {hX : IsDeligneMumford X}
  {hB : IsAlgebraicStack B} (E : RelativePerfectObstructionTheory f hX hB)

/-- The resolution of an obstruction theory vanishes outside the degrees `-1` and `0`. -/
theorem obstructionResolution_isZero (n : ℤ) (hn : n < -1 ∨ 0 < n) :
    Limits.IsZero (E.resolution.X n) := by
  have := E.boundedBelow
  have := E.boundedAbove
  rcases hn with hn | hn
  · exact E.resolution.isZero_of_isStrictlyGE (-1) n hn
  · exact E.resolution.isZero_of_isStrictlyLE 0 n hn

/-- All terms of the resolution of an obstruction theory are vector bundles. -/
theorem obstructionResolution_isFiniteLocallyFree (n : ℤ) :
    SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
      (E.resolution.X n) := by
  by_cases h₁ : -1 ≤ n
  · by_cases h₀ : n ≤ 0
    · exact E.finiteLocallyFreeAt n h₁ h₀
    · exact isFiniteLocallyFree_of_isZero (Z := E.resolution.X n) (obstructionResolution_isZero E n (Or.inr (by omega)))
  · exact isFiniteLocallyFree_of_isZero (Z := E.resolution.X n) (obstructionResolution_isZero E n (Or.inl (by omega)))

end HodgeAtoms
