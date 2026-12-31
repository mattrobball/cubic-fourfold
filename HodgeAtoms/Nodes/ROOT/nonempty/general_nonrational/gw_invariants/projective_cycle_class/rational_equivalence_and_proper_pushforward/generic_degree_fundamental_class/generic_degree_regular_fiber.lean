module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import HodgeAtoms.Nodes.Concepts.FiniteFunctionFieldExtensionAlongMorphism
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_cardinality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A dominant morphism of smooth projective complex varieties of equal dimension `k` and function
field degree `e` has a complex point `y` of the target whose fibre on complex points has exactly
`e` elements, with bijective holomorphic differential at each of them. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber"]
theorem exists_regular_fiber_of_generic_degree
    (k : ℕ)
    (A B : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral A.left] [AlgebraicGeometry.IsIntegral B.left]
    [SmoothOfRelativeDimension k A.hom] [SmoothOfRelativeDimension k B.hom]
    [IsProjective A.hom] [IsProjective B.hom]
    (g : A ⟶ B) [IsDominant g.left] (e : ℕ)
    (he : finiteFunctionFieldExtensionAlongMorphism ℂ g.left = some e) :
    ∃ y : ComplexPoint B,
      Nat.card {x : ComplexPoint A // Point.map g x = y} = e ∧
      ∀ x : ComplexPoint A, Point.map g x = y →
        Function.Bijective
          (mfderiv 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin k → ℂ)
            (Point.map g : ComplexPoint A → ComplexPoint B) x) := by
  obtain ⟨y, hcard⟩ := exists_fiber_cardinality_of_generic_degree k A B g e he
  exact ⟨y, hcard, fiber_regularity_of_cardinality k A B g e he y hcard⟩

end HodgeAtoms
