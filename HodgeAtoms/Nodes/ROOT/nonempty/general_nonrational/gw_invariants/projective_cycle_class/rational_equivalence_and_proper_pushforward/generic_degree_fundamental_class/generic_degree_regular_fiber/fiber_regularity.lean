module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import HodgeAtoms.Nodes.Concepts.FiniteFunctionFieldExtensionAlongMorphism
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.etale_differential_bijective

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- If a complex point `y` of the target of a dominant morphism of smooth projective complex
varieties of equal dimension `k` and function field degree `e` has exactly `e` preimages, then the
holomorphic differential at each of them is bijective. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity"]
theorem fiber_regularity_of_cardinality
    (k : ℕ)
    (A B : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral A.left] [AlgebraicGeometry.IsIntegral B.left]
    [SmoothOfRelativeDimension k A.hom] [SmoothOfRelativeDimension k B.hom]
    [IsProjective A.hom] [IsProjective B.hom]
    (g : A ⟶ B) [IsDominant g.left] (e : ℕ)
    (he : finiteFunctionFieldExtensionAlongMorphism ℂ g.left = some e)
    (y : ComplexPoint B)
    (hcard : Nat.card {x : ComplexPoint A // Point.map g x = y} = e) :
    ∀ x : ComplexPoint A, Point.map g x = y →
      Function.Bijective
        (mfderiv 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin k → ℂ)
          (Point.map g : ComplexPoint A → ComplexPoint B) x) := by
  intro x hx
  exact etale_differential_bijective k A B g x
    (fiber_etale_of_cardinality k A B g e he y hcard x hx)

end HodgeAtoms
