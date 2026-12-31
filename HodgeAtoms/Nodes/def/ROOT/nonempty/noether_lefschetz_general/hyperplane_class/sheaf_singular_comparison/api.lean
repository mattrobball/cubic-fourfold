module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison

public section

open CategoryTheory TopologicalSpace Bundle AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The second component of `sheafSingularComparisonWithChernClass` is the integral first
Chern class: the comparison pair is defined with that class as its second component. -/
theorem sheafSingularComparisonWithChernClass_snd (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (E : Y → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
    [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin n → ℂ)] :
    (sheafSingularComparisonWithChernClass n Y E).2 = integralFirstChernClass n Y E := rfl

end HodgeAtoms
