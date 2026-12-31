module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class

/-!
# The canonical integral comparison and first Chern class

The comparison in each degree is the inverse of the existing singular-to-sheaf map.
The existing theorem `sheafSingularComparison` proves naturality of this exact
`AddEquiv.ofBijective` construction under holomorphic maps. The second component
reuses `integralFirstChernClass`, whose definition is the image of the
exponential-sequence connecting class under this same comparison in degree two,
with the constant sheaves with values `ULift ℤ` and `ℤ` identified by `AddEquiv.ulift`.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Bundle AlgebraicTopology.Singular
open HodgeAtoms.SheafSingular
open scoped Manifold ContDiff

/-- The canonical comparisons `Hᵏ(Y, ℤ_Y) ≃+ Hᵏ_sing(Y; ℤ)`, natural in holomorphic maps,
and the integral singular first Chern class of a holomorphic line bundle `E` on `Y`.
The inverse comparison is the singular-cochain-resolution map `σ_Y`, and the Chern class
is the comparison image of `δ_Y [E]` for the exponential map `exp (2πi ·)`.
All cohomology groups, bundle structures, and connecting classes are the existing ones. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison"]
def HodgeAtoms.sheafSingularComparisonWithChernClass (n : ℕ) (Y : Type)
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (E : Y → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
    [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin n → ℂ)] :
    (∀ k : ℕ, CategoryTheory.Sheaf.H (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) k ≃+
      Cohomology ℤ (TopCat.of Y) k) × Cohomology ℤ (TopCat.of Y) 2 := by
  let comparison : ∀ k : ℕ,
      CategoryTheory.Sheaf.H (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) k ≃+
        Cohomology ℤ (TopCat.of Y) k := fun k ↦
    (AddEquiv.ofBijective
      (M := Cohomology ℤ (TopCat.of Y) k)
      (N := CategoryTheory.Sheaf.H (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) k)
      (F := Cohomology ℤ (TopCat.of Y) k →+
        CategoryTheory.Sheaf.H (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) k)
      (singularToConstantSheafCohomology n Y k)
      (private_decl% (singularToConstantSheafCohomology_bijective n Y k))).symm
  exact (comparison, HodgeAtoms.integralFirstChernClass n Y E)

end
