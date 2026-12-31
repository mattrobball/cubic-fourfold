module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

/-- Introduction lemma for the sealed predicate `IsHodgeAdaptedBasis`. -/
theorem isHodgeAdaptedBasis_intro (Y : SmoothProjectiveComplexVariety) {J : Type}
    (φ : Module.Basis J ℚ
      (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)))
    (S : Finset J)
    (hmem : ∀ i, i ∈ S ↔ (1 : ℂ) ⊗ₜ[ℚ] φ i ∈
      ⨆ p : ℤ, (smoothProjectiveBettiHodgeStructure Y.over).piece (p, p))
    (hspan : ∀ v : (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)),
      (1 : ℂ) ⊗ₜ[ℚ] v ∈
        ⨆ p : ℤ, (smoothProjectiveBettiHodgeStructure Y.over).piece (p, p) →
        v ∈ Submodule.span ℚ (φ '' S)) :
    IsHodgeAdaptedBasis Y φ S := by
  exact ⟨hmem, hspan⟩

end HodgeAtoms
