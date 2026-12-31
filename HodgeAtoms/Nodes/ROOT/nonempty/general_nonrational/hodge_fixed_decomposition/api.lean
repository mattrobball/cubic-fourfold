module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry AlgebraicTopology
open scoped DirectSum TensorProduct
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

/-- Unfolding equation for `IsHodgeAdaptedBasis`. -/
theorem isHodgeAdaptedBasis_iff (Y : SmoothProjectiveComplexVariety) {J : Type}
    (φ : Module.Basis J ℚ (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)))
    (S : Finset J) :
    IsHodgeAdaptedBasis Y φ S ↔
      ((∀ i, i ∈ S ↔ (1 : ℂ) ⊗ₜ[ℚ] φ i ∈
          ⨆ p : ℤ, (smoothProjectiveBettiHodgeStructure Y.over).piece (p, p)) ∧
        ∀ v : (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)),
          (1 : ℂ) ⊗ₜ[ℚ] v ∈
            ⨆ p : ℤ, (smoothProjectiveBettiHodgeStructure Y.over).piece (p, p) →
              v ∈ Submodule.span ℚ (φ '' S)) := by
  rfl

end HodgeAtoms
