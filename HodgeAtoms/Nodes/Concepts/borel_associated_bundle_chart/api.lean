module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
import all HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Unfolding characterization of `BorelAssociatedBundleChart`. -/
theorem borelAssociatedBundleChart_iff (s : ℕ) (U X B : Over S) [MulAction ℂˣ (ComplexPoint X)]
    (Y : Over B.left) (π : U ⟶ B)
    (cover : U ⊗ X ⟶ (Over.map B.hom).obj Y)
    (coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)))
    (eB : ComplexPoint B ≃ₜ borelApproximation PUnit s)
    (eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X) s) :
    BorelAssociatedBundleChart s U X B Y π cover coordinates eB eY ↔
      cover ≫ (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) =
        CartesianMonoidalCategory.fst U X ≫ π ∧
      ∀ u : ComplexPoint U,
        eB (Point.map π u) = TauCeti.BalancedProduct.mk ℂˣ (coordinates u) PUnit.unit ∧
        ∀ x : ComplexPoint X,
          eY (Point.map cover (lift u x)) = TauCeti.BalancedProduct.mk ℂˣ (coordinates u) x := by
  rfl

end HodgeAtoms
