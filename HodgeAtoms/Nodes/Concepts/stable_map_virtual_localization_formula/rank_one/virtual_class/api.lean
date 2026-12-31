module

public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_virtual_fundamental_class
import all HodgeAtoms.Nodes.«def».chow.localized_equivariant_virtual_fundamental_class

/-!
# The localized virtual class as a homogeneous class
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- On a nonempty stack the localized equivariant virtual class is the localized class of the
mixed-space virtual class. -/
theorem exists_localizedVirtualClass_eq {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    {v b : ℤ} {r₁ r₀ : ℕ}
    {D : EdidinGrahamRelativeMixedSpaces (stackActionQuotientForget
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action)}
    (degree : v = b + (r₀ : ℤ) - r₁)
    (F : EdidinGrahamCompatibleObstructionTheories D (X.comparisons v) b r₁ r₀)
    (H : EdidinGrahamVirtualConeHypotheses F) :
    ∃ z : EquivariantChowGroup X v, HEq z (tequivariantVirtualFundamentalClass degree F H) ∧
      localizedEquivariantVirtualFundamentalClass X degree F H =
        localizedHomogeneousChowClass X v z := by
  refine ⟨_, ?_, rfl⟩
  rw [dif_pos hX]
  first
    | exact cast_heq _ _
    | exact eqRec_heq _ _
    | simp

end HodgeAtoms.Stack
