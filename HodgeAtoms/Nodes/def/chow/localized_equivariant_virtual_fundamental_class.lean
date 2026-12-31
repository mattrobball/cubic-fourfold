module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class
public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The image of the mixed-space Behrend–Fantechi class in character-localized
total equivariant Chow homology. The empty stack has zero Chow homology. -/
@[blueprint "localized_equivariant_virtual_fundamental_class"]
def localizedEquivariantVirtualFundamentalClass {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v b : ℤ} {r₁ r₀ : ℕ}
    {D : EdidinGrahamRelativeMixedSpaces (stackActionQuotientForget
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action)}
    (degree : v = b + (r₀ : ℤ) - r₁)
    (F : EdidinGrahamCompatibleObstructionTheories D (X.comparisons v) b r₁ r₀)
    (H : EdidinGrahamVirtualConeHypotheses F) : LocalizedEquivariantChow X := by
  classical
  let homogeneous : EquivariantChowGroup X v := by
    by_cases hx : Nonempty (GeometricPoint X.toStackOver.X)
    · simpa only [EquivariantChowGroup, ite_eq_left hx] using
        (tequivariantVirtualFundamentalClass degree F H)
    · exact 0
  exact localizedHomogeneousChowClass X v homogeneous

end HodgeAtoms.Stack
