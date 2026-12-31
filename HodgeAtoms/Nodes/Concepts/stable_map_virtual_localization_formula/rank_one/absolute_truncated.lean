module

public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.assembly

/-!
# The equivariant virtual class of an absolute obstruction theory is that of its truncation
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Spl(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- An absolute descent of an equivariant obstruction theory to the mixed stages computes the
componentwise class of its truncation. -/
theorem componentwiseTruncatedVirtualClass_of_absolute {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base
      (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (_ : DmActionRealizesCoherentAction (X := X.stack) act X.action)
      (actS : DmStackGroupAction (G := T.X) base.X base.toBase)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat T.X.hom))
      (r₁ r₀ : ℕ),
      let v := (r₀ : ℤ) - r₁
      ∀ (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons v) 0 r₁ r₀)
        (H : EdidinGrahamVirtualConeHypotheses A), IsAbsoluteMixedObstructionDescent X E A →
      ∀ z : EquivariantChowGroup X v,
        HEq z (tequivariantVirtualFundamentalClass (show v = 0 + (r₀ : ℤ) - r₁ by simp [v]) A H) →
        ComponentwiseTruncatedVirtualClass X T (𝟙 T) act E.underlying.presentation
          (E.underlying.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _)
          E.sourceDescent
          (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) v z) := by
  intro S T M base hS hGX hGS q D act hact actS m E r₁ r₀ v A H hdesc z hz
  exact componentwiseTruncatedVirtualClass_phi X act hact actS m E r₁ r₀
    (show v = 0 + (r₀ : ℤ) - r₁ by simp [v]) A H hdesc z hz

end HodgeAtoms
