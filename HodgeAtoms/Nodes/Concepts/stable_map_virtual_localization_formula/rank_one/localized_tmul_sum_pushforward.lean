module

public import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.localized_sums

/-!
# The localization of a sum of pushforwards of homogeneous classes

The localization of the sum of the pushforwards of homogeneous classes is the sum of the
pushforwards of their localizations.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- The localization of the sum of the pushforwards of homogeneous classes is the sum of the
pushforwards of their localizations. -/
theorem localizedTmul_sum_pushforward {k : Type} [Field k] {r : ℕ} {J₀ : Type*} [Fintype J₀]
    (Z : J₀ → AffineEquivariantDMStack k r) (X : AffineEquivariantDMStack k r)
    (t : ∀ c, (Z c).action.action ⟶ X.action.action)
    (hp : ∀ c, IsProperMorphismDMStacks (Z c).isDM X.isDM
      (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
        (Z c).stack (Z c).action X.stack X.action (t c)))
    (v : J₀ → ℤ) (w : ∀ c, EquivariantChowGroup (Z c) (v c))
    (y : ∀ c, LocalizedEquivariantChow (Z c))
    (hy : ∀ c, y c = localizedHomogeneousChowClass (Z c) (v c) (w c)) :
    LocalizedEquivariantChow.tmul X 1 (∑ c, DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j)
        (v c) (equivariantChowPushforward (Z c) X (t c) (hp c) (v c) (w c))) =
      ∑ c, localizedEquivariantChowPushforward (Z c) X (t c) (hp c) (y c) := by
  obtain rfl : y = fun c => localizedHomogeneousChowClass (Z c) (v c) (w c) := funext hy
  rw [localizedTmul_sum]
  exact Finset.sum_congr rfl fun c _ =>
    (localizedPushforward_homogeneous (Z c) X (t c) (hp c) (v c) (w c)).symm

end HodgeAtoms
