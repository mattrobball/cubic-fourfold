module

public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
import all HodgeAtoms.Nodes.change.virtual_borel_pushforward
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.linear.api

/-!
# Integration against the zero class
-/

public section

open CategoryTheory AlgebraicTopology.Singular
open scoped DirectSum

namespace HodgeAtoms

local notation "Hβ(" K ":" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) X j : Type))

/-- Integration of any cohomology class against the zero homology class is zero. -/
theorem virtualBorelPushforward_zero_class
    (K : Type) [CommRing K] {X : TopCat} {B : Type} [TopologicalSpace B] [T2Space B]
    (b v : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (orientation : TauCeti.HomologicalOrientation B (Fin b → ℝ) b) (p : X ⟶ TopCat.of B)
    (α : DirectSum ℕ (Hβ(K : X))) :
    virtualBorelPushforward K b v orientation p 0 α = 0 := by
  classical
  unfold virtualBorelPushforward
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · dsimp only
    rw [map_zero, map_zero, poincareDual_zero]
    exact map_zero (DirectSum.of (fun k => ↥(Cohomology K (TopCat.of B) k)) _)
  · rfl

end HodgeAtoms
