module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
import all HodgeAtoms.Nodes.change.virtual_borel_pushforward

public section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open scoped Classical

namespace HodgeAtoms

local notation "Hβ(" K ":" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) X j : Type))

/-- The finite-stage virtual pushforward is the finite-support sum of its graded contributions. -/
@[blueprint "HodgeAtoms.virtualBorelPushforward_apply"]
theorem virtualBorelPushforward_apply
    (K : Type) [CommRing K] {X : TopCat} {B : Type} [TopologicalSpace B] [T2Space B]
    (b v : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (orientation : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (p : X ⟶ TopCat.of B) (virtualClass : Homology K X v)
    (α : DirectSum ℕ (Hβ(K : X))) :
    virtualBorelPushforward K b v orientation p virtualClass α =
      ∑ j ∈ α.support,
        if h : j ≤ v ∧ v - j ≤ b then
          let cap := X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
            j (v - j) v (Nat.add_sub_of_le h.1) (α j)
          let z := homologyMap K (v - j) p (cap.hom virtualClass)
          DirectSum.of (fun k => ↥(Cohomology K (TopCat.of B) k))
            (b - (v - j)) (poincareDual K b B orientation (v - j) h.2 z)
        else 0 := by
  rfl

end HodgeAtoms
