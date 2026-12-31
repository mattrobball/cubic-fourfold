module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward

public section

open AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Cap, pushforward and Poincaré duality send insertion degree `j` to degree `b + j - v`. -/
@[blueprint "virtual_borel_pushforward_degree"]
theorem virtualBorelPushforward_component_eq_zero
    (K : Type) [CommRing K] {X : TopCat} {B : Type} [TopologicalSpace B] [T2Space B]
    (b v : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (orientation : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (p : X ⟶ TopCat.of B) (z : Homology K X v)
    (α : DirectSum ℕ (fun j => ↥(TopCat.singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) X j)))
    (q : ℕ) (hq : ∀ j, α j ≠ 0 → (q : ℤ) ≠ (b : ℤ) + j - v) :
    virtualBorelPushforward K b v orientation p z α q = 0 := by
  classical
  rw [virtualBorelPushforward, DirectSum.sum_apply]
  refine Finset.sum_eq_zero ?_
  intro j hj
  split
  · rename_i h
    exact DirectSum.of_eq_of_ne _ _ _ (by
      intro he
      exact hq j (DFinsupp.mem_support_iff.mp hj) (by omega))
  · rfl

end HodgeAtoms
