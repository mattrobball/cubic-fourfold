module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import HodgeAtoms.Nodes.«def».concept.poincare_dual_public.poincareDual

@[expose] public noncomputable section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory

namespace HodgeAtoms

local notation "Hβ" K ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) X j : Type))

/-- Cap with the realization of the virtual class on a finite mixed space, push the
result in singular homology, and dualize on the oriented finite base. -/
@[blueprint "virtual_borel_pushforward"]
def virtualBorelPushforward
    (K : Type) [CommRing K] {X : TopCat} {B : Type} [TopologicalSpace B] [T2Space B]
    (b v : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (orientation : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (p : X ⟶ TopCat.of B) (virtualClass : Homology K X v)
    (α : DirectSum ℕ (Hβ K : X)) : DirectSum ℕ (fun j => ↥(Cohomology K (TopCat.of B) j)) := by
  classical
  exact ∑ j ∈ α.support,
    if h : j ≤ v ∧ v - j ≤ b then
      let cap := X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
        j (v - j) v (Nat.add_sub_of_le h.1) (α j)
      let z := homologyMap K (v - j) p (cap.hom virtualClass)
      DirectSum.of (fun k => ↥(Cohomology K (TopCat.of B) k))
        (b - (v - j)) (poincareDual K b B orientation (v - j) h.2 z)
    else 0

end HodgeAtoms
