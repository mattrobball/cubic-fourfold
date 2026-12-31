module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.poincare_dual_public.poincareDual.api
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.api

public section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open scoped Classical

namespace HodgeAtoms

local notation "Hβ(" K ":" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) X j : Type))

/-- The Poincaré dual is additive in the homology class. -/
theorem poincareDual_add (R : Type) [CommRing R] (n : ℕ) (M : Type) [TopologicalSpace M]
    [T2Space M] [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n) (k : ℕ) (hk : k ≤ n)
    (x y : Homology R (TopCat.of M) k) :
    poincareDual R n M o k hk (x + y) =
      poincareDual R n M o k hk x + poincareDual R n M o k hk y := by
  apply ExistsUnique.unique (poincareDualExistsUnique R n M o k hk (x + y))
  · exact poincareDual_spec R n M o k hk (x + y)
  · rw [map_add, LinearMap.add_apply, poincareDual_spec, poincareDual_spec]

/-- The Poincaré dual of zero is zero. -/
theorem poincareDual_zero (R : Type) [CommRing R] (n : ℕ) (M : Type) [TopologicalSpace M]
    [T2Space M] [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n) (k : ℕ) (hk : k ≤ n) :
    poincareDual R n M o k hk (0 : Homology R (TopCat.of M) k) = 0 := by
  apply ExistsUnique.unique (poincareDualExistsUnique R n M o k hk 0)
  · exact poincareDual_spec R n M o k hk 0
  · rw [map_zero, LinearMap.zero_apply]

open scoped Classical in
/-- The finite-stage virtual pushforward is additive in the cohomology class. -/
theorem virtualBorelPushforward_add
    (K : Type) [CommRing K] {X : TopCat} {B : Type} [TopologicalSpace B] [T2Space B]
    (b v : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (orientation : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (p : X ⟶ TopCat.of B) (virtualClass : Homology K X v)
    (α β : DirectSum ℕ (Hβ(K : X))) :
    virtualBorelPushforward K b v orientation p virtualClass (α + β) =
      virtualBorelPushforward K b v orientation p virtualClass α +
      virtualBorelPushforward K b v orientation p virtualClass β := by
  classical
  have hterm : ∀ j (x y : Hβ(K : X) j),
      (if h : j ≤ v ∧ v - j ≤ b then
        let cap := X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
          j (v - j) v (Nat.add_sub_of_le h.1) (x + y)
        let z := homologyMap K (v - j) p (cap.hom virtualClass)
        DirectSum.of (fun k => ↥(Cohomology K (TopCat.of B) k))
          (b - (v - j)) (poincareDual K b B orientation (v - j) h.2 z)
      else 0) =
      (if h : j ≤ v ∧ v - j ≤ b then
        let cap := X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
          j (v - j) v (Nat.add_sub_of_le h.1) x
        let z := homologyMap K (v - j) p (cap.hom virtualClass)
        DirectSum.of (fun k => ↥(Cohomology K (TopCat.of B) k))
          (b - (v - j)) (poincareDual K b B orientation (v - j) h.2 z)
      else 0) +
      (if h : j ≤ v ∧ v - j ≤ b then
        let cap := X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
          j (v - j) v (Nat.add_sub_of_le h.1) y
        let z := homologyMap K (v - j) p (cap.hom virtualClass)
        DirectSum.of (fun k => ↥(Cohomology K (TopCat.of B) k))
          (b - (v - j)) (poincareDual K b B orientation (v - j) h.2 z)
      else 0) := by
    intro j x y
    by_cases h : j ≤ v ∧ v - j ≤ b
    · rw [dif_pos h, dif_pos h, dif_pos h]
      dsimp only
      rw [map_add]
      rw [ModuleCat.hom_add, LinearMap.add_apply]
      rw [map_add]
      rw [poincareDual_add]
      rw [map_add]
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  have hzero : ∀ j, (if h : j ≤ v ∧ v - j ≤ b then
        let cap := X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
          j (v - j) v (Nat.add_sub_of_le h.1) (0 : Hβ(K : X) j)
        let z := homologyMap K (v - j) p (cap.hom virtualClass)
        DirectSum.of (fun k => ↥(Cohomology K (TopCat.of B) k))
          (b - (v - j)) (poincareDual K b B orientation (v - j) h.2 z)
      else 0) = 0 := by
    intro j
    by_cases h : j ≤ v ∧ v - j ≤ b
    · rw [dif_pos h]
      dsimp only
      rw [map_zero, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, poincareDual_zero, map_zero]
    · rw [dif_neg h]
  rw [virtualBorelPushforward_apply, virtualBorelPushforward_apply, virtualBorelPushforward_apply]
  have hL : (∑ j ∈ (α + β).support,
      (if h : j ≤ v ∧ v - j ≤ b then
        let cap := X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
          j (v - j) v (Nat.add_sub_of_le h.1) ((α + β) j)
        let z := homologyMap K (v - j) p (cap.hom virtualClass)
        DirectSum.of (fun k => ↥(Cohomology K (TopCat.of B) k))
          (b - (v - j)) (poincareDual K b B orientation (v - j) h.2 z)
      else 0)) =
      ∑ j ∈ (α.support ∪ β.support),
      (if h : j ≤ v ∧ v - j ≤ b then
        let cap := X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
          j (v - j) v (Nat.add_sub_of_le h.1) ((α + β) j)
        let z := homologyMap K (v - j) p (cap.hom virtualClass)
        DirectSum.of (fun k => ↥(Cohomology K (TopCat.of B) k))
          (b - (v - j)) (poincareDual K b B orientation (v - j) h.2 z)
      else 0) := by
    refine Finset.sum_subset DFinsupp.support_add ?_
    intro j _ hj
    have hz : (α + β) j = 0 := by
      by_contra hh
      exact hj (DFinsupp.mem_support_iff.mpr hh)
    rw [hz]
    exact hzero j
  have hA : (∑ j ∈ α.support,
      (if h : j ≤ v ∧ v - j ≤ b then
        let cap := X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
          j (v - j) v (Nat.add_sub_of_le h.1) (α j)
        let z := homologyMap K (v - j) p (cap.hom virtualClass)
        DirectSum.of (fun k => ↥(Cohomology K (TopCat.of B) k))
          (b - (v - j)) (poincareDual K b B orientation (v - j) h.2 z)
      else 0)) =
      ∑ j ∈ (α.support ∪ β.support),
      (if h : j ≤ v ∧ v - j ≤ b then
        let cap := X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
          j (v - j) v (Nat.add_sub_of_le h.1) (α j)
        let z := homologyMap K (v - j) p (cap.hom virtualClass)
        DirectSum.of (fun k => ↥(Cohomology K (TopCat.of B) k))
          (b - (v - j)) (poincareDual K b B orientation (v - j) h.2 z)
      else 0) := by
    refine Finset.sum_subset (Finset.subset_union_left) ?_
    intro j _ hj
    have hz : α j = 0 := by
      by_contra hh
      exact hj (DFinsupp.mem_support_iff.mpr hh)
    rw [hz]
    exact hzero j
  have hB : (∑ j ∈ β.support,
      (if h : j ≤ v ∧ v - j ≤ b then
        let cap := X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
          j (v - j) v (Nat.add_sub_of_le h.1) (β j)
        let z := homologyMap K (v - j) p (cap.hom virtualClass)
        DirectSum.of (fun k => ↥(Cohomology K (TopCat.of B) k))
          (b - (v - j)) (poincareDual K b B orientation (v - j) h.2 z)
      else 0)) =
      ∑ j ∈ (α.support ∪ β.support),
      (if h : j ≤ v ∧ v - j ≤ b then
        let cap := X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
          j (v - j) v (Nat.add_sub_of_le h.1) (β j)
        let z := homologyMap K (v - j) p (cap.hom virtualClass)
        DirectSum.of (fun k => ↥(Cohomology K (TopCat.of B) k))
          (b - (v - j)) (poincareDual K b B orientation (v - j) h.2 z)
      else 0) := by
    refine Finset.sum_subset (Finset.subset_union_right) ?_
    intro j _ hj
    have hz : β j = 0 := by
      by_contra hh
      exact hj (DFinsupp.mem_support_iff.mpr hh)
    rw [hz]
    exact hzero j
  rw [hL, hA, hB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact hterm j (α j) (β j)

end HodgeAtoms
