module
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Module.End
import TauCeti.Algebra.BigOperators.Finset.Range
public section
open PowerSeries Finset
namespace HodgeAtoms

/-- On classes supported in finitely many nonnegative degrees, a word of
finite cap sums acts by convolution with the corresponding power series. -/
theorem bigJFixed_central_convolution {B K M I : Type*} [CommRing B] [CommRing K]
    [AddCommGroup M] [Module K M] (N : ℕ) (L : ℕ → B →+ M)
    (hz : ∀ j, N ≤ j → ∀ x, L j x = 0)
    (r : I → ℕ) (c : I → PowerSeries B) (D : I → ℕ → Module.End K M)
    (hc : ∀ a i, r a ≤ i → coeff i (c a) = 0)
    (hD : ∀ a i, i < r a → ∀ j x, D a i (L j x) = L (i+j) (coeff i (c a) * x))
    (l : List I) (P : PowerSeries B) :
    (l.map fun a => ∑ i ∈ range (r a), D a i).prod
        (∑ j ∈ range N, L j (coeff j P)) =
      ∑ j ∈ range N, L j (coeff j ((l.map c).prod * P)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_apply_eq_comp,
      ih, mul_assoc]
    let Q := (l.map c).prod * P
    let f := fun p : ℕ × ℕ => L (p.1+p.2) (coeff p.1 (c a) * coeff p.2 Q)
    have h (i j : ℕ) (hij : r a ≤ i ∨ N ≤ j) : f (i,j) = 0 := by
      rcases hij with hi|hj
      · simp [f, hc _ _ hi]
      exact hz (i+j) (by omega) _
    have e (j : ℕ) : L j (coeff j (c a * Q)) = ∑ p ∈ antidiagonal j, f p := by
      rw [coeff_mul, map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      unfold f
      rw [mem_antidiagonal.mp hp]
    rw [LinearMap.sum_apply]
    calc
      _ = ∑ i ∈ range (r a), ∑ j ∈ range N, f (i,j) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => hD a i (mem_range.mp hi) j _
      _ = ∑ j ∈ range (r a + N), L j (coeff j (c a * Q)) := by
        simp only [e]
        exact (TauCeti.sum_range_add_antidiagonal_of_support _ _ f h).symm
      _ = _ := by
        symm
        refine Finset.sum_subset (range_mono (Nat.le_add_left N (r a))) ?_
        intro j _ hj
        exact hz _ (le_of_not_gt (mt mem_range.mpr hj)) _
end HodgeAtoms
