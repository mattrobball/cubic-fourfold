module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.shift_fixed

public section
namespace HodgeAtoms

/-- Restrict a fixed column to a row block and add the two branch corrections
in any ring carrying the Laurent scalars. -/
theorem fixed_embedded_affine_block {J K R : Type} [Fintype J] [Fintype K] [Ring R]
    (ι : J → K) (hi : Function.Injective ι) (U : Matrix K K ℂ) (W : Matrix J J ℂ)
    (hb : ∀ i j, U (ι i) (ι j) = W i j)
    (hz : ∀ i j, j ∉ Set.range ι → U (ι i) j = 0)
    (φ : LaurentSeries ℂ →+* R) (c : K → LaurentSeries ℂ)
    (hc : ∀ i, ∑ j, φ (HahnSeries.C (U i j)) * φ (c j) = φ (c i))
    (a b : J → ℂ) (k : ℤ) (ha : ∀ i, ∑ j, W i j * a j = a i)
    (hd : ∀ i, ∑ j, W i j * b j = b i) :
    let u := fun i => c (ι i) + HahnSeries.single k (a i) - HahnSeries.single 0 (b i)
    ∀ i, ∑ j, φ (HahnSeries.C (W i j)) * φ (u j) = φ (u i) := by
  intro u i
  have hrow : ∑ j, φ (HahnSeries.C (W i j)) * φ (c (ι j)) = φ (c (ι i)) := by
    refine Eq.trans ?_ (hc (ι i))
    refine Fintype.sum_of_injective ι hi _
      (fun j => φ (HahnSeries.C (U (ι i) j)) * φ (c j)) (fun j hj => ?_) (fun j => ?_)
    · rw [hz i j hj, map_zero, map_zero, zero_mul]
    · rw [hb]
  let s (j : J) := HahnSeries.single k (a j) - HahnSeries.single 0 (b j)
  have hs : ∑ j, HahnSeries.C (W i j) * s j = s i := by
    simpa only [s, zero_add] using
      fixed_center_affine_offsets W (fun _ => 0) a b k (by simp) ha hd i
  have hv : ∑ j, φ (HahnSeries.C (W i j)) * φ (s j) = φ (s i) := by
    simpa only [map_sum, map_mul] using congrArg φ hs
  have hu (j : J) : u j = c (ι j) + s j := (add_sub_assoc _ _ _)
  simp only [hu, map_add, mul_add, Finset.sum_add_distrib, hrow, hv]

end HodgeAtoms
