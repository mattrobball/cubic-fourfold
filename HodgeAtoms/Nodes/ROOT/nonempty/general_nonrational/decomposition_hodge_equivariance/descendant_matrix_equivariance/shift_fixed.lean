module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication

public section

namespace HodgeAtoms

/-- Adding the shifted unit and subtracting the branch divisor preserve
fixedness of the center parameter offsets. -/
theorem fixed_center_affine_offsets
    {J : Type} [Fintype J] (W : Matrix J J ℂ)
    (c : J → LaurentSeries ℂ) (a b : J → ℂ) (k : ℤ)
    (hc : ∀ i, ∑ j, HahnSeries.C (W i j) * c j = c i)
    (ha : ∀ i, ∑ j, W i j * a j = a i)
    (hb : ∀ i, ∑ j, W i j * b j = b i) :
    let u := fun i => c i + HahnSeries.single k (a i) - HahnSeries.single 0 (b i)
    ∀ i, ∑ j, HahnSeries.C (W i j) * u j = u i := by
  intro u i
  have hs (d : J → ℂ) (l : ℤ) (hd : ∑ j, W i j * d j = d i) :
      (∑ j, HahnSeries.C (W i j) * HahnSeries.single l (d j)) =
        HahnSeries.single l (d i) := by
    apply HahnSeries.ext
    funext r
    simp only [HahnSeries.coeff_sum, HahnSeries.C_apply, HahnSeries.coeff_single_mul,
      sub_zero, HahnSeries.coeff_single]
    by_cases h : r = l <;> simp [h, hd]
  simp only [u, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hc i, hs a k (ha i), hs b 0 (hb i)]

end HodgeAtoms
