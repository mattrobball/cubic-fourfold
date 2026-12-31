module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Quotients of homogeneous elements

If the product of an element with a homogeneous element that is not a zero divisor is homogeneous,
then the element is homogeneous.
-/

public section

namespace HodgeAtoms

/-- In a graded ring, if `a * m` is homogeneous of degree `d + e`, and `m` is homogeneous of degree
`e` and not a zero divisor, then `a` is homogeneous of degree `d`. -/
theorem mem_graded_of_mul_mem {ι A₀ A : Type*} [AddGroup ι] [DecidableEq ι] [CommRing A₀]
    [CommRing A] [Algebra A₀ A] (𝒜 : ι → Submodule A₀ A) [GradedRing 𝒜] {d e : ι} {a m : A}
    (hm : m ∈ 𝒜 e) (hm₀ : ∀ y, y * m = 0 → y = 0) (h : a * m ∈ 𝒜 (d + e)) : a ∈ 𝒜 d := by
  classical
  have hne : ∀ i, i ≠ d → (DirectSum.decompose 𝒜 a i : A) = 0 := by
    intro i hi
    have h1 := DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 (i := i) (a := a) hm
    rw [DirectSum.decompose_of_mem_ne 𝒜 h fun h2 => hi (add_right_cancel h2).symm] at h1
    exact hm₀ _ h1.symm
  have h2 : (DirectSum.decompose 𝒜 a d : A) = a := by
    conv_rhs => rw [← DirectSum.sum_support_decompose 𝒜 a]
    refine (Finset.sum_eq_single d (fun i _ hi => hne i hi) fun hd => ?_).symm
    rw [DFinsupp.notMem_support_iff.mp hd]
    rfl
  exact h2 ▸ (DirectSum.decompose 𝒜 a d).2

end HodgeAtoms
