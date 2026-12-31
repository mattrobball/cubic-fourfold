module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectTensorChernClasses
public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.BabyCaseTensor
public import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.ChernCharacterVectorBundle
import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.ChernCharacterMultiplicative

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- **The Chern character of a derived tensor product, capped**:
the degree-`p` Chern character component of `E ⊗^L F` capped at degree `p` is the sum over
`i + j = p` of the product of the cap products of the Chern character components of `E` and `F`. -/
theorem projectionTensorCap (C : ChowSituation.{u}) {X : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] {E F : DerivedCategory X.Modules}
    (hE : HasDefinedChernClasses E) (hF : HasDefinedChernClasses F) (p : ℕ) :
    rationalChowCap C (gysinSystemOfInvertible C) sX p
      (perfectChernCharacterComponent C sX (hasDefinedChernClasses_derivedTensor hE hF) p) =
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p,
      rationalChowCap C (gysinSystemOfInvertible C) sX q.1
        (perfectChernCharacterComponent C sX hE q.1) *
      rationalChowCap C (gysinSystemOfInvertible C) sX q.2
        (perfectChernCharacterComponent C sX hF q.2) := by
  simp only [perfectChernCharacterComponent]
  rw [perfectPowerSumComponent_derivedTensor C sX hE hF p, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨i, j⟩ := q
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  dsimp only at hq ⊢
  have hij : i ≤ p := by omega
  have hfact : (p.choose i : ℚ) * (i.factorial : ℚ) * (j.factorial : ℚ)
      = (p.factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial hij
    rw [show p - i = j by omega] at h
    exact_mod_cast h
  have hscalar : (p.choose i : ℚ) * ((p.factorial : ℚ)⁻¹)
      = ((i.factorial : ℚ)⁻¹) * ((j.factorial : ℚ)⁻¹) := by
    have hp0 : (p.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
    have hi0 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have hj0 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    field_simp
    linear_combination hfact
  have hterm : ((p.factorial : ℚ)⁻¹) ⊗ₜ[ℤ]
        (((p.choose i : TotalChowClass C sX) *
          (perfectPowerSum C sX hE i * perfectPowerSum C sX hF j)) p)
      = (((i.factorial : ℚ)⁻¹) * ((j.factorial : ℚ)⁻¹)) ⊗ₜ[ℤ]
          ((perfectPowerSum C sX hE i * perfectPowerSum C sX hF j) p) := by
    have e1 : (((p.choose i : TotalChowClass C sX) *
          (perfectPowerSum C sX hE i * perfectPowerSum C sX hF j)) p)
        = (((p.choose i : ℤ) • (perfectPowerSum C sX hE i *
            perfectPowerSum C sX hF j)) p) := by
      rw [zsmul_eq_mul, Int.cast_natCast]
    rw [e1, TotalChowClass.zsmul_apply, TensorProduct.tmul_smul]
    simp only [TensorProduct.smul_tmul', zsmul_eq_mul, Int.cast_natCast, hscalar]
  rw [hterm,
    rationalChowCap_tmul_mul_apply C sX (perfectPowerSum C sX hE i)
      (perfectPowerSum C sX hF j) ((i.factorial : ℚ)⁻¹) ((j.factorial : ℚ)⁻¹) p]
  have hsub : p - j = i := by omega
  refine (Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)) ?_).trans ?_
  · intro k _hk hkj
    have hzero : perfectPowerSum C sX hF j k = 0 :=
      isHomogeneous_perfectPowerSum C sX hF j k hkj
    rw [hzero, TensorProduct.tmul_zero, map_zero, mul_zero]
  · rw [hsub]
    simp only [perfectPowerSumComponent]

end HodgeAtoms.SchemeGRR
