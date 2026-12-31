module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Defs

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Expansion of the ambient weight expression in a tensor product over the base field into
basis coordinates: `c ⊗ 1 + e o ⊗ x + Σ_t e (r t) ⊗ y t` has the basis coefficient
`e.repr c i` at `i`, an extra `x` at `o`, and an extra `y t` at every `r t`. -/
theorem translatedEulerAmbientWeights {K R V I T : Type*} [Field K] [CommRing R]
    [Algebra K R] [AddCommGroup V] [Module K V] [Fintype I] [DecidableEq I] [Fintype T]
    (e : Module.Basis I K V) (c : V) (o : I) (r : T → I) (x : R) (y : T → R) :
    c ⊗ₜ[K] (1 : R) + e o ⊗ₜ[K] x + (∑ t, e (r t) ⊗ₜ[K] y t) =
      ∑ i, e i ⊗ₜ[K]
        (algebraMap K R (e.repr c i) + (if i = o then x else 0) +
          ∑ t, if i = r t then y t else 0) := by
  have hC : c ⊗ₜ[K] (1 : R) = ∑ i, e i ⊗ₜ[K] algebraMap K R (e.repr c i) := by
    conv_lhs => rw [← e.sum_repr c]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  have hO : e o ⊗ₜ[K] x = ∑ i, e i ⊗ₜ[K] (if i = o then x else 0) := by
    symm
    rw [← Fintype.sum_ite_eq' o (fun i => e i ⊗ₜ[K] x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i = o <;> simp [h, TensorProduct.tmul_zero]
  have hT : (∑ t, e (r t) ⊗ₜ[K] y t) =
      ∑ i, e i ⊗ₜ[K] (∑ t, if i = r t then y t else 0) := by
    symm
    simp only [TensorProduct.tmul_sum]
    calc
      (∑ i, ∑ t, e i ⊗ₜ[K] (if i = r t then y t else 0))
          = ∑ i, ∑ t, (if i = r t then e i ⊗ₜ[K] y t else 0) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
            by_cases h : i = r t <;> simp [h, TensorProduct.tmul_zero]
      _ = ∑ t, ∑ i, (if i = r t then e i ⊗ₜ[K] y t else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ t, e (r t) ⊗ₜ[K] y t := by
            refine Finset.sum_congr rfl fun t _ => ?_
            exact Fintype.sum_ite_eq' (r t) (fun i => e i ⊗ₜ[K] y t)
  have hR :
      (∑ i, e i ⊗ₜ[K]
        (algebraMap K R (e.repr c i) + (if i = o then x else 0) +
          ∑ t, if i = r t then y t else 0)) =
      (∑ i, e i ⊗ₜ[K] algebraMap K R (e.repr c i)) +
        (∑ i, e i ⊗ₜ[K] (if i = o then x else 0)) +
        (∑ i, e i ⊗ₜ[K] (∑ t, if i = r t then y t else 0)) := by
    simp only [TensorProduct.tmul_add, Finset.sum_add_distrib]
  rw [hC, hO, hT, hR]

end HodgeAtoms
