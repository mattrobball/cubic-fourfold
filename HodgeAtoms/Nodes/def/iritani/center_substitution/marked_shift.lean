module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.monomial_shift
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

public section

namespace HodgeAtoms

/-- Sum the marked divisor insertions at a fixed solution index. The scalar part
exponentiates, while lowering the Laurent index truncates the operator part. -/
theorem hasSum_choose_smul_add_single {I V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : (I →₀ ℕ) → ℕ → V) (i₀ : I) (δ c : ℂ) (N : V →ₗ[ℂ] V)
    (hf : ∀ P j, ((P i₀ : ℂ) + 1) • f (P + Finsupp.single i₀ 1) j =
      δ • f P j + if j = 0 then 0 else N (f P (j - 1)))
    (P : I →₀ ℕ) (J M : ℕ) (hM : J < M) (coord : V →ₗ[ℂ] ℂ) :
    HasSum (fun n : ℕ => coord (c ^ n •
      ((((P i₀ + n).choose n : ℕ) : ℂ) • f (P + Finsupp.single i₀ n) J)))
      (Complex.exp (c * δ) * ∑ j ∈ Finset.range M,
        (c ^ j / (j.factorial : ℂ)) * coord (if j ≤ J then (N ^ j) (f P (J - j)) else 0)) := by
  let g : ℕ → ℂ := fun j => (c ^ j / (j.factorial : ℂ)) *
    coord (if j ≤ J then (N ^ j) (f P (J - j)) else 0)
  have hg : HasSum g (∑ j ∈ Finset.range M, g j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [g, ite_eq_right (show ¬ j ≤ J by omega), map_zero, mul_zero]
  have he : HasSum (fun i : ℕ => (c * δ) ^ i / (i.factorial : ℂ)) (Complex.exp (c * δ)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hp := he.mul hg (summable_mul_of_summable_norm he.summable.norm hg.summable.norm)
  refine hp.sum_antidiagonal.congr_fun fun n => ?_
  rw [choose_smul_add_single f i₀ δ N hf P n J, map_smul, smul_eq_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p h => ?_
  have hn : p.1 + p.2 = n := Finset.mem_antidiagonal.mp h
  dsimp only [g]
  rw [map_smul, smul_eq_mul, ← hn, pow_add, mul_pow, div_eq_mul_inv, div_eq_mul_inv]
  ring

end HodgeAtoms
