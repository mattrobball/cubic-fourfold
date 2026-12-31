module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.word_extension
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public section

namespace HodgeAtoms.FormalRuling
open Finsupp
open scoped Classical

/-- An open quotient sees a completed column sum as the evaluation on any
finitely supported lift of the reduced input coefficients. -/
theorem completedLoop_mod {I R : Type} [Ring R] [TopologicalSpace R] [ContinuousSub R]
    (J : Ideal R) [J.IsTwoSided] (ho : IsOpen (J : Set R))
    (v : ℕ ×ₗ I → R) (x : ℕ × I →₀ R)
    (hx : ∀ i : ℕ × I, Ideal.Quotient.mk J (v (toLex i)) = Ideal.Quotient.mk J (x i))
    (L : (ℕ × I →₀ R) →ₗ[R] R) (C : ℕ ×ₗ I → R)
    (hL : ∀ k a, L (single (k,a) 1) = C (toLex (k,a)))
    {y : R} (hy : HasSum (fun i => v i * C i) y) :
    Ideal.Quotient.mk J y = Ideal.Quotient.mk J (L x) := by
  classical
  have hsum : (∑ i ∈ x.support, single i (x i)) = x := Finsupp.sum_single x
  rw [hasSum_mod_open hy J ho (x.support.image toLex) ?_, Finset.sum_image toLex.injective.injOn]
  · conv_rhs => rw [← hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨k,a⟩ := i
    rw [← Finsupp.smul_single_one (k,a) (x (k,a)), map_smul, smul_eq_mul, hL,
      map_mul, map_mul, hx]
  · intro i hi
    have hz : x (ofLex i) = 0 := Finsupp.notMem_support_iff.mp fun h =>
      hi (Finset.mem_image.mpr ⟨_, h, toLex_ofLex i⟩)
    have he := hx (ofLex i)
    rw [toLex_ofLex, hz, map_zero] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul, he, zero_mul])

end HodgeAtoms.FormalRuling
