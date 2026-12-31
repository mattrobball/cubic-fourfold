module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic

public section

namespace HodgeAtoms

/-- Let `S` be a subring of a graded ring which contains the degree zero parts of its elements.
An element of degree zero which is integral over `S` is integral over the subring of elements of
degree zero in `S`. -/
theorem isIntegral_degree_zero {E σ : Type*} [CommRing E] [SetLike σ E] [AddSubmonoidClass σ E]
    (𝒜 : ℤ → σ) [GradedRing 𝒜] (S S₀ : Subring E)
    (hS : ∀ s ∈ S, GradedRing.proj 𝒜 0 s ∈ S) (hS₀ : ∀ s, s ∈ S₀ ↔ s ∈ S ∧ s ∈ 𝒜 0) {x : E}
    (hx : x ∈ 𝒜 0) (h : IsIntegral S x) : IsIntegral S₀ x := by
  obtain ⟨p, hp, h0⟩ := h
  have hmem : ∀ i, GradedRing.proj 𝒜 0 (p.coeff i : E) ∈ S₀ := fun i =>
    (hS₀ _).mpr ⟨hS _ (p.coeff i).2, by rw [GradedRing.proj_apply]; exact SetLike.coe_mem _⟩
  have hpow : ∀ i : ℕ, x ^ i ∈ 𝒜 0 := fun i => by
    have h1 := SetLike.pow_mem_graded (A := 𝒜) i hx
    rwa [smul_zero] at h1
  have hproj : ∀ (c : E) (i : ℕ),
      GradedRing.proj 𝒜 0 (c * x ^ i) = GradedRing.proj 𝒜 0 c * x ^ i := by
    intro c i
    rw [GradedRing.proj_apply, GradedRing.proj_apply]
    have h1 := DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 (i := 0) (a := c) (hpow i)
    rwa [add_zero] at h1
  refine ⟨Polynomial.X ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree,
    Polynomial.C ⟨GradedRing.proj 𝒜 0 (p.coeff i : E), hmem i⟩ * Polynomial.X ^ i,
    Polynomial.monic_X_pow_add ?_, ?_⟩
  · have h1 := Polynomial.degree_sum_fin_lt fun i : Fin p.natDegree =>
      (⟨GradedRing.proj 𝒜 0 (p.coeff i : E), hmem i⟩ : S₀)
    rwa [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C
      (⟨GradedRing.proj 𝒜 0 (p.coeff i : E), hmem i⟩ : S₀) * Polynomial.X ^ i)] at h1
  · have h1 : (x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, (p.coeff i : E) * x ^ i) = 0 := by
      rw [← h0, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree,
        hp.leadingCoeff, map_one, one_mul, add_comm]
      rfl
    have h2 := congrArg (GradedRing.proj 𝒜 0) h1
    rw [map_add, map_sum, map_zero] at h2
    have h3 : GradedRing.proj 𝒜 0 (x ^ p.natDegree) = x ^ p.natDegree := by
      rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_same 𝒜 (hpow _)
    rw [h3] at h2
    rw [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow, ← h2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, hproj]
    rfl

end HodgeAtoms
