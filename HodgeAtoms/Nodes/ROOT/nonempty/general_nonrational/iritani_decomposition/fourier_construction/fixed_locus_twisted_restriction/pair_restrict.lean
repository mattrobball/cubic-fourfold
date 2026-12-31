module

public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.Algebra.Bilinear

public section

namespace HodgeAtoms

local notation "Λ" => Polynomial ℂ

variable {M H : Type*} [Ring M] [Module Λ M] [Ring H] [Algebra ℂ H]

/-- Apply a complex covector coefficientwise after restriction to the fixed locus. -/
theorem bigJFixed_pair_restrict (res : M →+ Polynomial H)
    (hr : ∀ (p : Λ) (x : M), res (p • x) = p.map (algebraMap ℂ H) * res x)
    (f : H →ₗ[ℂ] ℂ) :
    ∃ L : Module.Dual Λ M, ∀ x n, (L x).coeff n = f ((res x).coeff n) := by
  let g (x : M) := (res x).sum fun n a => Polynomial.monomial n (f a)
  have hg (x : M) (n : ℕ) : (g x).coeff n = f ((res x).coeff n) := by
    unfold g
    rw [Polynomial.coeff_sum, Polynomial.sum_def, Finset.sum_eq_single n]
    · simp
    · intro i _ hi
      simp [Polynomial.coeff_monomial, Ne.symm hi]
    · intro hn
      simp [Polynomial.notMem_support_iff.mp hn]
  refine ⟨⟨⟨g, ?_⟩, ?_⟩, hg⟩
  · intro x y
    apply Polynomial.ext
    intro n
    simp only [Polynomial.coeff_add, hg, map_add]
  · intro p x
    change g (p • x) = p * g x
    apply Polynomial.ext
    intro n
    rw [hg, hr, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul, hg]

/-- An adjoint of restriction vanishes on any second component separated from the
first by an ambient class restricting there to a power of the character. -/
theorem bigJFixed_disjoint {G : Type*} [Ring G]
    (P : M ≃ₗ[Λ] Module.Dual Λ M) (hm : ∀ a b : M, P a b = P (a*b) 1)
    (res : M →+* Polynomial H) (other : M →+* Polynomial G)
    (f : H →ₗ[ℂ] ℂ) (K : M)
    (hK : ∀ x n, (P K x).coeff n = f ((res x).coeff n))
    (u : M) (n : ℕ) (hu : res u = 0) (hv : other u = Polynomial.X ^ n) :
    other K = 0 := by
  have hk : K * u = 0 := by
    apply P.injective
    rw [map_zero]
    apply LinearMap.ext
    intro x
    rw [hm, mul_assoc, ← hm K]
    apply Polynomial.ext
    intro l
    simp [hK, map_mul, hu]
  have he := congrArg other hk
  rw [map_mul, hv, map_zero] at he
  apply Polynomial.ext
  intro l
  rw [← Polynomial.coeff_mul_X_pow (other K) n l, he]
  simp

/-- Test the adjoint on lifts of Euler multiples. The shifted trace on the lift
recovers every coefficient by ordinary nondegeneracy, without inverting the character. -/
theorem bigJFixed_self_intersection
    (P : M ≃ₗ[Λ] Module.Dual Λ M) (res : M →+* Polynomial H)
    (J : H →ₗ[ℂ] ℂ) (hJ : ∀ a b : H, (∀ y, J (a*y) = J (b*y)) → a = b)
    (e : Polynomial H) (v : H) (K : M)
    (hK : ∀ x n, (P K x).coeff n = J (v * (res x).coeff n))
    (ht : ∀ y : H, ∃ (u : M) (t : ℕ),
      res u = e * Polynomial.C y * Polynomial.X ^ t ∧
      ∀ (a : M) (n : ℕ), (P a u).coeff (n+t) = J ((res a).coeff n * y)) :
    res K = Polynomial.C v * e := by
  apply Polynomial.ext
  intro n
  apply hJ
  intro y
  obtain ⟨u, t, hu, ht'⟩ := ht y
  rw [← ht' K n, hK, hu, Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_C,
    Polynomial.coeff_C_mul, mul_assoc]

end HodgeAtoms
