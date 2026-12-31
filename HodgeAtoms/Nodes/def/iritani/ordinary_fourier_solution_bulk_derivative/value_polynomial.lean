module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Basis.Basic

public section

namespace HodgeAtoms

/-- Families of coordinates which vanish in all large degrees are the coordinates of the
coefficients of polynomials. -/
theorem exists_polynomial_of_coordinates {S I H : Type*} [Fintype I] [Ring H] [Module ℂ H]
    (b : Module.Basis I ℂ H) (W : ℕ → I → S → ℂ)
    (hW : ∀ s, ∃ M, ∀ k, M ≤ k → ∀ o, W k o s = 0) :
    ∃ v : S → Polynomial H, ∀ s k o, b.repr ((v s).coeff k) o = W k o s := by
  classical
  choose M hM using hW
  refine ⟨fun s => ∑ k ∈ Finset.range (M s), Polynomial.monomial k (∑ o, W k o s • b o),
    fun s k o => ?_⟩
  have h1 : (∑ k ∈ Finset.range (M s), Polynomial.monomial k (∑ o, W k o s • b o)).coeff k =
      if k < M s then ∑ o, W k o s • b o else 0 := by
    have h2 : ∀ n, (Polynomial.lcoeff H k) (Polynomial.monomial n (∑ o, W n o s • b o)) =
        if n = k then ∑ o, W n o s • b o else 0 := fun n => by
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
    refine (map_sum (Polynomial.lcoeff H k) _ _).trans
      ((Finset.sum_congr rfl fun n _ => h2 n).trans ?_)
    rw [Finset.sum_ite_eq' (Finset.range (M s)) k]
    simp only [Finset.mem_range]
  rw [h1]
  by_cases hk : k < M s
  · rw [if_pos hk, b.repr_sum_self]
  · rw [if_neg hk, map_zero, Finsupp.zero_apply, hM s k (not_lt.mp hk) o]

/-- An element of a direct sum with a nonzero component has a nonzero coordinate at a homogeneous
basis element of that degree. -/
theorem exists_repr_ne_zero_of_component {V : ℕ → Type*} [∀ n, AddCommGroup (V n)]
    [∀ n, Module ℂ (V n)] {I : Type*} [Fintype I]
    (b : Module.Basis I ℂ (DirectSum ℕ V)) (deg : I → ℕ)
    (hb : ∀ t, ∃ c, b t = DirectSum.of V (deg t) c) (x : DirectSum ℕ V) (n : ℕ) (hx : x n ≠ 0) :
    ∃ o, deg o = n ∧ b.repr x o ≠ 0 := by
  classical
  by_contra h
  push Not at h
  refine hx ?_
  rw [← b.sum_repr x, DirectSum.sum_apply]
  refine Finset.sum_eq_zero fun o _ => ?_
  obtain ⟨c, hc⟩ := hb o
  by_cases ho : deg o = n
  · rw [h o ho, zero_smul, DirectSum.zero_apply]
  · rw [DirectSum.smul_apply, hc, DirectSum.of_eq_of_ne _ _ _ (fun h => ho h.symm), smul_zero]

end HodgeAtoms
