module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

public section
namespace HodgeAtoms

/-- On the support of the original homogeneous denominator the exponent of
the loop variable determines the monomial, before either evaluation. -/
theorem bigJFixed_denominator (p : MvPolynomial Bool ℂ)
    (hp : p ∈ Submonoid.closure
      {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n}) :
    ∃ (N : ℕ) (s : Finset ℕ) (c : ℕ → ℂ), s.Nonempty ∧ (∀ j ∈ s, j ≤ N) ∧
      (∀ j ∈ s, c j ≠ 0) ∧ p =
        ∑ j ∈ s, MvPolynomial.C (c j) * MvPolynomial.X true ^ (N-j) *
          MvPolynomial.X false ^ j := by
  classical
  have h : p ≠ 0 ∧ ∃ N : ℕ, p.IsHomogeneous N := by
    induction hp using Submonoid.closure_induction with
    | mem _ h => exact h
    | one => exact ⟨one_ne_zero, 0, MvPolynomial.isHomogeneous_one Bool ℂ⟩
    | mul _ _ _ _ h g =>
      obtain ⟨hx, i, hi⟩ := h
      obtain ⟨hy, j, hj⟩ := g
      exact ⟨mul_ne_zero hx hy, i+j, hi.mul hj⟩
  obtain ⟨hne, N, hN⟩ := h
  let e (j : ℕ) : Bool →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun b => if b then N-j else j)
  have deg (m : Bool →₀ ℕ) (hm : m ∈ p.support) : m true + m false = N := by
    have hd : m.degree = N := by
      rw [Finsupp.degree_eq_weight_one]
      exact hN (MvPolynomial.mem_support_iff.mp hm)
    change m.sum (fun _ a => a) = N at hd
    rwa [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_bool] at hd
  have inv (m : Bool →₀ ℕ) (hm : m ∈ p.support) : e (m false) = m := by
    have := deg m hm
    ext b
    cases b <;> simp [e]
    omega
  refine ⟨N, p.support.image (fun m => m false), fun j => p.coeff (e j),
    (MvPolynomial.support_nonempty.mpr hne).image _, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
    exact (deg m hm) ▸ Nat.le_add_left _ _
  · intro j hj
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
    dsimp only
    rw [inv m hm]
    exact MvPolynomial.mem_support_iff.mp hm
  · have hinj : Set.InjOn (fun m : Bool →₀ ℕ => m false) ↑p.support := by
      intro m hm l hl he
      exact (inv m hm).symm.trans ((congrArg e he).trans (inv l hl))
    rw [Finset.sum_image hinj]
    conv_lhs => rw [MvPolynomial.as_sum p]
    refine Finset.sum_congr rfl fun m hm => ?_
    have ha : N - m false = m true := by have := deg m hm; omega
    dsimp only
    rw [inv m hm, ha, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp),
      Fintype.prod_bool, mul_assoc]

end HodgeAtoms
