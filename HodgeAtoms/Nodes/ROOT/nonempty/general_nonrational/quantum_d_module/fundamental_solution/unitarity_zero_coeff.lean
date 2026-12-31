module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Order.Antidiag.Prod

public section

open scoped BigOperators

namespace HodgeAtoms

/-- At z-power `0` the signed antidiagonal sum of fundamental-solution coefficients is the
pairing of the two input classes on the identity curve class and bulk monomial, and zero
otherwise: the only surviving antidiagonal terms are the zero ones, each fundamental-solution
factor is its input class, the empty-word Koszul sign is `1`, and the basis expansion
`∑ t, (b.repr x t) • b t = x` recovers the pairing. -/
theorem unitarityZeroCoeff
    {A H D I J : Type*} [CommRing A] [Algebra ℚ A]
    [AddCommGroup H] [Module A H]
    [Fintype I] [LinearOrder I] [DecidableEq I]
    [LinearOrder J] [DecidableEq J]
    [AddCommMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D]
    (pairing : H ≃ₗ[A] Module.Dual A H)
    (basis : Module.Basis I A H) (insertion : J → H)
    (odd : J → Bool) (deg : I → ℕ)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (hAnti0 : Finset.antidiagonal (0 : D) = {(0, 0)})
    (a b : I) (aOdd bOdd : Bool) (d : D) (m : J →₀ ℕ) :
    (∑ p ∈ Finset.antidiagonal d,
     ∑ q ∈ Finset.antidiagonal m,
     ∑ j₁ ∈ Finset.range (0 + 1),
       let c₁ := genusZeroFundamentalSolution pairing insertion odd correlator
         (basis a) aOdd p.1 q.1 j₁
       let c₂ := genusZeroFundamentalSolution pairing insertion odd correlator
         (basis b) bOdd p.2 q.2 (0 - j₁)
       let word := q.1.toMultiset.sort ++ q.2.toMultiset.sort
       let mulSign : ℤ := bulkKoszulSign (fun i => if odd i then 1 else 0) word.get
       let oddCount₂ := q.2.toMultiset.toList.countP odd
       (-1 : A) ^ j₁ * (mulSign : A) *
         ∑ t : I, (basis.repr c₁ t) *
           (-1 : A) ^ ((deg t % 2) * oddCount₂) *
           pairing (basis t) c₂) =
      if d = 0 ∧ m = 0 then pairing (basis a) (basis b) else 0 := by
  have hG0 := fun (x : H) (p : Bool) (dd : D) (mm : J →₀ ℕ) =>
    genusZeroFundamentalSolution_zero pairing insertion odd correlator x p dd mm
  have hM : Finset.antidiagonal (0 : J →₀ ℕ) = {(0, 0)} := Finsupp.antidiagonal_zero
  have hsum_eq : ∀ (x : H),
      (∑ t : I, (basis.repr x t) * pairing (basis t) (basis b)) = pairing x (basis b) := by
    intro x
    have hpair : pairing x = ∑ t : I, (basis.repr x t) • pairing (basis t) := by
      conv_lhs => rw [← Module.Basis.sum_repr basis x]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun t _ => by rw [map_smul])
    conv_rhs => rw [hpair]
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro t _
    rw [LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.range_one]
  simp only [Finset.sum_singleton]
  by_cases hd : d = 0
  · by_cases hm : m = 0
    · subst hd
      subst hm
      rw [hAnti0, hM]
      simp only [Finset.sum_singleton]
      rw [hG0 (basis a) aOdd 0 0, hG0 (basis b) bOdd 0 0]
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
      have hword : ((0 : J →₀ ℕ).toMultiset.sort ++ (0 : J →₀ ℕ).toMultiset.sort) = [] := by
        simp
      have hsign : bulkKoszulSign (fun i => if odd i then 1 else 0)
          ((0 : J →₀ ℕ).toMultiset.sort ++ (0 : J →₀ ℕ).toMultiset.sort).get = 1 := by
        rw [hword]
        exact bulkKoszulSign_empty _ _
      have hodd : (0 : J →₀ ℕ).toMultiset.toList.countP odd = 0 := by simp
      rw [hsign, hodd]
      simp only [Int.cast_one, pow_zero, one_mul, Nat.mul_zero, mul_one]
      exact hsum_eq (basis a)
    · rw [ite_eq_right (by simp [hm])]
      apply Finset.sum_eq_zero
      intro p hp
      apply Finset.sum_eq_zero
      intro q hq
      have hq0 : q ≠ 0 := by
        rintro rfl
        apply hm
        simpa using (Finset.mem_antidiagonal.mp hq).symm
      have hq' : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
        by_contra h
        push Not at h
        exact hq0 (by rw [Prod.ext_iff]; exact h)
      rcases hq' with h | h
      · rw [hG0 (basis a) aOdd p.1 q.1, ite_eq_right (by simp [h])]
        simp
      · rw [hG0 (basis b) bOdd p.2 q.2, ite_eq_right (by simp [h])]
        simp
  · rw [ite_eq_right (by simp [hd])]
    apply Finset.sum_eq_zero
    intro p hp
    have hp0 : p ≠ 0 := by
      rintro rfl
      apply hd
      simpa using (Finset.mem_antidiagonal.mp hp).symm
    have hp' : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hp0 (by rw [Prod.ext_iff]; exact h)
    apply Finset.sum_eq_zero
    intro q hq
    rcases hp' with h | h
    · rw [hG0 (basis a) aOdd p.1 q.1, ite_eq_right (by simp [h])]
      simp
    · rw [hG0 (basis b) bOdd p.2 q.2, ite_eq_right (by simp [h])]
      simp

end HodgeAtoms
