module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
public import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

public noncomputable section

namespace HodgeAtoms

universe u

/-- For each contributing bulk splitting, membership of the fundamental solution
columns in a shift-stable subgroup implies membership of the tangent series. -/
theorem fundamentalSolutionTangentCoefficient_mem_of_shift {A H : Type*} {D J I : Type u}
    [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basis : I → H) (basisOdd : I → Bool)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A)) (d : D) (m : J →₀ ℕ)
    (S : AddSubgroup (ℤ → H))
    (hs : ∀ (a : ℤ → H) (c : A) (n : ℕ), a ∈ S → (fun i => c • a (i - n)) ∈ S)
    (hM : ∀ e m' j, m' ≤ m →
      (fun i : ℤ => if i ≤ 0 then genusZeroFundamentalSolution pairing bulk bulkOdd
        correlator (basis j) (basisOdd j) e m' (-i).toNat else 0) ∈ S) :
    fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis basisOdd p d m ∈ S := by
  classical
  have sum_mem {ι : Type u} (s : Finset ι) (f : ι → ℤ → H)
      (hf : ∀ j ∈ s, f j ∈ S) : (fun i => ∑ j ∈ s, f j i) ∈ S := by
    simpa only [← Finset.sum_apply] using (S.sum_mem hf)
  by_cases ho : ∀ j, bulkOdd j = true → m j ≤ 1
  · have poly (u : (I × ℕ) →₀ A) (e : D) (m' : J →₀ ℕ) (hle : m' ≤ m) :
        fundamentalSolutionPolynomialCoefficient pairing bulk bulkOdd correlator
          basis basisOdd u e m' ∈ S := by
      unfold fundamentalSolutionPolynomialCoefficient Finsupp.sum
      refine sum_mem u.support (fun (t : I × ℕ) i => if i ≤ (t.2 : ℤ) then u t •
        genusZeroFundamentalSolution pairing bulk bulkOdd correlator (basis t.1)
          (basisOdd t.1) e m' ((t.2 : ℤ) - i).toNat else 0) ?_
      intro t _
      have h := hs _ (u t) t.2 (hM e m' t.1 hle)
      simpa only [sub_nonpos, neg_sub, smul_ite, smul_zero] using h
    let sign (w : (J →₀ ℕ) × (J →₀ ℕ)) :=
      bulkKoszulSign (fun j => if bulkOdd j then 1 else 0)
        ((w.1.toMultiset.sort ++ w.2.toMultiset.sort).get)
    let term (b : D × D) (w : (J →₀ ℕ) × (J →₀ ℕ)) :=
      fundamentalSolutionPolynomialCoefficient pairing bulk bulkOdd correlator
        basis basisOdd (p b.1 w.1) b.2 w.2
    have he : fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator
        basis basisOdd p d m =
        fun i => ∑ b ∈ Finset.antidiagonal d, ∑ w ∈ Finset.antidiagonal m,
          sign w • term b w i := funext fun i =>
      fundamentalSolutionTangentCoefficient_eq_sum pairing bulk bulkOdd correlator
        basis basisOdd p d m i ho
    rw [he]
    refine sum_mem (Finset.antidiagonal d)
      (fun (b : D × D) i => ∑ w ∈ Finset.antidiagonal m, sign w • term b w i) ?_
    intro b _
    refine sum_mem (Finset.antidiagonal m) (fun w => sign w • term b w) ?_
    intro w hw
    apply S.zsmul_mem
    apply poly
    rw [← Finset.mem_antidiagonal.mp hw]
    exact le_add_self
  · have he : fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator
        basis basisOdd p d m = 0 := funext fun i =>
      fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree pairing bulk bulkOdd
        correlator basis basisOdd p d m i ho
    rw [he]
    exact S.zero_mem

end HodgeAtoms
