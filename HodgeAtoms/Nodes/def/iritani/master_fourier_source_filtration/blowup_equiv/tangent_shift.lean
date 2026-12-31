module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
public import Mathlib.Data.Finsupp.Antidiagonal

public section

namespace HodgeAtoms

/-- Shifting the positive-loop input by one fixed degree `δD` shifts its tangent coefficient
by the same degree: if the shifted input is the original input precomposed with translation
by `δD`, and vanishes off the range of that translation, then the tangent coefficients agree
after shifting the degree. -/
theorem masterFourierBlowupEquiv_tangent_shift {A H D J I : Type*} [CommRing A] [Algebra ℚ A]
    [AddCommGroup H] [Module A H] [AddCommMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basis : I → H) (basisOdd : I → Bool)
    (δD : D) (hinj : Function.Injective (· + δD))
    (p p' : D → (J →₀ ℕ) → ((I × ℕ) →₀ A))
    (hshift : ∀ (e : D) (m : J →₀ ℕ), p' (e + δD) m = p e m)
    (hzero : ∀ (d : D) (m : J →₀ ℕ), (∀ e, d ≠ e + δD) → p' d m = 0)
    (d : D) (m : J →₀ ℕ) (i : ℤ) :
    fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis basisOdd
        p' (d + δD) m i =
      fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis basisOdd
        p d m i := by
  classical
  by_cases hsq : ∀ j, bulkOdd j = true → m j ≤ 1
  · have hSsub : (Finset.antidiagonal d).image (fun e : D × D => (e.1 + δD, e.2)) ⊆
        Finset.antidiagonal (d + δD) := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_antidiagonal] at he ⊢
      show (e.1 + δD) + e.2 = d + δD
      rw [show (e.1 + δD) + e.2 = (e.1 + e.2) + δD from add_right_comm e.1 δD e.2, he]
    have hFzero : ∀ x ∈ Finset.antidiagonal (d + δD),
        x ∉ (Finset.antidiagonal d).image (fun e : D × D => (e.1 + δD, e.2)) →
        (∑ powers ∈ Finset.antidiagonal m,
          bulkKoszulSign (fun j => if bulkOdd j then 1 else 0)
              (powers.1.toMultiset.sort ++ powers.2.toMultiset.sort).get •
            fundamentalSolutionPolynomialCoefficient pairing bulk bulkOdd correlator basis
              basisOdd (p' x.1 powers.1) x.2 powers.2 i) = 0 := by
      intro x hx hxS
      have hd1 : ∀ e, x.1 ≠ e + δD := by
        intro e he
        apply hxS
        have hsum : e + x.2 = d := hinj (by
          show (e + x.2) + δD = d + δD
          rw [show (e + x.2) + δD = (e + δD) + x.2 from add_right_comm e x.2 δD, ← he]
          exact Finset.mem_antidiagonal.mp hx)
        exact Finset.mem_image.mpr ⟨(e, x.2), Finset.mem_antidiagonal.mpr hsum, by
          dsimp only
          exact Prod.ext he.symm rfl⟩
      refine Finset.sum_eq_zero fun powers _ => ?_
      rw [hzero x.1 powers.1 hd1]
      simp [fundamentalSolutionPolynomialCoefficient]
    have hinjS : ∀ x ∈ Finset.antidiagonal d, ∀ y ∈ Finset.antidiagonal d,
        (fun e : D × D => (e.1 + δD, e.2)) x = (fun e : D × D => (e.1 + δD, e.2)) y → x = y := by
      intro x _ y _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (hinj h1) h2
    rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk bulkOdd correlator basis
        basisOdd p' (d + δD) m i hsq,
      fundamentalSolutionTangentCoefficient_eq_sum pairing bulk bulkOdd correlator basis
        basisOdd p d m i hsq]
    dsimp only
    rw [← Finset.sum_subset hSsub hFzero, Finset.sum_image hinjS]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun powers _ => ?_
    rw [hshift y.1 powers.1]
  · rw [fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree pairing bulk bulkOdd
      correlator basis basisOdd p' (d + δD) m i hsq,
    fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree pairing bulk bulkOdd
      correlator basis basisOdd p d m i hsq]

end HodgeAtoms
