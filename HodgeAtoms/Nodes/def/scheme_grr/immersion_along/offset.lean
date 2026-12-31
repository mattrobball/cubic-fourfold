module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ

public noncomputable section
namespace HodgeAtoms.SchemeGRR

/-- Convolution with a sequence shifted by r and extended by zero is the shift of the convolution. -/
theorem sumAntidiagonalOffset {M : Type*} [AddCommGroup M] [Module ℚ M]
    (r p : ℕ) (c : ℕ → Module.End ℚ M) (x y : ℕ → M)
    (h : ∀ j, x j = if r ≤ j then y (j - r) else 0) :
    (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p, c q.1 (x q.2)) =
      if r ≤ p then ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (p - r), c q.1 (y q.2)
      else 0 := by
  by_cases hp : r ≤ p
  · rw [ite_eq_left hp]
    let s := Finset.HasAntidiagonal.antidiagonal p
    have hfilter : ∑ q ∈ s, c q.1 (x q.2) =
        ∑ q ∈ s.filter (fun q => r ≤ q.2), c q.1 (y (q.2 - r)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [h]
      split <;> simp
    refine hfilter.trans ?_
    refine Finset.sum_bij (fun q _ => (q.1, q.2 - r)) ?_ ?_ ?_ ?_
    · rintro ⟨i,j⟩ hq
      simp only [Finset.mem_filter, s, Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
      omega
    · rintro ⟨i,j⟩ hq ⟨i',j'⟩ hq' he
      simp only [Finset.mem_filter, s, Finset.HasAntidiagonal.mem_antidiagonal, Prod.mk.injEq] at *
      congr 1 <;> omega
    · rintro ⟨i,j⟩ hq
      refine ⟨(i,j+r), ?_, ?_⟩
      · simp only [Finset.mem_filter, s, Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
        omega
      · simp
    · exact fun _ _ => rfl
  · rw [ite_eq_right hp]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rw [h, ite_eq_right (by omega), map_zero]

end HodgeAtoms.SchemeGRR
