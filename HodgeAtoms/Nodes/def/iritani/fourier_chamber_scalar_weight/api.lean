module

public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
import all HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight

public section

namespace HodgeAtoms

open scoped Classical in
/-- The scalar `1`, placed at the zero lattice exponent and the empty bulk monomial, has
weight zero. -/
theorem fourierChamberScalarWeight_one {L J : Type} {R : Type*} [Semiring R] [Zero L]
    (allowed : Set L) (degree : L → ℤ) (bulk : J → ℤ) (hallowed : 0 ∈ allowed)
    (hdegree : degree 0 = 0) :
    FourierChamberScalarWeight allowed degree bulk 0
      (fun l m => if l = 0 ∧ m = 0 then (1 : Polynomial R) else 0) := by
  refine ⟨fun l m h => if_neg ?_, fun l m k h => ?_⟩
  · rintro ⟨rfl, rfl⟩
    rcases h with h | ⟨j, -, hj⟩
    · exact h hallowed
    · exact absurd hj (by simp)
  · by_cases hlm : l = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hlm
      have hk : k = 0 := by
        by_contra hk
        exact h (by simp [Polynomial.coeff_one, hk])
      subst hk
      simp [hdegree]
    · exact absurd (by simp [if_neg hlm]) h

/-- The homogeneous chamber scalar weight predicate, unfolded into its support
condition and its coefficient equation. -/
theorem fourierChamberScalarWeight_iff {L J : Type} {R : Type*} [Semiring R]
    (allowed : Set L) (degree : L → ℤ) (bulk : J → ℤ) (w : ℤ)
    (c : L → (J →₀ ℕ) → Polynomial R) :
    FourierChamberScalarWeight allowed degree bulk w c ↔
      (∀ l m, l ∉ allowed ∨ (∃ j, Odd (bulk j) ∧ 1 < m j) → c l m = 0) ∧
      ∀ l m k, (c l m).coeff k ≠ 0 →
        degree l + m.sum (fun a e => (e : ℤ) * bulk a) + 2 * (k : ℤ) = w :=
  Iff.rfl

end HodgeAtoms
