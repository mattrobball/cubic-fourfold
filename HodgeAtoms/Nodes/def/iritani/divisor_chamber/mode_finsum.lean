module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section
namespace HodgeAtoms

/-- The string exponential shifts both the mode index and the loop power. -/
theorem divisorModeSum_coeff_finsum (F : Type) [TopologicalSpace F]
    (f : LaurentPolynomial (OrdinaryModeRing F)) (n z : ℤ) :
    let term := fun i : ℕ => ((i.factorial : ℂ)⁻¹) •
      (f.coeff ((i : ℤ) - n)).coeff (z + i)
    (Function.support term).Finite ∧ (divisorModeSum F f n).coeff z = ∑ᶠ i, term i := by
  intro term
  let S := (f.coeff.support.image (fun j : ℤ => n + j)).filter (fun i => 0 ≤ i)
  have hsub : Function.support term ⊆ ↑(S.image Int.toNat) := by
    intro i hi
    have h : f.coeff ((i : ℤ) - n) ≠ 0 := by
      intro hz
      apply hi
      simp [term, hz]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨_, Finsupp.mem_support_iff.mpr h, by omega⟩,
        Int.natCast_nonneg _⟩, by simp⟩
  refine ⟨(S.image Int.toNat).finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image, divisorModeSum_eq_coeff_sum,
    laurentCoeff_finset_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    dsimp only [term]
    rw [Int.toNat_of_nonneg h, mul_assoc, ← Algebra.smul_def,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      (LaurentPolynomial.commute_T _ _).eq, LaurentPolynomial.coeff_mul_T, sub_neg_eq_add]
  · intro i hi j hj he
    have h := (Finset.mem_filter.mp hi).2
    have h' := (Finset.mem_filter.mp hj).2
    omega

end HodgeAtoms
