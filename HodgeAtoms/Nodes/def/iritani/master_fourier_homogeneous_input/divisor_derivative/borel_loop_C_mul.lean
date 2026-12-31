module

public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
public import HodgeAtoms.Nodes.def.iritani.rational_bulk_lattice_inclusion.api

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Multiplying an expansion at infinity by a constant Borel cohomology class (as a
polynomial loop) multiplies the expansion coefficients by that class. -/
theorem borelLoopExpansionAtInfinity_C_mul
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (c : BorelCohomologyRing Y ℂ) {v : LocalizedBorelLoopCohomology Y ℂ}
    {a : ℤ → BorelCohomologyRing Y ℂ}
    (h : BorelLoopExpansionAtInfinity Y ℂ v a) :
    BorelLoopExpansionAtInfinity Y ℂ
      (borelLoopToRational Y (Polynomial.C c) * v)
      (fun i => c * a i) := by
  have h' := (borelLoopExpansionAtInfinity_iff Y ℂ v a).mp h
  obtain ⟨⟨N, hN⟩, s, p, hinj, hv, hconv⟩ := h'
  refine (borelLoopExpansionAtInfinity_iff Y ℂ _ _).mpr
    ⟨⟨N, fun i hi => by simp [hN i hi]⟩, s, Polynomial.C c * p, hinj, ?_, ?_⟩
  · rw [hv, borelLoopToRational_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  · intro i
    have hmul : ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)) s.val).sum
          (fun j c' => c' * (c * a (i - j))) =
        c * ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)) s.val).sum
          (fun j c' => c' * a (i - j)) := by
      unfold Polynomial.sum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      show ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)) s.val).coeff j *
            (c * a (i - (j : ℤ))) =
          c * (((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)) s.val).coeff j *
            a (i - (j : ℤ)))
      rw [← mul_assoc, borelLoopExpansionAtInfinity_coeff_comm Y ℂ s.val j c, mul_assoc]
    rw [hmul, hconv i]
    by_cases hi : 0 ≤ i
    · rw [if_pos hi, if_pos hi, Polynomial.coeff_C_mul]
    · rw [if_neg hi, if_neg hi, mul_zero]

end HodgeAtoms
