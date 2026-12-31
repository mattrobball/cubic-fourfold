module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild1
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.LinearAlgebra.Graded.LinearMap

public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

namespace HodgeAtoms

/-- The quotient map `ℂ[x₀,…,x₅] → ℂ[x₀,…,x₅] / (F)`, as an `R`-linear map, sends the
weighted degree-`n` piece of the polynomial ring into the degree-`n` piece of the
ℤ-grading on the quotient. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforward.child4"]
lemma quotientAlgebraQuotientMap_isHomogeneous
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    LinearMap.IsHomogeneous
      (Algebra.linearMap (MvPolynomial (Fin 6) ℂ)
        (MvPolynomial (Fin 6) ℂ ⧸ Ideal.span {F}))
      (MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ))
      (quotientAlgebraIntegerGrading F hF hhom)
      (0 : ℤ) := by
  classical
  rw [LinearMap.isHomogeneous_def]
  intro n x hx
  simp only [add_zero]
  change Ideal.Quotient.mkₐ ℂ (Ideal.span {F}) x ∈
    quotientAlgebraIntegerGrading F hF hhom n
  have hx' : x.IsWeightedHomogeneous (1 : Fin 6 → ℤ) n := by
    simpa only [MvPolynomial.mem_weightedHomogeneousSubmodule] using hx
  by_cases hn : 0 ≤ n
  · rw [quotientAlgebraIntegerGrading, if_pos hn]
    rw [TauCeti.GradedAlgebra.mem_quotientPiece_iff]
    refine ⟨x, ?_, rfl⟩
    rw [MvPolynomial.mem_homogeneousSubmodule]
    intro d hd
    have hdeg := hx' hd
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
    have hdeg' : (↑(d.sum fun _ c => c) : ℤ) = n := by
      simpa using hdeg
    rw [← Int.toNat_of_nonneg hn] at hdeg'
    exact_mod_cast hdeg'
  · rw [quotientAlgebraIntegerGrading, if_neg hn]
    simp only [Submodule.mem_bot]
    have hxzero : x = 0 := by
      ext d
      by_contra hcoeff
      have hdeg := hx' (by simpa using hcoeff)
      have hnonneg : 0 ≤ Finsupp.weight (1 : Fin 6 → ℤ) d := by
        rw [Finsupp.weight_apply]
        exact Finsupp.sum_nonneg (fun i hi => by
          simpa using (Int.natCast_nonneg (d i)))
      omega
    simp [hxzero]

end HodgeAtoms
