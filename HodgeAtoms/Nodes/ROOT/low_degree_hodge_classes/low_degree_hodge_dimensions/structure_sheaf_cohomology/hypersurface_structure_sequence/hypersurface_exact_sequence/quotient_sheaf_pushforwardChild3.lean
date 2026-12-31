module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild1
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

namespace HodgeAtoms

/-- A weighted-homogeneous polynomial of degree `i` multiplies a class of degree `j`
into the degree `i + j` piece of the ℤ-grading on `A = ℂ[x₀,…,x₅] / (F)`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforward.child3"]
lemma quotientAlgebraIntegerGrading_gradedSMul
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    SetLike.GradedSMul
      (MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ))
      (quotientAlgebraIntegerGrading F hF hhom) := by
  refine ⟨?_⟩
  intro i j a b ha hb
  by_cases hi : 0 ≤ i
  · by_cases hj : 0 ≤ j
    · obtain ⟨y, hy, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F})
        (i := j.toNat)).1 (by simpa [quotientAlgebraIntegerGrading, hj] using hb)
      have haNat : a ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ i.toNat := by
        change a ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℕ) i.toNat
        change ∀ ⦃d⦄, a.coeff d ≠ 0 →
          Finsupp.weight (1 : Fin 6 → ℕ) d = i.toNat
        change ∀ ⦃d⦄, a.coeff d ≠ 0 →
          Finsupp.weight (1 : Fin 6 → ℤ) d = i at ha
        intro d hd
        have h := ha hd
        rw [Finsupp.weight_apply] at h ⊢
        simp only [Pi.one_apply, nsmul_one] at h ⊢
        have hcast : ((d.sum fun _ b => b : ℕ) : ℤ) = i := by exact_mod_cast h
        have hnat := congrArg Int.toNat hcast
        simp only [Int.toNat_natCast] at hnat
        exact hnat
      have hyNat : y ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ j.toNat := by simpa using hy
      have hprod : a * y ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ (i.toNat + j.toNat) := by
        exact (MvPolynomial.homogeneousSubmodule_mul i.toNat j.toNat) (Submodule.mul_mem_mul haNat hyNat)
      have hij : (i + j).toNat = i.toNat + j.toNat := by simp [Int.toNat_add, hi, hj]
      rw [show a • (Ideal.Quotient.mk (Ideal.span {F}) y) = Ideal.Quotient.mk (Ideal.span {F}) (a * y) by rfl]
      change (Ideal.Quotient.mk (Ideal.span {F})) (a * y) ∈
        quotientAlgebraIntegerGrading F hF hhom (i + j)
      rw [quotientAlgebraIntegerGrading, if_pos (add_nonneg hi hj)]
      exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (by simpa [hij] using hprod)
    · have hbzero : b = 0 := by
        simp only [quotientAlgebraIntegerGrading, if_neg hj, Submodule.mem_bot] at hb
        exact hb
      simp [hbzero]
  · have hazzero : a = 0 := by
      apply MvPolynomial.ext
      intro d
      by_contra hd
      have hcoeff : a.coeff d ≠ 0 := by simpa using hd
      have hweight := ha hcoeff
      have hnonneg : 0 ≤ Finsupp.weight (1 : Fin 6 → ℤ) d := by
        rw [Finsupp.weight_apply]
        exact Finsupp.sum_nonneg' (fun _ => by simp)
      omega
    simp [hazzero]

end HodgeAtoms
