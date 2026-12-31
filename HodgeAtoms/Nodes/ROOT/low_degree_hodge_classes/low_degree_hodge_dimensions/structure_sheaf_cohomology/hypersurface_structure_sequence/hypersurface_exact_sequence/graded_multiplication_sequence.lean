module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The homogeneous polynomial multiplication map has the expected exact kernel and quotient. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.graded_multiplication_sequence"]
theorem graded_multiplication_sequence
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0) (hhom : F.IsHomogeneous 3) :
    Function.Injective (fun r : MvPolynomial (Fin 6) ℂ => F * r) ∧
      (∀ (n : ℕ) (r : MvPolynomial (Fin 6) ℂ), r.IsHomogeneous n →
        (F * r).IsHomogeneous (n + 3)) ∧
      (∀ r : MvPolynomial (Fin 6) ℂ,
        r ∈ Ideal.span ({F} : Set (MvPolynomial (Fin 6) ℂ)) →
          ∀ n, homogeneousComponent n r ∈ Ideal.span ({F} : Set (MvPolynomial (Fin 6) ℂ))) ∧
      (∀ r : MvPolynomial (Fin 6) ℂ,
        Ideal.Quotient.mk (Ideal.span ({F} : Set (MvPolynomial (Fin 6) ℂ))) r = 0 ↔
          ∃ s : MvPolynomial (Fin 6) ℂ, F * s = r) ∧
      Function.Surjective
        (Ideal.Quotient.mk (Ideal.span ({F} : Set (MvPolynomial (Fin 6) ℂ))) :
          MvPolynomial (Fin 6) ℂ →+* _ ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact mul_left_cancel₀ hF (by simpa using hab)
  · intro n r hr
    simpa [Nat.add_comm] using hhom.mul hr
  · intro r hr n
    have hI : (Ideal.span ({F} : Set (MvPolynomial (Fin 6) ℂ))).IsHomogeneous
        (homogeneousSubmodule (Fin 6) ℂ) :=
      Ideal.homogeneous_span (𝒜 := homogeneousSubmodule (Fin 6) ℂ)
        ({F} : Set (MvPolynomial (Fin 6) ℂ)) (by
          intro x hx
          rcases Set.mem_singleton_iff.mp hx with rfl
          exact ⟨3, hhom⟩)
    exact homogeneousComponent_mem_of_mem hI hr n
  · intro r
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hr
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hr
      exact ⟨s, by simpa [mul_comm] using hs⟩
    · rintro ⟨s, rfl⟩
      exact Ideal.mem_span_singleton'.mpr ⟨s, by ring⟩
  · exact Ideal.Quotient.mk_surjective

end
