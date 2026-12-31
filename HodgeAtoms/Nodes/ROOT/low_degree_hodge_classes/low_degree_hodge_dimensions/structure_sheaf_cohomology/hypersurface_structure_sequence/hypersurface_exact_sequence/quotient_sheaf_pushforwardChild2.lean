module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild1
public import Mathlib.Algebra.DirectSum.Basic
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal

public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

namespace HodgeAtoms

/-- The ℤ-grading on `A = ℂ[x₀,…,x₅] / (F)` is an internal direct sum: every class is
uniquely a finite sum of its homogeneous components. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforward.child2"]
lemma quotientAlgebraIntegerGrading_isInternal
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    DirectSum.IsInternal (quotientAlgebraIntegerGrading F hF hhom) := by
  haveI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) := MvPolynomial.gradedAlgebra
  have hF_elem : SetLike.IsHomogeneousElem (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) F := by
    exact ⟨3, hhom⟩
  have hI : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F}) := by
    exact Ideal.isHomogeneous_span_singleton _ hF_elem
  have hQ : DirectSum.IsInternal
      (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F})) := by
    exact TauCeti.GradedAlgebra.isInternal_quotientPiece _ _ hI
  have hZ : DirectSum.IsInternal
      (fun j : ℤ => ⨆ (i : ℕ), ⨆ (_ : (i : ℤ) = j),
        TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F}) i) := by
    exact hQ.iSup_fiber (fun i : ℕ => (i : ℤ))
  have heq : quotientAlgebraIntegerGrading F hF hhom =
      (fun j : ℤ => ⨆ (i : ℕ), ⨆ (_ : (i : ℤ) = j),
        TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F}) i) := by
    funext j
    have hLHS : quotientAlgebraIntegerGrading F hF hhom j =
        if 0 ≤ j then TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F}) j.toNat else ⊥ := rfl
    rw [hLHS]
    have hRHS : (⨆ (i : ℕ), ⨆ (_ : (i : ℤ) = j),
        TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F}) i)
        = ⨆ (i : ℕ), (if (i : ℤ) = j then TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F}) i else ⊥) := by
      exact iSup_congr fun i => iSup_eq_if _
    rw [hRHS]
    by_cases hj : 0 ≤ j
    · rw [if_pos hj]
      have hj_nat : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj
      have h_le1 : TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F}) j.toNat ≤
          ⨆ (i : ℕ), (if (i : ℤ) = j then TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F}) i else ⊥) := by
        have hcond : (j.toNat : ℤ) = j := hj_nat
        have h_eq : (if (j.toNat : ℤ) = j then TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F}) j.toNat else ⊥) =
            TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F}) j.toNat := if_pos hcond
        rw [← h_eq]
        exact le_iSup_of_le j.toNat (le_refl _)
      have h_le2 : (⨆ (i : ℕ), (if (i : ℤ) = j then TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F}) i else ⊥)) ≤
          TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F}) j.toNat := by
        apply iSup_le
        intro i
        by_cases h : (i : ℤ) = j
        · rw [if_pos h]
          have hi_eq : i = j.toNat := by
            have h_eq2 : (i : ℤ) = (j.toNat : ℤ) := by rw [h, hj_nat]
            exact Int.ofNat_inj.mp h_eq2
          rw [hi_eq]
        · rw [if_neg h]
          exact bot_le
      exact le_antisymm h_le1 h_le2
    · rw [if_neg hj]
      have h_not_all : ∀ i : ℕ, ¬ (i : ℤ) = j := by
        intro i h_eq
        have h_nonneg : 0 ≤ (i : ℤ) := Int.natCast_nonneg i
        rw [h_eq] at h_nonneg
        exact hj h_nonneg
      have h_le1 : (⊥ : Submodule ℂ (MvPolynomial (Fin 6) ℂ ⧸ Ideal.span {F})) ≤
          ⨆ (i : ℕ), (if (i : ℤ) = j then TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F}) i else ⊥) := bot_le
      have h_le2 : (⨆ (i : ℕ), (if (i : ℤ) = j then TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F}) i else ⊥)) ≤
          (⊥ : Submodule ℂ (MvPolynomial (Fin 6) ℂ ⧸ Ideal.span {F})) := by
        apply iSup_le
        intro i
        simp [h_not_all i]
      exact le_antisymm h_le1 h_le2
  rw [heq]
  exact hZ

end HodgeAtoms
