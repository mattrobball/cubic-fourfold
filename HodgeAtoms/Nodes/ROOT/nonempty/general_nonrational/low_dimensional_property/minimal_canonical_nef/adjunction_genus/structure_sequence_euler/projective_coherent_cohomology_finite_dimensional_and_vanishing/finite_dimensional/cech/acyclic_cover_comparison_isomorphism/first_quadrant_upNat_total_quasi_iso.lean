module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib
import TauCeti.Algebra.Homology.Embedding.UpNatAdd
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Basic
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing.finite_dimensional.cech.acyclic_cover_comparison_isomorphism.first_quadrant_upNat_has_total

public section

open CategoryTheory Limits HomologicalComplex

namespace HodgeAtoms

/-- For an arbitrary total complex shape on `ℕ × ℕ → ℕ`, the degree map is
`π (p, q) = π (0, 0) + p + q`. -/
theorem upNatTotalPi_eq
    [TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)]
    (p q : ℕ) :
    ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ =
      ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, 0⟩ + p + q := by
  have hstep₁ : ∀ p q : ℕ,
      ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p + 1, q⟩ =
        ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p, q⟩ + 1 := by
    intro p q
    have h := ComplexShape.next_π₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up_mk p (p + 1) rfl) q
    have hn : (ComplexShape.up ℕ).next
        (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p, q⟩) =
        ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p, q⟩ + 1 :=
      ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
    omega
  have hstep₂ : ∀ p q : ℕ,
      ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p, q + 1⟩ =
        ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p, q⟩ + 1 := by
    intro p q
    have h := ComplexShape.next_π₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) p
      (ComplexShape.up_mk q (q + 1) rfl)
    have hn : (ComplexShape.up ℕ).next
        (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p, q⟩) =
        ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p, q⟩ + 1 :=
      ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
    omega
  induction p with
  | zero =>
    induction q with
    | zero => simp
    | succ q ih =>
      rw [hstep₂ 0 q, ih]
      omega
  | succ p ih =>
    rw [hstep₁ p q, ih]
    omega

/-- Existence of the diagonal sign comparing the total differential of the truncated
bicomplex of columns `≥ 1` with that of the original bicomplex, for an arbitrary total complex
shape on `ℕ × ℕ → ℕ`: a sign function `σ` whose ratios in the two directions are the ratios of
the shape signs. -/
theorem colsSuccSign_exists
    [TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)] :
    ∃ σ : ℕ → ℕ → ℤˣ,
      (∀ p q, σ p (q + 1) = σ p q *
        (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹)) ∧
      (∀ p q, σ (p + 1) q = σ p q *
        (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹)) := by
  let σ : ℕ → ℕ → ℤˣ := fun p q =>
    (∏ i ∈ Finset.range p, ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨i+1, 0⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨i, 0⟩)⁻¹) *
      ∏ j ∈ Finset.range q, ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, j⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, j⟩)⁻¹
  have hsq : ∀ p q : ℕ,
      (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹) *
          (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1+1, q⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩)⁻¹) =
        (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q+1⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q+1⟩)⁻¹) *
          (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹) := by
    intro p q
    have hA := ComplexShape.ε₂_ε₁ (c₂ := ComplexShape.up ℕ) (c₁₂ := ComplexShape.up ℕ)
      (ComplexShape.up_mk p (p + 1) rfl) (ComplexShape.up_mk q (q + 1) rfl)
    have hB := ComplexShape.ε₂_ε₁ (c₂ := ComplexShape.up ℕ) (c₁₂ := ComplexShape.up ℕ)
      (ComplexShape.up_mk (p + 1) (p + 1 + 1) rfl) (ComplexShape.up_mk q (q + 1) rfl)
    have e2 : ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q+1⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ = -(ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩) := by
      rw [mul_comm (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q+1⟩) (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩), hA, neg_mul]
    have e1 : ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1+1, q⟩ = -(ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q+1⟩) := by
      rw [hB, neg_mul, neg_neg]
    apply mul_right_cancel (b := (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩) * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q+1⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩))
    calc ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹) *
            (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1+1, q⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩)⁻¹)) *
          ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩) * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q+1⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩))
        = (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1+1, q⟩) * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q+1⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩) := by
          calc ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹) * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1+1, q⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩)⁻¹)) * ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩) * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q+1⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩))
              = ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1+1, q⟩) * ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹ * ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩) * ((ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩)⁻¹ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩)) * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q+1⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩) := by ac_rfl
            _ = (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1+1, q⟩) * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q+1⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩) := by simp
      _ = (-(ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q+1⟩)) * (-(ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩)) := by
          rw [e1, e2]
      _ = (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q+1⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩) * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩) := by
          rw [neg_mul_neg]; ac_rfl
      _ = ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q+1⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q+1⟩)⁻¹) *
            (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹)) *
          ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩) * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q+1⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)) := by
          calc (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q+1⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩) * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩)
              = ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q+1⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩) * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩)) * ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q+1⟩)⁻¹ * ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q+1⟩) * ((ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩) := by simp
            _ = ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q+1⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q+1⟩)⁻¹) * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹)) * ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩) * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q+1⟩ * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)) := by ac_rfl
  refine ⟨σ, ?_, ?_⟩
  · intro p q
    simp only [σ, Finset.prod_range_succ, mul_assoc]
  · intro p q
    have hC : ∀ q : ℕ,
        (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, 0⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, 0⟩)⁻¹) * (∏ j ∈ Finset.range q, (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1+1, j⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, j⟩)⁻¹)) =
          (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹) * (∏ j ∈ Finset.range q, (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, j⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, j⟩)⁻¹)) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        calc (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, 0⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, 0⟩)⁻¹) * ((∏ j ∈ Finset.range q, (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1+1, j⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, j⟩)⁻¹)) * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1+1, q⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩)⁻¹))
            = ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, 0⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, 0⟩)⁻¹) * (∏ j ∈ Finset.range q, (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1+1, j⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, j⟩)⁻¹))) * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1+1, q⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩)⁻¹) := by rw [← mul_assoc]
          _ = ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹) * (∏ j ∈ Finset.range q, (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, j⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, j⟩)⁻¹))) * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1+1, q⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩)⁻¹) := by rw [ih]
          _ = ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹) * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1+1, q⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩)⁻¹)) * (∏ j ∈ Finset.range q, (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, j⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, j⟩)⁻¹)) := by ac_rfl
          _ = ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q+1⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q+1⟩)⁻¹) * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹)) * (∏ j ∈ Finset.range q, (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, j⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, j⟩)⁻¹)) := by rw [hsq p q]
          _ = (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q+1⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q+1⟩)⁻¹) * ((∏ j ∈ Finset.range q, (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, j⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, j⟩)⁻¹)) * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹)) := by ac_rfl
    simp only [σ, Finset.prod_range_succ]
    calc ((∏ i ∈ Finset.range p, (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨i+1, 0⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨i, 0⟩)⁻¹)) * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, 0⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, 0⟩)⁻¹)) * (∏ j ∈ Finset.range q, (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1+1, j⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, j⟩)⁻¹))
        = (∏ i ∈ Finset.range p, (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨i+1, 0⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨i, 0⟩)⁻¹)) * ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, 0⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, 0⟩)⁻¹) * (∏ j ∈ Finset.range q, (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1+1, j⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, j⟩)⁻¹))) := by ac_rfl
      _ = (∏ i ∈ Finset.range p, (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨i+1, 0⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨i, 0⟩)⁻¹)) * ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹) * (∏ j ∈ Finset.range q, (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, j⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, j⟩)⁻¹))) := by rw [hC q]
      _ = ((∏ i ∈ Finset.range p, (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨i+1, 0⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨i, 0⟩)⁻¹)) * (∏ j ∈ Finset.range q, (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, j⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, j⟩)⁻¹))) * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹) := by ac_rfl

/-- Existence of a chain-map projection from the total complex of a first-quadrant bicomplex onto
column `0`, shifted by `embeddingUpNatAdd (π (0, 0))`, for an arbitrary total complex shape on
`ℕ × ℕ → ℕ`, together with the two `ιTotal` formulas that identify the projection on column `0`
(with the product of vertical signs) and kill every summand in columns `≥ 1`. -/
private theorem colsZeroπ_exists
    {A : Type u} [Category.{v} A] [Abelian A]
    [TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)]
    (K : HomologicalComplex₂ A (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [K.HasTotal (ComplexShape.up ℕ)] :
    ∃ (π : K.total (ComplexShape.up ℕ) ⟶
        (K.X 0).extend (ComplexShape.embeddingUpNatAdd
          (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, 0⟩))),
      (∀ (q n : ℕ)
          (h : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, q⟩ = n),
        K.ιTotal (ComplexShape.up ℕ) 0 q n h ≫ π.f n =
          (∏ j ∈ Finset.range q,
            ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, j⟩) •
            ((K.X 0).extendXIso (ComplexShape.embeddingUpNatAdd
              (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, 0⟩))
              (by
                have h1 := upNatTotalPi_eq 0 q
                simp only [ComplexShape.embeddingUpNatAdd_f]
                omega)).inv) ∧
      (∀ (p q n : ℕ)
          (h : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
            ⟨p + 1, q⟩ = n),
        K.ιTotal (ComplexShape.up ℕ) (p + 1) q n h ≫ π.f n = 0) := by
  let colsZeroπX (n : ℕ) :
      (K.total (ComplexShape.up ℕ)).X n ⟶
        ((K.X 0).extend (ComplexShape.embeddingUpNatAdd
          (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, 0⟩))).X n :=
    K.totalDesc fun p q h => match p, h with
      | 0, h => (∏ j ∈ Finset.range q,
          ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, j⟩) •
          ((K.X 0).extendXIso (ComplexShape.embeddingUpNatAdd
            (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, 0⟩))
            (by
              have h1 := upNatTotalPi_eq 0 q
              simp only [ComplexShape.embeddingUpNatAdd_f]
              omega)).inv
      | _ + 1, _ => 0
  have ιTotal_colsZeroπX_zero (q n : ℕ) (h) :
      K.ιTotal (ComplexShape.up ℕ) 0 q n h ≫ colsZeroπX n =
        (∏ j ∈ Finset.range q,
          ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, j⟩) •
          ((K.X 0).extendXIso (ComplexShape.embeddingUpNatAdd
            (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, 0⟩))
            (by
              have h1 := upNatTotalPi_eq 0 q
              simp only [ComplexShape.embeddingUpNatAdd_f]
              omega)).inv := by
    simp [colsZeroπX]
  have ιTotal_colsZeroπX_succ (p q n : ℕ) (h) :
      K.ιTotal (ComplexShape.up ℕ) (p + 1) q n h ≫ colsZeroπX n = 0 := by
    simp [colsZeroπX]
  have ιTotalOrZero_colsZeroπX_succ (p q n : ℕ) :
      K.ιTotalOrZero (ComplexShape.up ℕ) (p + 1) q n ≫ colsZeroπX n = 0 := by
    by_cases h : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        ⟨p + 1, q⟩ = n
    · rw [HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h, ιTotal_colsZeroπX_succ]
    · rw [HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ h, zero_comp]
  let colsZeroπ : K.total (ComplexShape.up ℕ) ⟶
      (K.X 0).extend (ComplexShape.embeddingUpNatAdd
        (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, 0⟩)) :=
    { f n := colsZeroπX n
      comm' := by
        have hcoeff : ∀ q : ℕ,
            ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, q⟩ *
                (∏ j ∈ Finset.range (q + 1),
                  ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
                    ⟨0, j⟩) =
              (∏ j ∈ Finset.range q,
                ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
                  ⟨0, j⟩) := by
          intro q
          rw [Finset.prod_range_succ]
          calc ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, q⟩ *
                ((∏ j ∈ Finset.range q,
                    ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
                      ⟨0, j⟩) *
                  ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
                    ⟨0, q⟩) =
              (∏ j ∈ Finset.range q,
                  ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
                    ⟨0, j⟩) *
                (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
                  ⟨0, q⟩ *
                  ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
                    ⟨0, q⟩) := by ac_rfl
            _ = (∏ j ∈ Finset.range q,
                  ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
                    ⟨0, j⟩) := by simp [Int.units_mul_self]
        rintro n _ rfl
        refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
        rw [HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add,
          HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
          HomologicalComplex₂.d₁_eq' K _ (ComplexShape.up_mk p (p + 1) rfl) q (n + 1),
          HomologicalComplex₂.d₂_eq' K _ p (ComplexShape.up_mk q (q + 1) rfl) (n + 1),
          Linear.units_smul_comp, Linear.units_smul_comp, Category.assoc, Category.assoc,
          ιTotalOrZero_colsZeroπX_succ, comp_zero, smul_zero, zero_add]
        rcases p with _ | p'
        · rw [HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ (by
              have h1 := upNatTotalPi_eq 0 (q + 1)
              have h2 := upNatTotalPi_eq 0 q
              omega),
            ιTotal_colsZeroπX_zero, ← Category.assoc, ιTotal_colsZeroπX_zero,
            Linear.units_smul_comp,
            extend_d_eq _ _ (show (ComplexShape.embeddingUpNatAdd
                (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
                  ⟨0, 0⟩)).f q = n by
              have h1 := upNatTotalPi_eq 0 q
              simp only [ComplexShape.embeddingUpNatAdd_f]
              omega) (show (ComplexShape.embeddingUpNatAdd
                (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
                  ⟨0, 0⟩)).f (q + 1) = n + 1 by
              have h1 := upNatTotalPi_eq 0 (q + 1)
              have h2 := upNatTotalPi_eq 0 q
              simp only [ComplexShape.embeddingUpNatAdd_f]
              omega),
            Linear.comp_units_smul, smul_smul, hcoeff q]
          simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        · rw [ιTotalOrZero_colsZeroπX_succ, comp_zero, smul_zero,
            ← Category.assoc, ιTotal_colsZeroπX_succ, zero_comp] }
  refine ⟨colsZeroπ, ?_, ?_⟩
  · intro q n h
    exact ιTotal_colsZeroπX_zero q n h
  · intro p q n h
    exact ιTotal_colsZeroπX_succ p q n h

/-- Existence of the chain inclusion of the total complex of columns `≥ 1` into the total
complex, for an arbitrary total complex shape on `ℕ × ℕ → ℕ`. The tail is the restriction along
`n ↦ n + 1`. For any sign `σ` satisfying the two ratio recurrences, extending the tail total
complex along that embedding and sending the summand of bidegree `(p, q)` to `σ p q` times the
summand of bidegree `(p + 1, q)` is a chain map, zero in degree `0`. -/
private theorem colsSuccι_exists
    {A : Type u} [Category.{v} A] [Abelian A]
    [TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)]
    (K : HomologicalComplex₂ A (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [K.HasTotal (ComplexShape.up ℕ)]
    [HomologicalComplex₂.HasTotal (K.restriction (ComplexShape.embeddingUpNatAdd 1))
      (ComplexShape.up ℕ)]
    (σ : ℕ → ℕ → ℤˣ)
    (hσr : ∀ p q, σ p (q + 1) = σ p q *
      (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ *
        (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹))
    (hσl : ∀ p q, σ (p + 1) q = σ p q *
      (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p+1, q⟩ *
        (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹)) :
    ∃ ι : (HomologicalComplex₂.total (K.restriction (ComplexShape.embeddingUpNatAdd 1))
        (ComplexShape.up ℕ)).extend (ComplexShape.embeddingUpNatAdd 1) ⟶
        K.total (ComplexShape.up ℕ),
      (∀ (p q n : ℕ)
          (h : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
            ⟨p, q⟩ = n),
        HomologicalComplex₂.ιTotal (K.restriction (ComplexShape.embeddingUpNatAdd 1))
            (ComplexShape.up ℕ) p q n h ≫
            ((HomologicalComplex₂.total (K.restriction (ComplexShape.embeddingUpNatAdd 1))
              (ComplexShape.up ℕ)).extendXIso (ComplexShape.embeddingUpNatAdd 1)
              (ComplexShape.embeddingUpNatAdd_f 1 n)).inv ≫ ι.f (n + 1) =
          σ p q •
            ((HomologicalComplex.restrictionXIso K (ComplexShape.embeddingUpNatAdd 1)
                (ComplexShape.embeddingUpNatAdd_f 1 p)).hom.f q ≫
              K.ιTotal (ComplexShape.up ℕ) (p + 1) q (n + 1) (by
                have h1 := upNatTotalPi_eq (p + 1) q
                have h2 := upNatTotalPi_eq p q
                omega))) ∧
      (∀ (p q n : ℕ),
        HomologicalComplex₂.ιTotalOrZero (K.restriction (ComplexShape.embeddingUpNatAdd 1))
            (ComplexShape.up ℕ) p q n ≫
            ((HomologicalComplex₂.total (K.restriction (ComplexShape.embeddingUpNatAdd 1))
              (ComplexShape.up ℕ)).extendXIso (ComplexShape.embeddingUpNatAdd 1)
              (ComplexShape.embeddingUpNatAdd_f 1 n)).inv ≫ ι.f (n + 1) =
          σ p q •
            ((HomologicalComplex.restrictionXIso K (ComplexShape.embeddingUpNatAdd 1)
                (ComplexShape.embeddingUpNatAdd_f 1 p)).hom.f q ≫
              K.ιTotalOrZero (ComplexShape.up ℕ) (p + 1) q (n + 1))) ∧
      ι.f 0 = 0 := by
  let e := ComplexShape.embeddingUpNatAdd 1
  let TK : HomologicalComplex₂ A (ComplexShape.up ℕ) (ComplexShape.up ℕ) := K.restriction e
  let colIso (p : ℕ) : TK.X p ≅ K.X (p + 1) :=
    HomologicalComplex.restrictionXIso K e (ComplexShape.embeddingUpNatAdd_f 1 p)
  let colsSuccιX (n : ℕ) :
      (TK.total (ComplexShape.up ℕ)).X n ⟶ (K.total (ComplexShape.up ℕ)).X (n + 1) :=
    TK.totalDesc fun p q _ =>
      σ p q • ((colIso p).hom.f q ≫ K.ιTotal (ComplexShape.up ℕ) (p + 1) q (n + 1) (by
        have h1 := upNatTotalPi_eq (p + 1) q
        have h2 := upNatTotalPi_eq p q
        omega))
  have ιTotal_colsSuccιX (p q n : ℕ)
      (h : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ = n) :
      TK.ιTotal (ComplexShape.up ℕ) p q n h ≫ colsSuccιX n =
        σ p q • ((colIso p).hom.f q ≫ K.ιTotal (ComplexShape.up ℕ) (p + 1) q (n + 1) (by
          have h1 := upNatTotalPi_eq (p + 1) q
          have h2 := upNatTotalPi_eq p q
          omega)) := by
    unfold colsSuccιX
    simp
  have ιTotal_colsSuccιX_assoc {n : ℕ} {Z : A}
      {g : (K.total (ComplexShape.up ℕ)).X (n + 1) ⟶ Z} (p q : ℕ)
      (h : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ = n) :
      TK.ιTotal (ComplexShape.up ℕ) p q n h ≫ colsSuccιX n ≫ g =
        (σ p q • ((colIso p).hom.f q ≫ K.ιTotal (ComplexShape.up ℕ) (p + 1) q (n + 1) (by
          have h1 := upNatTotalPi_eq (p + 1) q
          have h2 := upNatTotalPi_eq p q
          omega))) ≫ g := by
    rw [← Category.assoc, ιTotal_colsSuccιX]
  have ιTotalOrZero_colsSuccιX (p q n : ℕ) :
      TK.ιTotalOrZero (ComplexShape.up ℕ) p q n ≫ colsSuccιX n =
        σ p q • ((colIso p).hom.f q ≫
          K.ιTotalOrZero (ComplexShape.up ℕ) (p + 1) q (n + 1)) := by
    by_cases h : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        ⟨p, q⟩ = n
    · rw [HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h, ιTotal_colsSuccιX,
        HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ (by
          have h1 := upNatTotalPi_eq (p + 1) q
          have h2 := upNatTotalPi_eq p q
          omega)]
    · rw [HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ h, zero_comp,
        HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ (by
          have h1 := upNatTotalPi_eq (p + 1) q
          have h2 := upNatTotalPi_eq p q
          omega)]
      simp
  have hhoriz (p q : ℕ) :
      (TK.d p (p + 1)).f q ≫ (colIso (p + 1)).hom.f q =
        (colIso p).hom.f q ≫ (K.d (p + 1) (p + 1 + 1)).f q := by
    rw [HomologicalComplex.restriction_d_eq K e (ComplexShape.embeddingUpNatAdd_f 1 p)
      (ComplexShape.embeddingUpNatAdd_f 1 (p + 1))]
    simp only [HomologicalComplex.comp_f, Category.assoc]
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f, Category.comp_id]
  have hvert (p q : ℕ) :
      (TK.X p).d q (q + 1) ≫ (colIso p).hom.f (q + 1) =
        (colIso p).hom.f q ≫ (K.X (p + 1)).d q (q + 1) :=
    (colIso p).hom.comm q (q + 1) |>.symm
  have d1_colsSuccιX (p q n : ℕ) :
      TK.d₁ (ComplexShape.up ℕ) p q (n + 1) ≫ colsSuccιX (n + 1) =
        (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ *
            σ (p + 1) q) •
          ((colIso p).hom.f q ≫ (K.d (p + 1) (p + 1 + 1)).f q ≫
            K.ιTotalOrZero (ComplexShape.up ℕ) (p + 1 + 1) q (n + 1 + 1)) := by
    rw [HomologicalComplex₂.d₁_eq' _ _ (ComplexShape.up_mk p (p + 1) rfl) q (n + 1),
      Linear.units_smul_comp, Category.assoc, ιTotalOrZero_colsSuccιX,
      Linear.comp_units_smul, smul_smul, ← Category.assoc, hhoriz, Category.assoc]
  have d2_colsSuccιX (p q n : ℕ) :
      TK.d₂ (ComplexShape.up ℕ) p q (n + 1) ≫ colsSuccιX (n + 1) =
        (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ *
            σ p (q + 1)) •
          ((colIso p).hom.f q ≫ (K.X (p + 1)).d q (q + 1) ≫
            K.ιTotalOrZero (ComplexShape.up ℕ) (p + 1) (q + 1) (n + 1 + 1)) := by
    rw [HomologicalComplex₂.d₂_eq' _ _ p (ComplexShape.up_mk q (q + 1) rfl) (n + 1),
      Linear.units_smul_comp, Category.assoc, ιTotalOrZero_colsSuccιX,
      Linear.comp_units_smul, smul_smul, ← Category.assoc, hvert, Category.assoc]
  have colsSuccιX_comm (n : ℕ) :
      (TK.total (ComplexShape.up ℕ)).d n (n + 1) ≫ colsSuccιX (n + 1) =
        colsSuccιX n ≫ (K.total (ComplexShape.up ℕ)).d (n + 1) (n + 1 + 1) := by
    have hcoeff1 : ∀ p q : ℕ,
        ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ *
            σ (p + 1) q =
          σ p q * ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
            ⟨p+1, q⟩ := by
      intro p q
      rw [hσl p q]
      calc ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ *
            (σ p q * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
              ⟨p+1, q⟩ * (ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ)
                (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹))
          = (σ p q * ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
              ⟨p+1, q⟩) * ((ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ)
                (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹ * ComplexShape.ε₁ (ComplexShape.up ℕ)
                (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩) := by ac_rfl
        _ = σ p q * ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
            ⟨p+1, q⟩ := by simp
    have hcoeff2 : ∀ p q : ℕ,
        ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ *
            σ p (q + 1) =
          σ p q * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
            ⟨p+1, q⟩ := by
      intro p q
      rw [hσr p q]
      calc ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩ *
            (σ p q * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
              ⟨p+1, q⟩ * (ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ)
                (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹))
          = (σ p q * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
              ⟨p+1, q⟩) * ((ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ)
                (ComplexShape.up ℕ) ⟨p, q⟩)⁻¹ * ComplexShape.ε₂ (ComplexShape.up ℕ)
                (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨p, q⟩) := by ac_rfl
        _ = σ p q * ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
            ⟨p+1, q⟩ := by simp
    refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
    simp only [HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add,
      HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
      ιTotal_colsSuccιX_assoc, Category.assoc, Linear.units_smul_comp,
      Linear.comp_units_smul, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
      d1_colsSuccιX, d2_colsSuccιX,
      HomologicalComplex₂.d₁_eq' K _ (ComplexShape.up_mk (p + 1) (p + 1 + 1) rfl) q (n + 1 + 1),
      HomologicalComplex₂.d₂_eq' K _ (p + 1) (ComplexShape.up_mk q (q + 1) rfl) (n + 1 + 1),
      smul_smul, hcoeff1, hcoeff2]
  let extIso (k : ℕ) :=
    ((TK.total (ComplexShape.up ℕ)).extendXIso e (ComplexShape.embeddingUpNatAdd_f 1 k))
  let colsSuccι :
      (TK.total (ComplexShape.up ℕ)).extend e ⟶ K.total (ComplexShape.up ℕ) :=
    { f n := match n with
        | 0 => 0
        | n + 1 => (extIso n).hom ≫ colsSuccιX n
      comm' := by
        rintro n _ rfl
        rcases n with _ | n
        · exact (isZero_extend_X _ _ 0 fun _ ↦ by
            rw [ComplexShape.embeddingUpNatAdd_f]
            omega).eq_of_src _ _
        · dsimp only
          rw [extend_d_eq (TK.total (ComplexShape.up ℕ)) e
            (ComplexShape.embeddingUpNatAdd_f 1 n)
            (ComplexShape.embeddingUpNatAdd_f 1 (n + 1))]
          -- `extendXIso` stores the witness that `e.f` hits the degree, so the witness
          -- produced by `extend_d_eq` need not be the one in `extIso`.
          have hIso {k : ℕ} (hk : e.f k = k + 1) :
              (TK.total (ComplexShape.up ℕ)).extendXIso e hk = extIso k := by
            have hk' : hk = ComplexShape.embeddingUpNatAdd_f 1 k := Subsingleton.elim _ _
            subst hk'
            rfl
          rw [hIso, hIso]
          simp only [Category.assoc, Iso.inv_hom_id_assoc, colsSuccιX_comm n] }
  refine ⟨colsSuccι, ?_, ?_, ?_⟩
  · intro p q n h
    simpa [colsSuccι, Category.assoc, Iso.inv_hom_id_assoc] using ιTotal_colsSuccιX p q n h
  · intro p q n
    by_cases h : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        ⟨p, q⟩ = n
    · rw [HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h,
        HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ (by
          have h1 := upNatTotalPi_eq (p + 1) q
          have h2 := upNatTotalPi_eq p q
          omega)]
      simpa [colsSuccι] using ιTotal_colsSuccιX p q n h
    · rw [HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ h, zero_comp,
        HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ (by
          have h1 := upNatTotalPi_eq (p + 1) q
          have h2 := upNatTotalPi_eq p q
          omega)]
      simp
  · rfl

/-- The inclusion of the extended total complex of columns `≥ 1` and the projection onto
column `0`, for any sign and any chain maps satisfying the summand identities of
`colsSuccι_exists` and `colsZeroπ_exists`, form a short exact sequence of total complexes.
In each degree the sequence is split: the retraction kills column `0` and undoes the sign,
and the section includes column `0` with the inverse vertical signs. -/
private theorem colsSucc_degreewise_shortExact
    {A : Type u} [Category.{v} A] [Abelian A]
    [TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)]
    (K : HomologicalComplex₂ A (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [K.HasTotal (ComplexShape.up ℕ)]
    [HomologicalComplex₂.HasTotal (K.restriction (ComplexShape.embeddingUpNatAdd 1))
      (ComplexShape.up ℕ)]
    (σ : ℕ → ℕ → ℤˣ)
    (ι : (HomologicalComplex₂.total (K.restriction (ComplexShape.embeddingUpNatAdd 1))
        (ComplexShape.up ℕ)).extend (ComplexShape.embeddingUpNatAdd 1) ⟶
        K.total (ComplexShape.up ℕ))
    (π : K.total (ComplexShape.up ℕ) ⟶
      (K.X 0).extend (ComplexShape.embeddingUpNatAdd
        (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, 0⟩)))
    (hι : ∀ p q n : ℕ,
      HomologicalComplex₂.ιTotalOrZero (K.restriction (ComplexShape.embeddingUpNatAdd 1))
          (ComplexShape.up ℕ) p q n ≫
          ((HomologicalComplex₂.total (K.restriction (ComplexShape.embeddingUpNatAdd 1))
            (ComplexShape.up ℕ)).extendXIso (ComplexShape.embeddingUpNatAdd 1)
            (ComplexShape.embeddingUpNatAdd_f 1 n)).inv ≫ ι.f (n + 1) =
        σ p q •
          ((HomologicalComplex.restrictionXIso K (ComplexShape.embeddingUpNatAdd 1)
              (ComplexShape.embeddingUpNatAdd_f 1 p)).hom.f q ≫
            K.ιTotalOrZero (ComplexShape.up ℕ) (p + 1) q (n + 1)))
    (hπ0 : ∀ (q n : ℕ)
        (h : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, q⟩ = n),
      K.ιTotal (ComplexShape.up ℕ) 0 q n h ≫ π.f n =
        (∏ j ∈ Finset.range q,
          ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, j⟩) •
          ((K.X 0).extendXIso (ComplexShape.embeddingUpNatAdd
            (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, 0⟩))
            (by
              have h1 := upNatTotalPi_eq 0 q
              simp only [ComplexShape.embeddingUpNatAdd_f]
              omega)).inv)
    (hπs : ∀ (p q n : ℕ)
        (h : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p + 1, q⟩ = n),
      K.ιTotal (ComplexShape.up ℕ) (p + 1) q n h ≫ π.f n = 0) :
    ∃ hcomp : ι ≫ π = 0, (ShortComplex.mk ι π hcomp).ShortExact := by
  let e := ComplexShape.embeddingUpNatAdd 1
  let o := ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, 0⟩
  let eo := ComplexShape.embeddingUpNatAdd o
  let TK : HomologicalComplex₂ A (ComplexShape.up ℕ) (ComplexShape.up ℕ) := K.restriction e
  let colIso (p : ℕ) : TK.X p ≅ K.X (p + 1) :=
    HomologicalComplex.restrictionXIso K e (ComplexShape.embeddingUpNatAdd_f 1 p)
  let colsSuccDropX (n : ℕ) :
      (K.total (ComplexShape.up ℕ)).X (n + 1) ⟶ (TK.total (ComplexShape.up ℕ)).X n :=
    K.totalDesc fun p q _ => match p with
      | 0 => 0
      | a + 1 => (σ a q)⁻¹ •
          ((colIso a).inv.f q ≫ TK.ιTotal (ComplexShape.up ℕ) a q n (by
            have h1 := upNatTotalPi_eq a q
            have h2 := upNatTotalPi_eq (a + 1) q
            omega))
  have ι_drop_zero (q n : ℕ) (h) :
      K.ιTotal (ComplexShape.up ℕ) 0 q (n + 1) h ≫ colsSuccDropX n = 0 := by
    simp [colsSuccDropX]
  have ι_drop_succ (a q n : ℕ) (h) :
      K.ιTotal (ComplexShape.up ℕ) (a + 1) q (n + 1) h ≫ colsSuccDropX n =
        (σ a q)⁻¹ •
          ((colIso a).inv.f q ≫ TK.ιTotal (ComplexShape.up ℕ) a q n (by
            have h1 := upNatTotalPi_eq a q
            have h2 := upNatTotalPi_eq (a + 1) q
            omega)) := by
    simp [colsSuccDropX]
  let colsSuccR (n : ℕ) :
      (K.total (ComplexShape.up ℕ)).X n ⟶ (TK.total (ComplexShape.up ℕ)).extend e |>.X n :=
    match n with
    | 0 => 0
    | m + 1 => colsSuccDropX m ≫
        ((TK.total (ComplexShape.up ℕ)).extendXIso e (ComplexShape.embeddingUpNatAdd_f 1 m)).inv
  have eo_f {q n : ℕ}
      (h : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        (ComplexShape.up ℕ) ⟨0, q⟩ = n) : eo.f q = n := by
    have h1 := upNatTotalPi_eq 0 q
    simp only [eo, ComplexShape.embeddingUpNatAdd_f]
    omega
  let colsSuccS (n : ℕ) :
      ((K.X 0).extend eo).X n ⟶ (K.total (ComplexShape.up ℕ)).X n :=
    if h : o ≤ n then
      let hdeg : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          (ComplexShape.up ℕ) ⟨0, n - o⟩ = n := by
        have h1 := upNatTotalPi_eq 0 (n - o)
        omega
      (∏ j ∈ Finset.range (n - o),
        ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, j⟩)⁻¹ •
        (((K.X 0).extendXIso eo (eo_f hdeg)).hom ≫
          K.ιTotal (ComplexShape.up ℕ) 0 (n - o) n hdeg)
    else 0
  have extendXIso_irrel {q n : ℕ} (h1 h2 : eo.f q = n) :
      (K.X 0).extendXIso eo h1 = (K.X 0).extendXIso eo h2 := by
    have hh : h1 = h2 := Subsingleton.elim _ _
    subst hh
    rfl
  have ιTotal_irrel {p q n : ℕ}
      (h1 h2 : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        (ComplexShape.up ℕ) ⟨p, q⟩ = n) :
      K.ιTotal (ComplexShape.up ℕ) p q n h1 = K.ιTotal (ComplexShape.up ℕ) p q n h2 := by
    have hh : h1 = h2 := Subsingleton.elim _ _
    subst hh
    rfl
  have section_cast {n q1 q2 : ℕ} (h12 : q1 = q2)
      (h1 : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        (ComplexShape.up ℕ) ⟨0, q1⟩ = n)
      (h2 : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        (ComplexShape.up ℕ) ⟨0, q2⟩ = n) :
      (∏ j ∈ Finset.range q1,
        ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, j⟩)⁻¹ •
        (((K.X 0).extendXIso eo (eo_f h1)).hom ≫
          K.ιTotal (ComplexShape.up ℕ) 0 q1 n h1) =
      (∏ j ∈ Finset.range q2,
        ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, j⟩)⁻¹ •
        (((K.X 0).extendXIso eo (eo_f h2)).hom ≫
          K.ιTotal (ComplexShape.up ℕ) 0 q2 n h2) := by
    subst h12
    rw [ιTotal_irrel h1 h2, extendXIso_irrel (eo_f h1) (eo_f h2)]
  have Tι_irrel {p q n : ℕ}
      (h1 h2 : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        (ComplexShape.up ℕ) ⟨p, q⟩ = n) :
      TK.ιTotal (ComplexShape.up ℕ) p q n h1 = TK.ιTotal (ComplexShape.up ℕ) p q n h2 := by
    have hh : h1 = h2 := Subsingleton.elim _ _
    subst hh
    rfl
  have hπ0_apply {q n : ℕ}
      {h : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, q⟩ = n} :
      K.ιTotal (ComplexShape.up ℕ) 0 q n h ≫ π.f n =
        (∏ j ∈ Finset.range q,
          ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, j⟩) •
          ((K.X 0).extendXIso eo (eo_f h)).inv :=
    hπ0 q n h
  have ι_R_zero (q n : ℕ) (h) :
      K.ιTotal (ComplexShape.up ℕ) 0 q n h ≫ colsSuccR n = 0 := by
    cases n with
    | zero => simp [colsSuccR]
    | succ m =>
      dsimp only [colsSuccR]
      rw [← Category.assoc, ι_drop_zero q m h, zero_comp]
  have hcomp : ι ≫ π = 0 := by
    ext n
    cases n with
    | zero =>
      exact (isZero_extend_X _ _ 0 fun _ ↦ by
        rw [ComplexShape.embeddingUpNatAdd_f]
        omega).eq_of_src _ _
    | succ n =>
      rw [← cancel_epi ((TK.total (ComplexShape.up ℕ)).extendXIso e
        (ComplexShape.embeddingUpNatAdd_f 1 n)).inv]
      refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
      rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
        ← HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h]
      conv_lhs =>
        arg 2
        rw [← Category.assoc]
      conv_lhs =>
        rw [← Category.assoc]
      rw [hι p q n, Linear.units_smul_comp, Category.assoc]
      have hdeg : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p + 1, q⟩ = n + 1 := by
        have h1 := upNatTotalPi_eq (p + 1) q
        have h2 := upNatTotalPi_eq p q
        omega
      rw [HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ hdeg, hπs p q (n + 1) hdeg,
        comp_zero, smul_zero, comp_zero, comp_zero]
  refine ⟨hcomp, ?_⟩
  refine shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  refine ShortComplex.Splitting.shortExact
    { r := colsSuccR n, s := colsSuccS n, f_r := ?_, s_g := ?_, id := ?_ }
  · cases n with
    | zero =>
      exact (isZero_extend_X _ _ 0 fun _ ↦ by
        rw [ComplexShape.embeddingUpNatAdd_f]
        omega).eq_of_src _ _
    | succ m =>
      simp only [ShortComplex.map_f, ShortComplex.map_X₁, HomologicalComplex.eval_map,
        HomologicalComplex.eval_obj]
      rw [← cancel_epi ((TK.total (ComplexShape.up ℕ)).extendXIso e
        (ComplexShape.embeddingUpNatAdd_f 1 m)).inv]
      refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
      simp only [colsSuccR]
      rw [← HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h, Category.comp_id]
      conv_lhs =>
        arg 2
        rw [← Category.assoc]
      conv_lhs =>
        rw [← Category.assoc]
      rw [hι p q m, Linear.units_smul_comp, Category.assoc]
      nth_rw 2 [← Category.assoc]
      have hdeg : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p + 1, q⟩ = m + 1 := by
        have h1 := upNatTotalPi_eq (p + 1) q
        have h2 := upNatTotalPi_eq p q
        omega
      rw [HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ hdeg, ι_drop_succ p q m hdeg,
        Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, mul_inv_cancel, one_smul,
        ← Category.assoc, ← Category.assoc, ← HomologicalComplex.comp_f, Iso.hom_inv_id,
        HomologicalComplex.id_f, Category.id_comp, Tι_irrel _ h,
        ← HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h]
  · by_cases hle : o ≤ n
    · simp only [colsSuccS, ShortComplex.map_g, ShortComplex.map_X₃,
        HomologicalComplex.eval_map, HomologicalComplex.eval_obj]
      -- Reduce the dependent `if` before any split of the degree.
      rw [dite_eq_left hle, Linear.units_smul_comp, Category.assoc, hπ0_apply,
        Linear.comp_units_smul, smul_smul,
        inv_mul_cancel, one_smul, Iso.hom_inv_id]
    · simp only [colsSuccS, ShortComplex.map_g, ShortComplex.map_X₃,
        HomologicalComplex.eval_map, HomologicalComplex.eval_obj, dite_eq_right hle, zero_comp]
      exact (isZero_extend_X _ _ n fun _ ↦ by
        simp only [ComplexShape.embeddingUpNatAdd_f]
        omega).eq_of_src _ _
  · simp only [ShortComplex.map_f, ShortComplex.map_g, ShortComplex.map_X₂,
      HomologicalComplex.eval_map, HomologicalComplex.eval_obj]
    refine HomologicalComplex₂.total.hom_ext _ fun p q hp ↦ ?_
    rw [Category.comp_id, Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
    cases p with
    | zero =>
      have h1 := upNatTotalPi_eq 0 q
      have hqo : n - o = q := by omega
      have ho : o ≤ n := by omega
      -- Reduce the dependent `if` before rewriting the degree.
      simp only [colsSuccS]
      rw [dite_eq_left ho]
      rw [ι_R_zero q n hp, zero_comp, zero_add, section_cast hqo _ hp, hπ0_apply,
        Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, mul_inv_cancel, one_smul,
        Iso.inv_hom_id_assoc]
    | succ a =>
      have h1 := upNatTotalPi_eq (a + 1) q
      cases n with
      | zero => exfalso; omega
      | succ m =>
        rw [hπs a q (m + 1) hp, zero_comp, add_zero]
        simp only [colsSuccR]
        rw [← Category.assoc, ι_drop_succ a q m hp, Linear.units_smul_comp,
          Linear.units_smul_comp, Category.assoc, Category.assoc]
        have hTQ : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
            (ComplexShape.up ℕ) ⟨a, q⟩ = m := by
          have h2 := upNatTotalPi_eq a q
          omega
        rw [Tι_irrel _ hTQ, ← HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ hTQ, hι a q m,
          Linear.comp_units_smul, smul_smul, inv_mul_cancel, one_smul, ← Category.assoc,
          ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f,
          Category.id_comp, HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ hp]

/-- For a map of first-quadrant bicomplexes, one sign gives both column filtrations as
degreewise split short exact sequences, and both squares commute. The left outer map is the
total of the restriction along `n ↦ n + 1`, extended along that same embedding. The right outer
map is column `0` of the map, extended along `n ↦ n + π (0, 0)`. The middle map is the total. -/
private theorem colsSucc_naturality
    {A : Type u} [Category.{v} A] [Abelian A]
    [TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)]
    {K L : HomologicalComplex₂ A (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
    [K.HasTotal (ComplexShape.up ℕ)] [L.HasTotal (ComplexShape.up ℕ)]
    [HomologicalComplex₂.HasTotal (K.restriction (ComplexShape.embeddingUpNatAdd 1))
      (ComplexShape.up ℕ)]
    [HomologicalComplex₂.HasTotal (L.restriction (ComplexShape.embeddingUpNatAdd 1))
      (ComplexShape.up ℕ)]
    (φ : K ⟶ L) :
    ∃ (ιK : (HomologicalComplex₂.total (K.restriction (ComplexShape.embeddingUpNatAdd 1))
          (ComplexShape.up ℕ)).extend (ComplexShape.embeddingUpNatAdd 1) ⟶
          K.total (ComplexShape.up ℕ))
      (πK : K.total (ComplexShape.up ℕ) ⟶
        (K.X 0).extend (ComplexShape.embeddingUpNatAdd
          (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, 0⟩)))
      (ιL : (HomologicalComplex₂.total (L.restriction (ComplexShape.embeddingUpNatAdd 1))
          (ComplexShape.up ℕ)).extend (ComplexShape.embeddingUpNatAdd 1) ⟶
          L.total (ComplexShape.up ℕ))
      (πL : L.total (ComplexShape.up ℕ) ⟶
        (L.X 0).extend (ComplexShape.embeddingUpNatAdd
          (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, 0⟩)))
      (hcompK : ιK ≫ πK = 0) (hcompL : ιL ≫ πL = 0),
      (ShortComplex.mk ιK πK hcompK).ShortExact ∧
      (ShortComplex.mk ιL πL hcompL).ShortExact ∧
      HomologicalComplex.extendMap
          (HomologicalComplex₂.total.map
            (HomologicalComplex.restrictionMap φ (ComplexShape.embeddingUpNatAdd 1))
            (ComplexShape.up ℕ))
          (ComplexShape.embeddingUpNatAdd 1) ≫ ιL =
        ιK ≫ HomologicalComplex₂.total.map φ (ComplexShape.up ℕ) ∧
      HomologicalComplex₂.total.map φ (ComplexShape.up ℕ) ≫ πL =
        πK ≫ HomologicalComplex.extendMap (φ.f 0)
          (ComplexShape.embeddingUpNatAdd
            (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, 0⟩)) := by
  let e := ComplexShape.embeddingUpNatAdd 1
  let o := ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, 0⟩
  let eo := ComplexShape.embeddingUpNatAdd o
  obtain ⟨σ, hσr, hσl⟩ := colsSuccSign_exists
  obtain ⟨ιK, _, hιK, _⟩ := colsSuccι_exists K σ hσr hσl
  obtain ⟨πK, hπK0, hπKs⟩ := colsZeroπ_exists K
  obtain ⟨ιL, _, hιL, _⟩ := colsSuccι_exists L σ hσr hσl
  obtain ⟨πL, hπL0, hπLs⟩ := colsZeroπ_exists L
  obtain ⟨hcompK, hexK⟩ := colsSucc_degreewise_shortExact K σ ιK πK hιK hπK0 hπKs
  obtain ⟨hcompL, hexL⟩ := colsSucc_degreewise_shortExact L σ ιL πL hιL hπL0 hπLs
  have hcolC (p : ℕ) :
      (HomologicalComplex.restrictionMap φ e).f p ≫
        (HomologicalComplex.restrictionXIso L e (ComplexShape.embeddingUpNatAdd_f 1 p)).hom =
      (HomologicalComplex.restrictionXIso K e (ComplexShape.embeddingUpNatAdd_f 1 p)).hom ≫
        φ.f (p + 1) := by
    rw [HomologicalComplex.restrictionMap_f' φ e (ComplexShape.embeddingUpNatAdd_f 1 p)]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hcol (p q : ℕ) :
      ((HomologicalComplex.restrictionMap φ e).f p).f q ≫
        (HomologicalComplex.restrictionXIso L e
          (ComplexShape.embeddingUpNatAdd_f 1 p)).hom.f q =
      (HomologicalComplex.restrictionXIso K e
          (ComplexShape.embeddingUpNatAdd_f 1 p)).hom.f q ≫
        (φ.f (p + 1)).f q := by
    rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f]
    exact congrArg (fun α => α.f q) (hcolC p)
  have hι_nat :
      HomologicalComplex.extendMap
          (HomologicalComplex₂.total.map (HomologicalComplex.restrictionMap φ e)
            (ComplexShape.up ℕ)) e ≫ ιL =
        ιK ≫ HomologicalComplex₂.total.map φ (ComplexShape.up ℕ) := by
    ext n
    cases n with
    | zero =>
      exact (isZero_extend_X _ _ 0 fun _ ↦ by
        rw [ComplexShape.embeddingUpNatAdd_f]
        omega).eq_of_src _ _
    | succ m =>
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
        HomologicalComplex.extendMap_f _ e (ComplexShape.embeddingUpNatAdd_f 1 m)]
      rw [← cancel_epi ((HomologicalComplex₂.total (K.restriction e) (ComplexShape.up ℕ)).extendXIso e
        (ComplexShape.embeddingUpNatAdd_f 1 m)).inv]
      refine HomologicalComplex₂.total.hom_ext _ fun p q hp ↦ ?_
      have hdeg : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          (ComplexShape.up ℕ) ⟨p + 1, q⟩ = m + 1 := by
        have h1 := upNatTotalPi_eq (p + 1) q
        have h2 := upNatTotalPi_eq p q
        omega
      simp only [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex₂.ιTotal_map_assoc]
      conv_lhs =>
        rw [← HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ hp, hιL p q m,
          Linear.comp_units_smul, HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ hdeg,
          ← Category.assoc, hcol p q]
      conv_rhs =>
        rw [← HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ hp]
      conv_rhs =>
        arg 2
        rw [← Category.assoc]
      conv_rhs =>
        rw [← Category.assoc, hιK p q m, Linear.units_smul_comp,
          HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ hdeg, Category.assoc,
          HomologicalComplex₂.ιTotal_map, ← Category.assoc]
  have hπ_nat :
      HomologicalComplex₂.total.map φ (ComplexShape.up ℕ) ≫ πL =
        πK ≫ HomologicalComplex.extendMap (φ.f 0) eo := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    refine HomologicalComplex₂.total.hom_ext _ fun p q hp ↦ ?_
    cases p with
    | zero =>
      have heo : eo.f q = n := by
        have h1 := upNatTotalPi_eq 0 q
        simp only [eo, ComplexShape.embeddingUpNatAdd_f]
        omega
      have iso_inv_irrel {C : HomologicalComplex A (ComplexShape.up ℕ)}
          {h1 : eo.f q = n} :
          (C.extendXIso eo h1).inv = (C.extendXIso eo heo).inv := by
        have hh : h1 = heo := Subsingleton.elim _ _
        subst hh
        rfl
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
      conv_lhs =>
        rw [← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc, hπL0 q n hp,
          Linear.comp_units_smul, iso_inv_irrel]
      conv_rhs =>
        rw [← Category.assoc, hπK0 q n hp, Linear.units_smul_comp, iso_inv_irrel]
      simp only [HomologicalComplex.extendMap_f (φ.f 0) eo heo, Iso.inv_hom_id_assoc]
    | succ a =>
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
      conv_lhs =>
        rw [← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc,
          hπLs a q n hp, comp_zero]
      conv_rhs =>
        rw [← Category.assoc, hπKs a q n hp, zero_comp]
  exact ⟨ιK, πK, ιL, πL, hcompK, hcompL, hexK, hexL, hι_nat, hπ_nat⟩

/-- For a first-quadrant cochain bicomplex indexed by `ℕ × ℕ`, quasi-isomorphisms on every column
induce a quasi-isomorphism on total complexes. -/
@[blueprint "first_quadrant_upNat_total_quasi_iso"]
theorem firstQuadrantUpNatTotalQuasiIso
    {A : Type u} [Category.{v} A] [Abelian A]
    {K L : HomologicalComplex₂ A (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
    [TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)]
    [K.HasTotal (ComplexShape.up ℕ)] [L.HasTotal (ComplexShape.up ℕ)]
    (φ : K ⟶ L)
    (hφ : ∀ p : ℕ, QuasiIso (φ.f p)) :
    QuasiIso (HomologicalComplex₂.total.map φ (ComplexShape.up ℕ)) := by
  let e := ComplexShape.embeddingUpNatAdd 1
  let o := ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) ⟨0, 0⟩
  let eo := ComplexShape.embeddingUpNatAdd o
  -- Shape stays fixed. P n is homology of the extension by one, for every columnwise
  -- quasi-isomorphism of first-quadrant bicomplexes.
  have P : ∀ (n : ℕ)
      {X Y : HomologicalComplex₂ A (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
      [X.HasTotal (ComplexShape.up ℕ)] [Y.HasTotal (ComplexShape.up ℕ)]
      (ψ : X ⟶ Y) (hψ : ∀ p : ℕ, QuasiIso (ψ.f p)),
      IsIso (homologyMap (extendMap (HomologicalComplex₂.total.map ψ (ComplexShape.up ℕ)) e)
        n) := by
    intro n
    induction n with
    | zero =>
      refine fun {X Y : HomologicalComplex₂ A (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
          [X.HasTotal (ComplexShape.up ℕ)] [Y.HasTotal (ComplexShape.up ℕ)]
          (ψ : X ⟶ Y) (_hψ : ∀ p : ℕ, QuasiIso (ψ.f p)) => ?_
      apply isIso_homologyMap_extendMap_of_forall_ne
        (HomologicalComplex₂.total.map ψ (ComplexShape.up ℕ))
      intro j
      rw [ComplexShape.embeddingUpNatAdd_f]
      omega
    | succ n ih =>
      refine fun {X Y : HomologicalComplex₂ A (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
          [X.HasTotal (ComplexShape.up ℕ)] [Y.HasTotal (ComplexShape.up ℕ)]
          (ψ : X ⟶ Y) (hψ : ∀ p : ℕ, QuasiIso (ψ.f p)) => ?_
      have : HomologicalComplex₂.HasTotal (X.restriction e) (ComplexShape.up ℕ) :=
        firstQuadrantUpNatHasTotal (X.restriction e)
      have : HomologicalComplex₂.HasTotal (Y.restriction e) (ComplexShape.up ℕ) :=
        firstQuadrantUpNatHasTotal (Y.restriction e)
      have hTψ : ∀ p : ℕ, QuasiIso ((restrictionMap ψ e).f p) :=
        fun p => by simpa only [restrictionMap_f] using hψ (e.f p)
      have monoAll {X' Y' : HomologicalComplex₂ A (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
          [X'.HasTotal (ComplexShape.up ℕ)] [Y'.HasTotal (ComplexShape.up ℕ)]
          (χ : X' ⟶ Y') (hχ : ∀ p : ℕ, QuasiIso (χ.f p)) :
          Mono (homologyMap (HomologicalComplex₂.total.map χ (ComplexShape.up ℕ)) n) := by
        have : HomologicalComplex₂.HasTotal (X'.restriction e) (ComplexShape.up ℕ) :=
          firstQuadrantUpNatHasTotal (X'.restriction e)
        have : HomologicalComplex₂.HasTotal (Y'.restriction e) (ComplexShape.up ℕ) :=
          firstQuadrantUpNatHasTotal (Y'.restriction e)
        have hTχ : ∀ p : ℕ, QuasiIso ((restrictionMap χ e).f p) :=
          fun p => by simpa only [restrictionMap_f] using hχ (e.f p)
        obtain ⟨ιX, πX, ιY, πY, hcompX, hcompY, hexX, hexY, hsq₁, hsq₂⟩ :=
          colsSucc_naturality χ
        let S₁ : ShortComplex (HomologicalComplex A (ComplexShape.up ℕ)) :=
          ShortComplex.mk ιX πX hcompX
        let S₂ : ShortComplex (HomologicalComplex A (ComplexShape.up ℕ)) :=
          ShortComplex.mk ιY πY hcompY
        let φS : S₁ ⟶ S₂ := {
          τ₁ := extendMap (HomologicalComplex₂.total.map (restrictionMap χ e)
            (ComplexShape.up ℕ)) e
          τ₂ := HomologicalComplex₂.total.map χ (ComplexShape.up ℕ)
          τ₃ := extendMap (χ.f 0) eo
          comm₁₂ := hsq₁
          comm₂₃ := hsq₂ }
        have hleft : IsIso (homologyMap φS.τ₁ n) :=
          ih (restrictionMap χ e) hTχ
        have : QuasiIso φS.τ₃ :=
          (quasiIso_extendMap_iff (χ.f 0) eo).2 (hχ 0)
        have : IsIso (homologyMap φS.τ₁ n) := hleft
        exact HomologySequence.mono_homologyMap_τ₂ φS hexX hexY n
          (fun _ _ => inferInstance) inferInstance inferInstance
      obtain ⟨ιX, πX, ιY, πY, hcompX, hcompY, hexX, hexY, hsq₁, hsq₂⟩ :=
        colsSucc_naturality ψ
      let S₁ : ShortComplex (HomologicalComplex A (ComplexShape.up ℕ)) :=
        ShortComplex.mk ιX πX hcompX
      let S₂ : ShortComplex (HomologicalComplex A (ComplexShape.up ℕ)) :=
        ShortComplex.mk ιY πY hcompY
      let φS : S₁ ⟶ S₂ := {
        τ₁ := extendMap (HomologicalComplex₂.total.map (restrictionMap ψ e)
          (ComplexShape.up ℕ)) e
        τ₂ := HomologicalComplex₂.total.map ψ (ComplexShape.up ℕ)
        τ₃ := extendMap (ψ.f 0) eo
        comm₁₂ := hsq₁
        comm₂₃ := hsq₂ }
      have hmid : IsIso (homologyMap (HomologicalComplex₂.total.map ψ (ComplexShape.up ℕ)) n) := by
        have : IsIso (homologyMap φS.τ₁ n) := ih (restrictionMap ψ e) hTψ
        have : QuasiIso φS.τ₃ := (quasiIso_extendMap_iff (ψ.f 0) eo).2 (hψ 0)
        exact HomologySequence.isIso_homologyMap_τ₂ φS hexX hexY n
          (fun _ _ => inferInstance) inferInstance inferInstance
          (by
            rintro k rfl
            exact (mono_homologyMap_extendMap_iff
              (HomologicalComplex₂.total.map (restrictionMap ψ e) (ComplexShape.up ℕ))
              (ComplexShape.embeddingUpNatAdd_f 1 n)).2
              (monoAll (restrictionMap ψ e) hTψ))
      rw [← quasiIsoAt_iff_isIso_homologyMap] at hmid ⊢
      exact (quasiIsoAt_extendMap_iff
        (HomologicalComplex₂.total.map ψ (ComplexShape.up ℕ)) e
        (ComplexShape.embeddingUpNatAdd_f 1 n)).2 hmid
  refine (quasiIso_extendMap_iff (HomologicalComplex₂.total.map φ (ComplexShape.up ℕ)) e).1 ?_
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact P n φ hφ

end HodgeAtoms
