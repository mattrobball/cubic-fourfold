module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Prime

public section

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every homogeneous ideal in a finite-variable polynomial ring over `ℂ` has finitely many
homogeneous generators. -/
@[blueprint "HodgeAtoms.projectiveSubschemeFiniteHomogeneousGenerators"]
theorem projectiveSubschemeFiniteHomogeneousGenerators
    {σ : Type*} [Fintype σ] (I : Ideal (MvPolynomial σ ℂ))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ ℂ)) :
    ∃ s : Finset (MvPolynomial σ ℂ),
      Ideal.span (↑s : Set (MvPolynomial σ ℂ)) = I ∧
        ∀ f ∈ s, ∃ d : Nat, MvPolynomial.IsHomogeneous f d := by
  classical
  letI : IsNoetherianRing ℂ := by
    rw [isNoetherianRing_iff_ideal_fg]
    intro J
    rcases J.eq_bot_or_top with hJ | hJ
    · rw [hJ]
      exact ⟨∅, by simp⟩
    · rw [hJ]
      exact ⟨{1}, by simp⟩
  obtain ⟨t, ht⟩ := I.fg_of_isNoetherianRing
  let s : Finset (MvPolynomial σ ℂ) :=
    t.biUnion fun f =>
      (Finset.range (f.totalDegree + 1)).image fun d => MvPolynomial.homogeneousComponent d f
  refine ⟨s, ?_, ?_⟩
  · apply le_antisymm
    · apply Ideal.span_le.2
      intro f hf
      rcases Finset.mem_biUnion.mp hf with ⟨g, hg, hfg⟩
      rcases Finset.mem_image.mp hfg with ⟨d, _, rfl⟩
      exact MvPolynomial.homogeneousComponent_mem_of_mem hI (ht ▸ Ideal.subset_span hg) d
    · rw [← ht]
      apply Ideal.span_le.2
      intro f hf
      have hsum :
          (∑ d ∈ Finset.range (f.totalDegree + 1), MvPolynomial.homogeneousComponent d f) = f :=
          MvPolynomial.sum_homogeneousComponent f
      rw [← hsum]
      apply Submodule.sum_mem
      intro d hd
      apply Ideal.subset_span
      apply Finset.mem_coe.mpr
      apply Finset.mem_biUnion.mpr
      refine ⟨f, hf, ?_⟩
      apply Finset.mem_image.mpr
      exact ⟨d, hd, rfl⟩
  · intro f hf
    rcases Finset.mem_biUnion.mp hf with ⟨g, _, hfg⟩
    rcases Finset.mem_image.mp hfg with ⟨d, _, rfl⟩
    exact ⟨d, MvPolynomial.homogeneousComponent_isHomogeneous d g⟩

end HodgeAtoms
