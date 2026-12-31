module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.has_bulk_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_degree_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api

public section

open CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "BulkIdx[" d "]" =>
  (({n : {n : ℕ // 0 < n} // Even (d n)} →₀ ℕ) ×
    Finset {n : {n : ℕ // 0 < n} // Odd (d n)})

/-- An element of the completed algebra whose nonzero coefficients all have total degree `w` lies
in the degree `w` part of the bigrading. -/
theorem mem_iSup_grading_of_coefficients (r : ℤ)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ} :
    let laur := blowupLaurent ℂ r
    letI := laur.commRing
    letI := laur.algebra
    ∀ (data : ConeBulkCompletionData ℂ laur.carrier laur.grading M degM wt d)
      {A : AlgCat.{0} ℂ} (h : A = coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading]
      (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)
      (_ : IsActualConeBulkStructure data (eqToIso h).toAlgEquiv grading 𝒜 F)
      (w : ℤ) (x : A)
      (_ : ∀ (β : M) (ν : ({n : {n : ℕ // 0 < n} // Even (d n)} →₀ ℕ) ×
          Finset {n : {n : ℕ // 0 < n} // Odd (d n)}) (m : ℕ) (k : ℤ),
        laur.presentation.coefficient m k
          (coneBulkCoefficient data β ν ((eqToIso h).toAlgEquiv x)) ≠ 0 →
        degM β + k * (if Even r then -2 else -1) +
          (ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
            ∑ n ∈ ν.2, (2 - (d n.val : ℤ))) + 2 * (m : ℤ) = w),
      x ∈ ⨆ p : ZMod 2, grading (w, p) := by
  classical
  intro laur
  letI : CommRing laur.carrier := laur.commRing
  letI : Algebra ℂ laur.carrier := laur.algebra
  intro data A h grading _ 𝒜 F hG w x hx
  let e := (eqToIso h).toAlgEquiv
  let comp : ℤ × ZMod 2 → A := fun i =>
    ((DirectSum.decompose grading x i : grading i) : A)
  let S := (DirectSum.decompose grading x).support
  have hsum : ∑ i ∈ S, comp i = x := by
    simpa [comp, S] using DirectSum.sum_support_decompose grading x
  let idxDeg : M → BulkIdx[d] → ℕ → ℤ → ℤ := fun b nu j k =>
    (j : ℤ) * 2 + k * (if Even r then (-2 : ℤ) else -1) + degM b +
      (CountableSuperPolynomialAlgebra.monomialBidegree d nu).1
  let idxPar : BulkIdx[d] → ZMod 2 := fun nu =>
    (CountableSuperPolynomialAlgebra.monomialBidegree d nu).2
  have hweight : ∀ (b : M) (nu : BulkIdx[d]) (j : ℕ) (k : ℤ),
      idxDeg b nu j k =
        degM b + k * (if Even r then (-2 : ℤ) else -1) +
          (nu.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
            ∑ n ∈ nu.2, (2 - (d n.val : ℤ))) + 2 * (j : ℤ) := by
    intro b nu j k
    have hdef := CountableSuperPolynomialAlgebra.monomialBidegree_def d nu
    dsimp only [idxDeg]
    rw [hdef]
    ring
  have hcoef_zero : ∀ (i : ℤ × ZMod 2) (b : M) (nu : BulkIdx[d]) (j : ℕ) (k : ℤ),
      i.1 ≠ idxDeg b nu j k ∨ i.2 ≠ idxPar nu →
      laur.presentation.coefficient j k (coneBulkCoefficient data b nu (e (comp i))) = 0 := by
    intro i b nu j k hneq
    have hcomp_i : comp i ∈ grading (i.1, i.2) := by
      have h : ((DirectSum.decompose grading x i : grading i) : A) ∈ grading i :=
        SetLike.coe_mem _
      simpa [comp] using h
    by_contra hne
    have hrec := coeff_condition_of_mem_grading (r := r) (M := M) (degM := degM)
      (wt := wt) (d := d) (data := data) e grading 𝒜 F hG hcomp_i b nu j k hne
    rcases hneq with hdeg | hpar
    · exact hdeg hrec.1.symm
    · exact hpar hrec.2.symm
  have hzero : ∀ i ∈ S, i.1 ≠ w → comp i = 0 := by
    intro i hiS hiw
    refine e.injective ?_
    rw [map_zero e]
    refine coneBulkCoefficient_separation data (e (comp i)) ?_
    intro b nu
    refine laur.presentation.eq_zero_of_coefficient _ ?_
    intro j k
    by_cases hsame : i = (idxDeg b nu j k, idxPar nu)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hsame
      have hxcoef : laur.presentation.coefficient j k
          (coneBulkCoefficient data b nu (e x)) = 0 := by
        by_contra hne
        have hrec := hx b nu j k hne
        have hWw : idxDeg b nu j k = w := (hweight b nu j k).trans hrec
        exact hiw (h1.trans hWw)
      have hsumcoef : laur.presentation.coefficient j k
          (coneBulkCoefficient data b nu (e x)) =
          ∑ t ∈ S, laur.presentation.coefficient j k
            (coneBulkCoefficient data b nu (e (comp t))) := by
        rw [← hsum]
        rw [map_sum, map_sum, map_sum]
      have hsingle : (∑ t ∈ S, laur.presentation.coefficient j k
            (coneBulkCoefficient data b nu (e (comp t)))) =
          laur.presentation.coefficient j k
            (coneBulkCoefficient data b nu (e (comp i))) := by
        refine Finset.sum_eq_single i ?_ ?_
        · intro t htS hti
          refine hcoef_zero t b nu j k ?_
          by_cases ht1 : t.1 = idxDeg b nu j k
          · right
            intro ht2
            exact hti (Prod.ext (ht1.trans h1.symm) (ht2.trans h2.symm))
          · exact Or.inl ht1
        · intro hiS'
          exact absurd hiS hiS'
      have hsumzero : (∑ t ∈ S, laur.presentation.coefficient j k
            (coneBulkCoefficient data b nu (e (comp t)))) = 0 := by
        rw [← hsumcoef]
        exact hxcoef
      rw [← hsingle]
      exact hsumzero
    · refine hcoef_zero i b nu j k ?_
      by_cases h1 : i.1 = idxDeg b nu j k
      · right
        intro h2
        exact hsame (Prod.ext h1 h2)
      · exact Or.inl h1
  rw [← hsum]
  refine Submodule.sum_mem (⨆ p : ZMod 2, grading (w, p)) ?_
  intro i hiS
  by_cases hiw : i.1 = w
  · have hmem : comp i ∈ grading (i.1, i.2) := by
      have h : ((DirectSum.decompose grading x i : grading i) : A) ∈ grading i :=
        SetLike.coe_mem _
      simpa [comp] using h
    have hmem_w : comp i ∈ grading (w, i.2) := by
      simpa [hiw] using hmem
    exact Submodule.mem_iSup_of_mem i.2 hmem_w
  · rw [hzero i hiS hiw]
    exact Submodule.zero_mem _

end HodgeAtoms
