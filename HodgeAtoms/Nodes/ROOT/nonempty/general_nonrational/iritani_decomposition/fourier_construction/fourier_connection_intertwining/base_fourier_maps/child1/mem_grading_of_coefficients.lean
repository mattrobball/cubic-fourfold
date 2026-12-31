module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.cone_bulk_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.parity_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.structure_facts

public section

open scoped DirectSum
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false

local notation "Pos" => {a : ℕ // 0 < a}
local notation "BulkIdx[" d "]" =>
  (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})

/-- If every nonzero Laurent coefficient of a cone-bulk element `x` has total degree `w` and
parity `p`, then `x` lies in the bidegree-`(w, p)` piece of an actual cone-bulk structure. -/
theorem mem_grading_of_laurentCoefficients
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ} :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ (data : ConeBulkCompletionData ℂ laur.carrier laur.grading M degM wt d)
      {A : Type} [Ring A] [Algebra ℂ A]
      (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading]
      (parity : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)
      (hG : IsActualConeBulkStructure data e grading parity F)
      (w : ℤ) (p : ZMod 2) (x : A)
      (hx : ∀ (b : M) (nu : BulkIdx[d]) (j : ℕ) (k : ℤ),
        laur.presentation.coefficient j k (coneBulkCoefficient data b nu (e x)) ≠ 0 →
          (j : ℤ) * 2 + k * du + degM b +
            (CountableSuperPolynomialAlgebra.monomialBidegree d nu).1 = w ∧
          (CountableSuperPolynomialAlgebra.monomialBidegree d nu).2 = p),
      x ∈ grading (w, p) := by
  classical
  letI : CommRing laur.carrier := laur.commRing
  letI : Algebra ℂ laur.carrier := laur.algebra
  intro data A _ _ e grading _ parity F hG w p x hx
  let comp : ℤ × ZMod 2 → A := fun i =>
    ((DirectSum.decompose grading x i : grading i) : A)
  let S := (DirectSum.decompose grading x).support
  have hsum : ∑ i ∈ S, comp i = x := by
    simpa [comp, S] using DirectSum.sum_support_decompose grading x
  have hcoef_zero : ∀ (i : ℤ × ZMod 2) (b : M) (nu : BulkIdx[d]) (j : ℕ) (k : ℤ),
      i.1 ≠ (j : ℤ) * 2 + k * du + degM b +
          (CountableSuperPolynomialAlgebra.monomialBidegree d nu).1 ∨
        i.2 ≠ (CountableSuperPolynomialAlgebra.monomialBidegree d nu).2 →
      laur.presentation.coefficient j k (coneBulkCoefficient data b nu (e (comp i))) = 0 := by
    intro i b nu j k hneq
    have hcomp_i : comp i ∈ grading (i.1, i.2) := by
      have h : ((DirectSum.decompose grading x i : grading i) : A) ∈ grading i :=
        SetLike.coe_mem _
      simpa [comp] using h
    have hmem_iSup : comp i ∈ (⨆ q : ZMod 2, grading (i.1, q)) :=
      Submodule.mem_iSup_of_mem i.2 hcomp_i
    have hdeg_zero : ∀ u : ℤ, u ≠ i.1 →
        degreewiseCompletionComponent data.quotData (e (comp i)) u = 0 :=
      component_eq_zero_of_mem_grading hG hmem_iSup
    rcases hneq with hdeg | hpar
    · let v : ℤ := i.1 - degM b -
        (CountableSuperPolynomialAlgebra.monomialBidegree d nu).1
      have hcoe : coneBulkCoefficient data b nu (e (comp i)) ∈ laur.grading v :=
        coneBulkCoefficient_mem_of_degree data i.1 (e (comp i)) hdeg_zero b nu
      have hne : v ≠ (j : ℤ) * 2 + k * du := by
        intro h
        apply hdeg
        dsimp only [v] at h
        rw [← h]
        ring
      let y : laur.grading v := ⟨_, hcoe⟩
      have h := laur.presentation.coefficient_eq_zero j k v
        ((laur.presentation.degreeEquiv v).symm y) hne
      rwa [LinearEquiv.apply_symm_apply] at h
    · have hcompPar : comp i ∈ parity i.2 :=
        IsActualConeBulkStructure.grading_le data e grading parity F hG
          i.1 i.2 (comp i) hcomp_i
      have hbideg : (CountableSuperPolynomialAlgebra.monomialBidegree d nu).2 =
          (nu.2.card : ZMod 2) := by
        simpa using congrArg Prod.snd
          (CountableSuperPolynomialAlgebra.monomialBidegree_def d nu)
      have hmb : ((nu.2.card : ℕ) : ZMod 2) ≠ i.2 := by
        intro h
        exact hpar (hbideg.trans h).symm
      rw [coneBulkCoefficient_eq_zero_of_mem_parity data e grading parity F hG
        hcompPar b nu hmb, map_zero]
  have hzero : ∀ i ∈ S, i ≠ (w, p) → comp i = 0 := by
    intro i hiS hiwp
    refine e.injective ?_
    rw [map_zero e]
    refine coneBulk_eq_of_laurentCoefficient laur data (e (comp i)) 0 ?_
    intro b nu j k
    have hRHS : laur.presentation.coefficient j k
        (coneBulkCoefficient data b nu 0) = 0 := by
      rw [map_zero (coneBulkCoefficient data b nu),
        map_zero (laur.presentation.coefficient j k)]
    rw [hRHS]
    by_cases hneq : i.1 ≠ (j : ℤ) * 2 + k * du + degM b +
          (CountableSuperPolynomialAlgebra.monomialBidegree d nu).1 ∨
        i.2 ≠ (CountableSuperPolynomialAlgebra.monomialBidegree d nu).2
    · exact hcoef_zero i b nu j k hneq
    · push_neg at hneq
      obtain ⟨heq1, heq2⟩ := hneq
      have hxcoef : laur.presentation.coefficient j k
          (coneBulkCoefficient data b nu (e x)) = 0 := by
        by_contra hne
        have hrec := hx b nu j k hne
        by_cases h1 : i.1 = w
        · have h2 : i.2 ≠ p := fun h2 => hiwp (Prod.ext h1 h2)
          exact h2 (heq2.trans hrec.2)
        · exact h1 (heq1.trans hrec.1)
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
          by_cases h1 : t.1 = i.1
          · right
            intro h2eq
            exact hti (Prod.ext h1 (h2eq.trans heq2.symm))
          · left
            intro hteq
            exact h1 (hteq.trans heq1.symm)
        · intro hiS'
          exact absurd hiS hiS'
      have hsumzero : (∑ t ∈ S, laur.presentation.coefficient j k
            (coneBulkCoefficient data b nu (e (comp t)))) = 0 := by
        rw [← hsumcoef]
        exact hxcoef
      rw [← hsingle]
      exact hsumzero
  by_cases hwp : (w, p) ∈ S
  · have hsum_single : ∑ i ∈ S, comp i = comp (w, p) := by
      refine Finset.sum_eq_single (w, p) ?_ ?_
      · intro i hiS hiwp
        exact hzero i hiS hiwp
      · intro hnot
        exact absurd hwp hnot
    have hxeq : x = comp (w, p) := hsum.symm.trans hsum_single
    rw [hxeq]
    exact SetLike.coe_mem _
  · have hsum_zero : ∑ i ∈ S, comp i = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hiS
      exact hzero i hiS (fun h => hwp (h ▸ hiS))
    have hx0 : x = 0 := hsum.symm.trans hsum_zero
    rw [hx0]
    exact Submodule.zero_mem _

end HodgeAtoms
