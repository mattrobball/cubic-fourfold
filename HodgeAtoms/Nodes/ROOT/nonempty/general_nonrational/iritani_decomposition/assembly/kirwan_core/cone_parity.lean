module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.parity_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.structure_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation

public section

open scoped DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The parity decomposition of a completed cone has the exterior-cardinality sign rule. -/
theorem coneBulkParitySubgroups
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d) :
    ∃ 𝒜 : ZMod 2 → AddSubgroup (coneBulkCompletedAlgebra data),
      (∀ (s t : ZMod 2) (x y : coneBulkCompletedAlgebra data), x ∈ 𝒜 s → y ∈ 𝒜 t →
        y * x = (-1) ^ (s.val * t.val) * (x * y)) ∧
      ∀ (s : ZMod 2) (x : coneBulkCompletedAlgebra data),
        (∀ β ν, coneBulkCoefficient data β ν x ≠ 0 → (ν.2.card : ZMod 2) = s) → x ∈ 𝒜 s := by
  let A := ↥(coneBulkCompletedAlgebra data)
  let e : A ≃ₐ[ℂ] A := AlgEquiv.refl
  obtain ⟨⟨grading, hRing, hSuper, 𝒜, hGraded, F⟩, _, hActual, _⟩ :=
    actualConeBulkSuperGrading_exists data e
  let : GradedRing grading := hRing
  let : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration.SupercommutativeAlgebra A grading := hSuper
  let : GradedAlgebra 𝒜 := hGraded
  change IsActualConeBulkStructure data e grading 𝒜 F at hActual
  refine ⟨fun p => (𝒜 p).toAddSubgroup, ?_, ?_⟩
  · intro s t x y hx hy
    rw [Nat.mul_comm]
    exact IsActualConeBulkStructure.supercommute data e grading 𝒜 F hActual t s y x hy hx
  intro p x hx
  change x ∈ 𝒜 p
  -- Recover the homogeneous summand by the same coefficient separation as
  -- mem_parity_of_coefficient_support, now using support of a single element.
  classical
  have hsum : x = ∑ i : ZMod 2, ((DirectSum.decompose 𝒜 x i : 𝒜 i) : A) := by
    refine (DirectSum.sum_support_decompose 𝒜 x).symm.trans
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_)
    rw [DFinsupp.notMem_support_iff.mp hi, ZeroMemClass.coe_zero]
  have hcoef : ∀ (i : ZMod 2) (c : M) (mb), ((mb.2.card : ℕ) : ZMod 2) ≠ i →
      coneBulkCoefficient data c mb (e (DirectSum.decompose 𝒜 x i : 𝒜 i)) = 0 :=
    fun i c mb h => coneBulkCoefficient_eq_zero_of_mem_parity data e grading 𝒜 F hActual
      (SetLike.coe_mem _) c mb h
  have hzero : ∀ i : ZMod 2, i ≠ p → ((DirectSum.decompose 𝒜 x i : 𝒜 i) : A) = 0 := by
    intro i hi
    refine e.injective ((coneBulkCoefficient_separation data _ fun c mb => ?_).trans
      (map_zero e).symm)
    by_cases h : ((mb.2.card : ℕ) : ZMod 2) = i
    · have h0 : coneBulkCoefficient data c mb (e x) = 0 :=
        Classical.byContradiction fun hn => hi (h.symm.trans (hx c mb hn))
      rw [hsum, map_sum, map_sum, Finset.sum_eq_single i
        (fun l _ hl => hcoef l c mb fun h' => hl (h'.symm.trans h))
        (fun hi' => absurd (Finset.mem_univ i) hi')] at h0
      exact h0
    · exact hcoef i c mb h
  rw [hsum, Finset.sum_eq_single p (fun i _ hi => hzero i hi)
    (fun hp => absurd (Finset.mem_univ p) hp)]
  exact SetLike.coe_mem _

end HodgeAtoms
