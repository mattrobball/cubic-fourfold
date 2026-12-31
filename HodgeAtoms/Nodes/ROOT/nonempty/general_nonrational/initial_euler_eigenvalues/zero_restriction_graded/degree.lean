module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_mem_grade
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.zero_restriction_graded.degree.level_lift_mem

public section

namespace HodgeAtoms.BlowupCoefficientRings

/-- Under an algebra isomorphism `e` from `A` to a cone-bulk completion for which the bigrading
of `A` is the actual one, the restriction to `Q = b = 0` sends an element of degree `w` (any
parity) into the degree-`w` piece of the coefficient algebra. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.zero_restriction_graded.degree"]
theorem coneBulkZeroRestriction_mem_grading_of_degree
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (grading : ℤ × ZMod 2 → Submodule R A) (𝒜 : ZMod 2 → Submodule R A)
    (F : ℕ → Ideal A) (hstruct : IsActualConeBulkStructure data e grading 𝒜 F)
    (w : ℤ) (x : A) (hx : x ∈ ⨆ p : ZMod 2, grading (w, p)) :
    coneBulkZeroRestriction data (e x) ∈ GS w := by
  have hG : ∀ y ∈ data.grading w, coneBulkConstantTerm R S M d y ∈ GS w := by
    intro y hy
    have h := coneTensorCoefficient_mem_grade R S GS M degM wt d data w 0 (0, ∅) y hy
    have hb : (CountableSuperPolynomialAlgebra.monomialBidegree d (0, ∅)).1 = 0 := by
      simp [CountableSuperPolynomialAlgebra.monomialBidegree]
    simp only [map_zero, hb, sub_zero] at h
    exact h
  refine Submodule.iSup_induction (fun p : ZMod 2 => grading (w, p))
    (motive := fun z => coneBulkZeroRestriction data (e z) ∈ GS w) hx ?_ ?_ ?_
  · intro p z hz
    have hvan := (((isActualConeBulkStructure_iff data e grading 𝒜 F).mp hstruct).1 w p z).mp hz
    exact degreewiseCompletionLevelLift_mem_of_component data.quotData 0
      (coneBulkConstantTerm R S M d) (coneBulkConstantTerm_eq_zero_of_mem data 0) (e z) w hvan.1
      (GS w) hG
  · rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  · intro y z hy hz
    rw [map_add, map_add]
    exact Submodule.add_mem _ hy hz

end HodgeAtoms.BlowupCoefficientRings
