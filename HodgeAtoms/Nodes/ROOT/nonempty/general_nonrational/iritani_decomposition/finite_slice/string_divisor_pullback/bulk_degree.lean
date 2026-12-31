module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading.cone_bulk_parity_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.completion_component_alg_hom

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.BlowupCoefficientRings

/-- The coordinate corresponding to a canonical bulk generator has the prescribed bidegree. -/
theorem canonicalBulk_mem_grading
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
    {GS : ℤ → Submodule R S} {M : Type} [AddCommMonoid M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (grading : ℤ × ZMod 2 → Submodule R A) (𝒜 : ZMod 2 → Submodule R A) (F : ℕ → Ideal A)
    (hG : IsActualConeBulkStructure data e grading 𝒜 F)
    (k : {a : ℕ // 0 < a}) (x : A)
    (hx : e x = degreewiseCompletionCanonicalMap data.quotData
      (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k)) :
    x ∈ grading (2 - (d k : ℤ), (d k : ZMod 2)) := by
  obtain ⟨hg, hp⟩ := (coneBulkCompletion_parity_split data).2 k
  have hc := degreewiseCompletionCanonicalMap_of_mem data.quotData (2 - (d k : ℤ)) ⟨_, hg⟩
  dsimp only [Subtype.coe_mk] at hc
  refine (hG.1 _ _ x).mpr ?_
  rw [hx]
  constructor
  · intro u hu
    rw [degreewiseCompletionComponent_eq_apply, hc]
    exact DirectSum.of_eq_of_ne _ _ _ hu
  intro w n
  by_cases hw : w = 2 - (d k : ℤ)
  · subst w
    refine ⟨⟨_, hg⟩, hp, ?_⟩
    rw [degreewiseCompletionComponent_eq_apply, hc]
    exact congrArg _ (DirectSum.of_eq_same _ _)
  · refine ⟨0, zero_mem _, ?_⟩
    rw [degreewiseCompletionComponent_eq_apply, hc]
    have h0 : ∀ y, (DirectSum.of (fun i => ↥((data.quotData.quotientTower i).lim))
        (2 - (d k : ℤ)) y) w = 0 := fun y => DirectSum.of_eq_of_ne _ _ _ hw
    refine (congrArg _ (h0 _)).trans ?_
    simp only [map_zero]
    exact (map_zero _).symm

end HodgeAtoms.BlowupCoefficientRings
