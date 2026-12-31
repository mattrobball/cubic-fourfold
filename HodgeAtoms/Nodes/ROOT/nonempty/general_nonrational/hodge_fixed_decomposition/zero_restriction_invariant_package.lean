module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.cone_bulk_zero_restriction_continuous_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_linear_substitution_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction.api

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- For cone-bulk completion data whose weight is positive off zero, the zero restriction of the
completed algebra is a continuous algebra homomorphism to the discrete coefficient ring, and it
kills every bulk generator. -/
theorem coneBulkZeroRestriction_exists_continuousAlgHom
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
    {GS : ℤ → Submodule R S} {M : Type} [AddCommMonoid M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {k : ℕ // 0 < k} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (hwt : ∀ q : M, q ≠ 0 → 0 < wt q) :
    ∃ E : coneBulkCompletedAlgebra data →ₐ[R] S,
      @Continuous (coneBulkCompletedAlgebra data) S
          (degreewiseCompletionTopology data.quotData) ⊥ E ∧
        (∀ y, coneBulkZeroRestriction data y = E y) ∧
        ∀ k : {k : ℕ // 0 < k},
          E (degreewiseCompletionCanonicalMap data.quotData
            (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k)) = 0 := by
  obtain ⟨E, hc, he, hk⟩ :=
    coneBulkConstantTerm_levelZeroLift_exists_continuousAlgHom data hwt
  exact ⟨E, hc, fun y => (LinearMap.congr_fun (coneBulkZeroRestriction_def data) y).trans
    (he y).symm, hk⟩

/-- For any cone-bulk completion data with weight positive off zero, the zero restriction read
through an identification `A = coneBulkCompletedAlgebra data` is unchanged by an algebra
endomorphism which is continuous, fixes the joint kernel of the bulk derivatives, and is a linear
substitution on the bulk coordinates. -/
theorem coneBulkZeroRestrictionOfEq_linearSubstitution_of_generators
    {S : Type} [CommRing S] [Algebra ℂ S]
    {GS : ℤ → Submodule ℂ S} {C : Type} [AddCommMonoid C]
    {degC : C →+ ℤ} {wt : C →+ ℝ} {d : {k : ℕ // 0 < k} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS C degC wt d)
    (hwt : ∀ q : C, q ≠ 0 → 0 < wt q)
    {A : AlgCat.{0} ℂ} (hA : A = coneBulkCompletedAlgebra data)
    {τ : TopologicalSpace A} (hτ : HEq τ (degreewiseCompletionTopology data.quotData))
    {z a : A} {Q : C → A} {b : {k : ℕ // 0 < k} → A}
    {g : {k : ℕ // 0 < k} → coneBulkCompletedAlgebra data} (hbg : HEq b g)
    (hg : ∀ k, g k = degreewiseCompletionCanonicalMap data.quotData
      (((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] natBulkGenerator ℂ d k))
    (ops : @LaurentConeBulkOperators A _ _ τ _ _ d z a Q b)
    {L : ℕ} (j : Fin (L + 1) → {k : ℕ // 0 < k})
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) (hj : Function.Injective j)
    (σ : A →ₐ[ℂ] A) (hσcont : @Continuous A A τ τ σ)
    (hσfix : ∀ y : A, (∀ k, ops.bulkDerivative k y = 0) → σ y = y)
    (hσb : ∀ k, σ (b k) = bulkLinearSubstitution b j M k) (x : A) :
    coneBulkZeroRestrictionOfEq data hA (σ x) = coneBulkZeroRestrictionOfEq data hA x := by
  obtain ⟨E, hc, he, hk⟩ := coneBulkZeroRestriction_exists_continuousAlgHom data hwt
  have hkill : ∀ k, E (g k) = 0 := fun k => (congrArg E (hg k)).trans (hk k)
  rw [coneBulkZeroRestrictionOfEq_def, coneBulkZeroRestrictionOfEq_def, he, he]
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  exact zeroRestriction_linearSubstitution_transport hA hτ hbg
    ops j M hj σ hσcont hσfix hσb E hc hkill x

end HodgeAtoms
