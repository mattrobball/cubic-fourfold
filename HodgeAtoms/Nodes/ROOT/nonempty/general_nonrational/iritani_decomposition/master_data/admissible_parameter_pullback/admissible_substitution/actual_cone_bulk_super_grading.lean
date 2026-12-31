module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading.raw_membership_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure

public section

open scoped DirectSum TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

attribute [local irreducible] coneBulkPureTensorSpan bulkSuperParityEquiv
attribute [local irreducible] degreewiseLimitIn degreewiseCompletionComponent
attribute [local irreducible] degreewiseCompletionCanonicalMap natBulkGenerator
attribute [local irreducible] CountableSuperPolynomialAlgebra.homogeneousComponent
attribute [local irreducible] degreewiseBulkCoordinateCompletion

/-- Any algebra `A` isomorphic via `e` to the degreewise completed algebra of a cone-bulk
completion package carries a `ℤ × ZMod 2` supercommutative ring grading `grading`, a `ZMod 2`
algebra grading `𝒜`, and a level filtration `F` of two-sided ideals satisfying `IsActualConeBulkStructure`, with each
canonical bulk coordinate `b_k` homogeneous of bidegree `(2 - d k, d k)`. -/
@[blueprint "actual_cone_bulk_super_grading"]
theorem actualConeBulkSuperGrading_exists
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data) :
    ∃ (st : Σ (grading : ℤ × ZMod 2 → Submodule R A) (_ : GradedRing grading)
        (_ : @SupercommutativeAlgebra R _ A _ _ grading _)
        (𝒜 : ZMod 2 → Submodule R A) (_ : GradedAlgebra 𝒜),
        ℕ → Ideal A),
      (∀ n : ℕ, (st.2.2.2.2.2 n).IsTwoSided) ∧
      IsActualConeBulkStructure data e st.1 st.2.2.2.1 st.2.2.2.2.2 ∧
      ∀ (k : {a : ℕ // 0 < a}) (bk : A),
        e bk = degreewiseCompletionCanonicalMap data.quotData
          (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k) →
        bk ∈ st.1 (2 - (d k : ℤ), (d k : ZMod 2)) := by
  have raw := coneBulkCompletion_parity_split data
  obtain ⟨st, hTwoSided, hActual, hRaw⟩ := actualConeBulkStructure_existsOfParity data e raw.1
  refine ⟨st, hTwoSided, hActual, ?_⟩
  intro k bk hbk
  obtain ⟨hDegree, hParity⟩ := raw.2 k
  exact hRaw (2 - (d k : ℤ)) (d k : ZMod 2) (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k) hDegree hParity bk hbk

end HodgeAtoms.BlowupCoefficientRings
