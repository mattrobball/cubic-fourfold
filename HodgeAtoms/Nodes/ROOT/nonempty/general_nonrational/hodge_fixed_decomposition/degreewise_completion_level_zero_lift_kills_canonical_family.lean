module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.quotient_components_and_products
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.degreewiseCompletionLevelZeroLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.degreewiseCompletionLevelZeroLift.api

public section

universe u v w'

namespace HodgeAtoms

/-- Over arbitrary degreewise quotient data `q`, a linear map `L` underlying an algebra map
and vanishing at level `0` has a continuous level-zero lift to an algebra hom from the
degreewise completion, agreeing pointwise with the lift; moreover this hom kills the
canonical-map image of every member of a family `g` of raw elements killed by `L`. -/
@[blueprint "degreewise_completion_level_zero_lift_kills_canonical_family"]
theorem degreewiseCompletionLevelZeroLift_exists_continuousAlgHom_kills_canonicalMap_family
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    {N : Type w'} [Ring N] [Algebra R N] (L : P →ₗ[R] N)
    (hLexist : ∃ f : P →ₐ[R] N, f.toLinearMap = L)
    (hL : ∀ x ∈ J 0, L x = 0)
    {ι : Type*} (g : ι → P) (hg : ∀ i, L (g i) = 0) :
    ∃ E : degreewiseBulkCoordinateCompletion q →ₐ[R] N,
      (∀ x, E x = degreewiseCompletionLevelZeroLift q L hL x) ∧
        @Continuous (degreewiseBulkCoordinateCompletion q) N
          (degreewiseCompletionTopology q) ⊥ E ∧
        ∀ i, E (degreewiseCompletionCanonicalMap q (g i)) = 0 := by
  obtain ⟨E, hEeq, hEcont⟩ :=
    degreewiseCompletionLevelZeroLift_exists_continuousAlgHom q L hLexist hL
  refine ⟨E, hEeq, hEcont, fun i => ?_⟩
  rw [hEeq, degreewiseCompletionLevelZeroLift_canonicalMap]
  exact hg i

end HodgeAtoms
