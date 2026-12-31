module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.degreewise_completion_separately_continuous_mul

public section

namespace HodgeAtoms

universe u v

/-- The canonical image of a central element is central in the degreewise completion. -/
theorem degreewiseCompletion_canonical_central
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (c : P) (hc : ∀ p : P, c * p = p * c)
    (x : degreewiseBulkCoordinateCompletion q) :
    degreewiseCompletionCanonicalMap q c * x = x * degreewiseCompletionCanonicalMap q c := by
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion q) :=
    degreewiseCompletionTopology q
  haveI : T2Space (degreewiseBulkCoordinateCompletion q) :=
    (degreewiseCompletionDenseRange q).1
  have hdense : Dense (Set.range (degreewiseCompletionCanonicalMap q)) :=
    (degreewiseCompletionDenseRange q).2
  have h := degreewiseCompletionSeparatelyContinuousMul q
  refine congrFun (Continuous.ext_on hdense (h.1 (degreewiseCompletionCanonicalMap q c))
    (h.2 (degreewiseCompletionCanonicalMap q c)) ?_) x
  rintro _ ⟨p, rfl⟩
  change degreewiseCompletionCanonicalMap q c * degreewiseCompletionCanonicalMap q p =
    degreewiseCompletionCanonicalMap q p * degreewiseCompletionCanonicalMap q c
  rw [← map_mul, ← map_mul, hc]

end HodgeAtoms
