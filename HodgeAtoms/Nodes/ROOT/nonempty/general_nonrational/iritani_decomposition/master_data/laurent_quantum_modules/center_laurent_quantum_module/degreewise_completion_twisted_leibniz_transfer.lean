module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.degreewise_completion_separately_continuous_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule.bulk_free_coordinates_dense.continuous_operations

public section

open scoped Topology

universe u v

namespace HodgeAtoms

/-- The twisted product rule for a continuous linear endomorphism of a degreewise
completion, checked on raw pairs, extends to all completed pairs. -/
@[blueprint "degreewise_completion_twisted_leibniz_transfer"]
theorem degreewiseCompletionTwistedLeibnizTransfer
    {R : Type v} [CommRing R]
    {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (L : (degreewiseBulkCoordinateCompletion q) →ₗ[R]
      (degreewiseBulkCoordinateCompletion q))
    (τ : (degreewiseBulkCoordinateCompletion q) →ₐ[R]
      (degreewiseBulkCoordinateCompletion q))
    (hL : @Continuous _ _ (degreewiseCompletionTopology q)
      (degreewiseCompletionTopology q) L)
    (hτ : @Continuous _ _ (degreewiseCompletionTopology q)
      (degreewiseCompletionTopology q) τ)
    (hraw : ∀ x y : P,
      L (degreewiseCompletionCanonicalMap q x * degreewiseCompletionCanonicalMap q y) =
        L (degreewiseCompletionCanonicalMap q x) * degreewiseCompletionCanonicalMap q y +
          τ (degreewiseCompletionCanonicalMap q x) *
            L (degreewiseCompletionCanonicalMap q y)) :
    ∀ f g : degreewiseBulkCoordinateCompletion q,
      L (f * g) = L f * g + τ f * L g := by
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion q) :=
    degreewiseCompletionTopology q
  haveI : ContinuousAdd (degreewiseBulkCoordinateCompletion q) :=
    (@degreewiseCompletionContinuousOperations R _ P _ _ _ _ _ _ _ q
      (degreewiseBulkCoordinateCompletion q) (AlgCat.isRing _) (AlgCat.isAlgebra _) _
      rfl HEq.rfl).1
  obtain ⟨hmul_left, hmul_right⟩ := degreewiseCompletionSeparatelyContinuousMul q
  obtain ⟨hT2, hdense⟩ := degreewiseCompletionDenseRange q
  haveI : T2Space (degreewiseBulkCoordinateCompletion q) := hT2
  have hdense' : DenseRange (degreewiseCompletionCanonicalMap q) := hdense
  have stepA : ∀ (y : P) (f : degreewiseBulkCoordinateCompletion q),
      L (f * degreewiseCompletionCanonicalMap q y) =
        L f * degreewiseCompletionCanonicalMap q y +
          τ f * L (degreewiseCompletionCanonicalMap q y) := by
    intro y f
    have heq := hdense'.equalizer
      (g := fun t => L (t * degreewiseCompletionCanonicalMap q y))
      (h := fun t => L t * degreewiseCompletionCanonicalMap q y +
        τ t * L (degreewiseCompletionCanonicalMap q y))
      (hL.comp (hmul_right _))
      (((hmul_right _).comp hL).add ((hmul_right _).comp hτ))
      (by funext x; exact hraw x y)
    exact congrFun heq f
  intro f g
  have heq := hdense'.equalizer
    (g := fun t => L (f * t))
    (h := fun t => L f * t + τ f * L t)
    (hL.comp (hmul_left f))
    ((hmul_left _).add ((hmul_left _).comp hL))
    (by funext y; exact stepA y f)
  exact congrFun heq g

end HodgeAtoms
