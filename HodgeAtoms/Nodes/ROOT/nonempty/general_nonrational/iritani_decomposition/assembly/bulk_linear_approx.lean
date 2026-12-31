module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_completion_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.api
import Mathlib.Tactic

public section

open scoped TensorProduct DirectSum
open HodgeAtoms
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

/-- Every element of a degreewise completion admits a polynomial approximation at any fixed
truncation level. -/
theorem exists_canonicalMap_approx
    {R : Type*} [CommRing R] {P : Type*} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (y : degreewiseBulkCoordinateCompletion q) (N : ℕ) :
    ∃ p : P, ∀ w : ℤ,
      (q.quotientTower w).limπ N (degreewiseCompletionComponent q y w) =
        (q.quotientTower w).limπ N
          (degreewiseCompletionComponent q (degreewiseCompletionCanonicalMap q p) w) := by
  classical
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion q) :=
    degreewiseCompletionTopology q
  have hdense : Dense (Set.range (degreewiseCompletionCanonicalMap q)) :=
    (degreewiseCompletionDenseRange q).2
  let fN : degreewiseBulkCoordinateCompletion q → (w : ℤ) → (q.quotientTower w).obj (Opposite.op N) :=
    fun x w => (q.quotientTower w).limπ N (degreewiseCompletionComponent q x w)
  letI : TopologicalSpace ((w : ℤ) → (q.quotientTower w).obj (Opposite.op N)) := ⊥
  haveI : DiscreteTopology ((w : ℤ) → (q.quotientTower w).obj (Opposite.op N)) :=
    discreteTopology_bot _
  have htop : degreewiseCompletionTopology q ≤ TopologicalSpace.induced fN ⊥ := by
    rw [degreewiseCompletionTopology_eq_iInf q]
    exact iInf_le _ N
  have hcont : Continuous fN := continuous_iff_le_induced.mpr htop
  have hpre : IsOpen (fN ⁻¹' {fN y}) :=
    (isOpen_discrete ({fN y} : Set ((w : ℤ) → (q.quotientTower w).obj (Opposite.op N)))).preimage hcont
  obtain ⟨z, ⟨p, rfl⟩, hz⟩ := hdense.exists_mem_open hpre ⟨y, rfl⟩
  refine ⟨p, fun w => ?_⟩
  have he : fN (degreewiseCompletionCanonicalMap q p) = fN y := hz
  exact (congrFun he w).symm

end HodgeAtoms
