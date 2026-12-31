module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import Mathlib.Topology.Algebra.Ring.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range

public section

universe u v

namespace HodgeAtoms

/-- If the carrier and topology of a topological `R`-algebra `T` are those of a degreewise
graded completion of quotient-component-product data, then `T` is Hausdorff (`T2Space`).
This transports the Hausdorff part of `degreewiseCompletionDenseRange` across the
identifications; it uses no Laurent, cone-and-bulk, or complex-algebra data. -/
@[blueprint "HodgeAtoms.bulkFreeSubstitutionActualT2"]
theorem bulkFreeSubstitutionActualT2
    {R : Type v} [CommRing R]
    {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (qdata : QuotientComponentProductData G K J alg_mem hmul)
    {T : Type u} [Ring T] [Algebra R T] [TopologicalSpace T]
    (hA : (degreewiseBulkCoordinateCompletion qdata : AlgCat R) = AlgCat.of R T)
    (hτ : HEq ‹TopologicalSpace T› (degreewiseCompletionTopology qdata)) :
    T2Space T := by
  have hT2 := (degreewiseCompletionDenseRange qdata).1
  have hc : (degreewiseBulkCoordinateCompletion qdata : Type u) = T :=
    congrArg (fun X : AlgCat R => (X : Type u)) hA
  subst hc
  have hτ' := eq_of_heq hτ
  rw [hτ']
  exact hT2

end HodgeAtoms
