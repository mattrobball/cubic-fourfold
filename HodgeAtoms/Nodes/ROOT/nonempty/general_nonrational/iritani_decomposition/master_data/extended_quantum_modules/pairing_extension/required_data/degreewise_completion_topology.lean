module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import Mathlib.Topology.Order

@[expose] public section

open scoped DirectSum

universe u v

namespace HodgeAtoms

/-- The coarsest topology on `degreewiseBulkCoordinateCompletion qdata` for which every level-`n`
projection to the family of degree-`w` quotient components is continuous when that family is
given the discrete topology. -/
@[instance_reducible, blueprint "degreewise_completion_topology"]
noncomputable def degreewiseCompletionTopology
    {R : Type v} [CommRing R]
    {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (qdata : QuotientComponentProductData G K J alg_mem hmul) :
    TopologicalSpace (degreewiseBulkCoordinateCompletion qdata) :=
  ⨅ n : ℕ,
    TopologicalSpace.induced
      (fun (x : degreewiseBulkCoordinateCompletion qdata) (w : ℤ) =>
        (qdata.quotientTower w).limπ n (degreewiseCompletionComponent qdata x w))
      ⊥

end HodgeAtoms
