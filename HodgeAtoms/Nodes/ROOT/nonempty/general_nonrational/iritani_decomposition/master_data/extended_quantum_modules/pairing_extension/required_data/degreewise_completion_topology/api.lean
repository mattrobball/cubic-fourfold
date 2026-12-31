module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology

public section

open scoped DirectSum

universe u v

namespace HodgeAtoms

/-- The filtration topology on the degreewise completion is the infimum, over all levels `n`, of
the topology induced by the simultaneous level-`n` projection to all homogeneous quotients,
with the discrete topology on the target. -/
@[blueprint "degreewise_completion_topology_eq_iInf"]
theorem degreewiseCompletionTopology_eq_iInf
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) :
    type_of% (degreewiseCompletionTopology.eq_def q) :=
  degreewiseCompletionTopology.eq_def q

end HodgeAtoms
