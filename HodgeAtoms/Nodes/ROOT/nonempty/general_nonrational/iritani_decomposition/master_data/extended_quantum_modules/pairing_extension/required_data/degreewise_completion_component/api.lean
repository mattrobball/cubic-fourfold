module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component

public section

open scoped DirectSum

universe u v

namespace HodgeAtoms

/-- A completion component is evaluation in the direct sum of the homogeneous limits. -/
@[blueprint "degreewise_completion_component_eq_apply"]
theorem degreewiseCompletionComponent_eq_apply
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ r : R, algebraMap R P r ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (x : degreewiseBulkCoordinateCompletion q) (w : ℤ) :
    type_of% (degreewiseCompletionComponent.eq_def q x w) :=
  degreewiseCompletionComponent.eq_def q x w

end HodgeAtoms
