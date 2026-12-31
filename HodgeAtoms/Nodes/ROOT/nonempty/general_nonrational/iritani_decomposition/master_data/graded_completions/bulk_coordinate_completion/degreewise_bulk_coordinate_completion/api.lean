module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion

public section

open scoped DirectSum

universe u v

namespace HodgeAtoms

/-- An algebra scalar in the completion is the degree-zero scalar sequence. -/
@[blueprint "degreewise_bulk_coordinate_completion_algebra_map"]
theorem degreewiseBulkCoordinateCompletion_algebraMap
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ r : R, algebraMap R P r ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (r : R) :
    algebraMap R (degreewiseBulkCoordinateCompletion q) r =
      DirectSum.of (fun w => ↥((q.quotientTower w).lim)) 0 (q.scalarSequence r) :=
  Eq.refl _

end HodgeAtoms
