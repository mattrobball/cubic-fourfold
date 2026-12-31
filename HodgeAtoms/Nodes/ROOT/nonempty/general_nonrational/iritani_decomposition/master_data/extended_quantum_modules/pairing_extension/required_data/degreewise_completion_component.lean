module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion

@[expose] public section

open scoped DirectSum

universe u v

namespace HodgeAtoms

/-- The coordinate of a completed element in one homogeneous inverse limit. -/
@[blueprint "degreewise_completion_component"]
noncomputable def degreewiseCompletionComponent
    {R : Type v} [CommRing R]
    {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (qdata : QuotientComponentProductData G K J alg_mem hmul)
    (x : degreewiseBulkCoordinateCompletion qdata) (w : ℤ) : (qdata.quotientTower w).lim :=
  (show ⨁ i : ℤ, ↥((qdata.quotientTower i).lim) from x) w

end HodgeAtoms
