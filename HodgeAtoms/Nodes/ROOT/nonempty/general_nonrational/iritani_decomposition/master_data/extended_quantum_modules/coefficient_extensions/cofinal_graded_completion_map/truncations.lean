module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degreewise_completion_alg_hom

public section

open scoped DirectSum
open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The quotient projections in all degrees and levels determine a completed element. -/
theorem degreewiseCompletion_ext_of_limπ
    {R P : Type} [CommRing R] [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg : ∀ a : R, algebraMap R P a ∈ G 0}
    {mul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (q : QuotientComponentProductData G K J alg mul)
    {x y : degreewiseBulkCoordinateCompletion q}
    (h : ∀ w n,
      (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w) =
      (q.quotientTower w).limπ n (degreewiseCompletionComponent q y w)) : x = y := by
  apply DFinsupp.ext
  intro w
  exact (q.quotientTower w).lim_ext (h w)

section EventualDegreewiseProjection




end EventualDegreewiseProjection



end HodgeAtoms
