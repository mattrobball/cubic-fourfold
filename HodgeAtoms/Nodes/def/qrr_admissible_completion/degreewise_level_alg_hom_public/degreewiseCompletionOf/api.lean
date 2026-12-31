module

public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf

public section

namespace HodgeAtoms

open scoped DirectSum

universe u v

variable {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
  {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
  (q : QuotientComponentProductData G K J alg_mem hmul)

/-- The inclusion into the degreewise completion is the direct-sum inclusion. -/
theorem degreewiseCompletionOf_apply (w : ℤ) (x : (q.quotientTower w).lim) :
    degreewiseCompletionOf q w x = DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w x := by
  exact DirectSum.lof_eq_of R ℤ (fun u => ↥((q.quotientTower u).lim)) w x

end HodgeAtoms
