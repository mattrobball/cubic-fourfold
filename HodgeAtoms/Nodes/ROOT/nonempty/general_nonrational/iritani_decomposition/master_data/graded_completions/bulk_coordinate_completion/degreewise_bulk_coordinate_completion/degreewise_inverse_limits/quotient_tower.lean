module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.quotient_components_and_products
public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient

@[expose] public section

universe u v

variable {R : Type v} [CommRing R]

namespace HodgeAtoms.QuotientComponentProductData

variable {P : Type u} [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P}
  {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
  {hmul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}

/-- For each degree `w`, the kernel submodules `K w n` form a decreasing family. -/
theorem kernel_antitone (d : QuotientComponentProductData G K J alg_mem hmul) (w : ℤ) :
    Antitone (K w) := fun _ _ hmn x hx => by
  rw [d.kernel_iff] at hx ⊢
  induction hmn with
  | refl => exact hx
  | @step k _ ih => exact ih (d.descending k hx)




end HodgeAtoms.QuotientComponentProductData
