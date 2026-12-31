module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower

@[expose] public section

universe u v

variable {R : Type v} [CommRing R]

namespace HodgeAtoms.QuotientComponentProductData

variable {P : Type u} [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P}
  {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
  {hmul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}


/-- The transition maps of `d` coincide with the canonical quotient maps `Submodule.factor`. -/
theorem transition_eq_factor (d : QuotientComponentProductData G K J alg_mem hmul)
    (w : ℤ) {m n : ℕ} (hnm : n ≤ m) :
    d.transition w m n hnm = Submodule.factor (d.kernel_antitone w hnm) := by
  ext x
  exact d.transition_mk w m n hnm x



end HodgeAtoms.QuotientComponentProductData
