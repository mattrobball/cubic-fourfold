module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.quotient_components_and_products
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower_public.quotientTower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits

public section

universe u v

variable {R : Type v} [CommRing R]

namespace HodgeAtoms.QuotientComponentProductData

variable {P : Type u} [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P}
  {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
  {hmul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}

/-- A representative of a compatible inverse-limit element at a higher level also represents
it at every lower level. -/
@[blueprint "quotient_representative_compatibility"]
theorem representative_compatibility (d : QuotientComponentProductData G K J alg_mem hmul) (w : ℤ)
    (xlim : (d.quotientTower w).lim) {n m : ℕ} (hnm : n ≤ m) (g : G w)
    (hg : TauCeti.ModuleTower.quotientsObjEquiv (K w) (d.kernel_antitone w) m (xlim.val m) =
      Submodule.Quotient.mk g) :
    TauCeti.ModuleTower.quotientsObjEquiv (K w) (d.kernel_antitone w) n (xlim.val n) =
      Submodule.Quotient.mk g := by
  induction m, hnm using Nat.le_induction with
  | base => exact hg
  | succ k _ ih =>
    apply ih
    have hlim := d.degreewise_inverse_limits.1 w xlim k
    rw [← hlim, hg, d.transition_mk]

end HodgeAtoms.QuotientComponentProductData
