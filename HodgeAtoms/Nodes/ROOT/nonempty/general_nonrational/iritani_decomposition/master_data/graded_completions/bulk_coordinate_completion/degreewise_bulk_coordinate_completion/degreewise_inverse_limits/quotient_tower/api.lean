module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower_public.quotientTower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower_public.quotientTowerLimEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower_public.transition_eq_factor
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower_public.quotientTower
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower_public.quotientTowerLimEquiv
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower_public.transition_eq_factor

public section

namespace HodgeAtoms.QuotientComponentProductData

variable {R P : Type*} [CommRing R] [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {algG : ∀ c : R, algebraMap R P c ∈ G 0}
  {mulG : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}

/-- The limit equivalence applies the quotient object equivalence at each coordinate. -/
theorem quotientTowerLimEquiv_apply
    (D : QuotientComponentProductData G K J algG mulG) (w : ℤ)
    (x : (D.quotientTower w).lim) (n : ℕ) :
    (D.quotientTowerLimEquiv w x).1 n =
      TauCeti.ModuleTower.quotientsObjEquiv (K w) (D.kernel_antitone w) n (x.1 n) := by
  rfl

/-- A quotient transition transports the higher coordinate of the limit to the lower one. -/
theorem quotientTowerLimEquiv_factor
    (D : QuotientComponentProductData G K J algG mulG) (w : ℤ)
    (x : (D.quotientTower w).lim) {i j : ℕ} (hij : i ≤ j) :
    Submodule.factor (D.kernel_antitone w hij) ((D.quotientTowerLimEquiv w x).1 j) =
      (D.quotientTowerLimEquiv w x).1 i := by
  rw [quotientTowerLimEquiv_apply, quotientTowerLimEquiv_apply]
  exact (TauCeti.ModuleTower.quotientsObjEquiv_transitionOfLE (K w)
    (D.kernel_antitone w) hij (x.1 j)).symm.trans
    (congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K w) (D.kernel_antitone w) i)
      ((D.quotientTower w).transitionOfLE_coe_lim x hij))

end HodgeAtoms.QuotientComponentProductData
