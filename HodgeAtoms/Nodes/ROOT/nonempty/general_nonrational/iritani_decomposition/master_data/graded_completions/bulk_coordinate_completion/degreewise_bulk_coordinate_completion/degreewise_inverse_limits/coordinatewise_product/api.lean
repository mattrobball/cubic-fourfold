module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.coordinatewise_product
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.coordinatewise_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower_public.quotientTowerLimEquiv

public section

namespace HodgeAtoms.QuotientComponentProductData

/-- A coordinate of the product is the quotient product of the two coordinates. -/
theorem coordinatewiseProduct_apply
    {R P : Type*} [CommRing R] [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {algG : ∀ c : R, algebraMap R P c ∈ G 0}
    {mulG : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (D : QuotientComponentProductData G K J algG mulG) (u v : ℤ)
    (x : (D.quotientTower u).lim) (y : (D.quotientTower v).lim) (n : ℕ) :
    (D.quotientTowerLimEquiv (u + v) (D.coordinatewiseProduct u v x y)).1 n =
      D.product u v n ((D.quotientTowerLimEquiv u x).1 n) ((D.quotientTowerLimEquiv v y).1 n) := by
  exact (TauCeti.ModuleTower.quotientsObjEquiv (K (u + v))
    (D.kernel_antitone (u + v)) n).apply_symm_apply _

end HodgeAtoms.QuotientComponentProductData
