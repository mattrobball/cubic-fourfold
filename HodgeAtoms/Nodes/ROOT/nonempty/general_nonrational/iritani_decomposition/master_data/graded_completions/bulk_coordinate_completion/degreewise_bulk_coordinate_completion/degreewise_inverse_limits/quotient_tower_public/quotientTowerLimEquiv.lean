module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower_public.quotientTower

@[expose] public section

universe u v

variable {R : Type v} [CommRing R]

namespace HodgeAtoms.QuotientComponentProductData

variable {P : Type u} [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P}
  {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
  {hmul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}




/-- The canonical `R`-linear equivalence identifying `(d.quotientTower w).lim` with a submodule
of the product `∀ n : ℕ, G w ⧸ K w n` via `TauCeti.ModuleTower.quotientsObjEquiv`. -/
noncomputable def quotientTowerLimEquiv (d : QuotientComponentProductData G K J alg_mem hmul)
    (w : ℤ) :
    (d.quotientTower w).lim ≃ₗ[R]
      ((d.quotientTower w).lim.map
        (LinearEquiv.piCongrRight
          (TauCeti.ModuleTower.quotientsObjEquiv (K w) (d.kernel_antitone w))).toLinearMap) :=
  (LinearEquiv.piCongrRight
    (TauCeti.ModuleTower.quotientsObjEquiv (K w) (d.kernel_antitone w))).submoduleMap
    (d.quotientTower w).lim

end HodgeAtoms.QuotientComponentProductData
