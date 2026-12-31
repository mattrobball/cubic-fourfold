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



/-- For each degree `w`, the tower of `R`-modules formed from the quotient modules `G w ⧸ K w n`
and the canonical quotient transition maps (which agree with `d.transition`). -/
@[blueprint "quotient_component_product_data_quotient_tower"]
noncomputable def quotientTower (d : QuotientComponentProductData G K J alg_mem hmul) (w : ℤ) :
    TauCeti.ModuleTower.{u} R :=
  TauCeti.ModuleTower.quotients (K w) (d.kernel_antitone w)


end HodgeAtoms.QuotientComponentProductData
