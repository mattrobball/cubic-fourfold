module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower_public.quotientTower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower_public.transition_eq_factor

public section

universe u v

variable {R : Type v} [CommRing R]

namespace HodgeAtoms.QuotientComponentProductData

variable {P : Type u} [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P}
  {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
  {hmul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}

@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.scalar_sequence"]
noncomputable def scalarSequence (d : QuotientComponentProductData G K J alg_mem hmul) :
    R →ₗ[R] (d.quotientTower 0).lim := by
  let f : ∀ n, R →ₗ[R] ((d.quotientTower 0).obj (Opposite.op n)) :=
    fun n =>
      (TauCeti.ModuleTower.quotientsObjEquiv (K 0) (d.kernel_antitone 0) n).symm.toLinearMap.comp
        (d.scalar n)
  have hf : ∀ n, (d.quotientTower 0).transition n ∘ₗ f (n + 1) = f n := by
    intro n
    apply LinearMap.ext
    intro a
    refine (TauCeti.ModuleTower.transition_quotientsObjEquiv_symm (K 0) (d.kernel_antitone 0) n
      (d.scalar (n + 1) a)).trans ?_
    exact congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K 0) (d.kernel_antitone 0) n).symm <| by
      rw [← d.transition_eq_factor 0 (Nat.le_succ n)]
      exact d.transition_scalar (n + 1) n (Nat.le_succ n) a
  exact (d.quotientTower 0).limLift f hf


end HodgeAtoms.QuotientComponentProductData
