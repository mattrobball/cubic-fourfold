module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.scalar_sequence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.scalar_sequence

@[expose] public section

universe u v

variable {R : Type v} [CommRing R]

namespace HodgeAtoms.QuotientComponentProductData

variable {P : Type u} [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P}
  {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
  {hmul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}


/-- The coordinates of the scalar sequence are the original scalar maps. -/
@[simp] theorem scalarSequence_apply
    (d : QuotientComponentProductData G K J alg_mem hmul) (a : R) (n : ℕ) :
    TauCeti.ModuleTower.quotientsObjEquiv (K 0) (d.kernel_antitone 0) n
      ((d.scalarSequence a).val n) = d.scalar n a := by
  have h : (d.scalarSequence a).val n =
      (TauCeti.ModuleTower.quotientsObjEquiv (K 0) (d.kernel_antitone 0) n).symm (d.scalar n a) := by
    unfold scalarSequence
    exact TauCeti.ModuleTower.coe_limLift_apply _ _ _ a n
  exact (congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K 0) (d.kernel_antitone 0) n) h).trans
    ((TauCeti.ModuleTower.quotientsObjEquiv (K 0) (d.kernel_antitone 0) n).apply_symm_apply
      (d.scalar n a))

end HodgeAtoms.QuotientComponentProductData
