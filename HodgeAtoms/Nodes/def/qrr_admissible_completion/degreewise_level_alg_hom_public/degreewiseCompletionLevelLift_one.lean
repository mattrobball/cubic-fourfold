module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.scalar_sequence.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom

@[expose] public noncomputable section

open scoped DirectSum

universe u v w

namespace HodgeAtoms

variable {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
  {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
  (q : QuotientComponentProductData G K J alg_mem hmul) (n : ℕ)
  {N : Type w} [Ring N] [Algebra R N]







theorem degreewiseCompletionLevelLift_one (f : P →ₐ[R] N) (hf : ∀ x ∈ J n, f x = 0) :
    degreewiseCompletionLevelLift q n f.toLinearMap hf 1 = 1 := by
  have h1 : (1 : degreewiseBulkCoordinateCompletion q) =
      degreewiseCompletionOf q 0 (q.scalarSequence 1) := rfl
  rw [h1, degreewiseCompletionLevelLift_of q n f.toLinearMap hf 0 (q.scalarSequence 1)
    ⟨algebraMap R P 1, alg_mem 1⟩]
  · simp
  · exact (QuotientComponentProductData.scalarSequence_apply q 1 n).trans (q.scalar_mk n 1)



end HodgeAtoms
