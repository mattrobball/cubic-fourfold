module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits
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








theorem degreewiseCompletionLevelLift_mul (f : P →ₐ[R] N) (hf : ∀ x ∈ J n, f x = 0)
    (x y : degreewiseBulkCoordinateCompletion q) :
    degreewiseCompletionLevelLift q n f.toLinearMap hf (x * y) =
      degreewiseCompletionLevelLift q n f.toLinearMap hf x *
        degreewiseCompletionLevelLift q n f.toLinearMap hf y := by
  induction x using degreewiseCompletion_induction with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hadd a b ha hb => rw [add_mul, map_add, map_add, add_mul, ha, hb]
  | hof a x =>
    induction y using degreewiseCompletion_induction with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hadd b c hb hc => rw [mul_add, map_add, map_add, mul_add, hb, hc]
    | hof b y =>
      obtain ⟨g, hg⟩ := degreewiseCompletion_exists_rep q n a x
      obtain ⟨h, hh⟩ := degreewiseCompletion_exists_rep q n b y
      rw [degreewiseCompletionOf_mul, degreewiseCompletionLevelLift_of q n _ hf a x g hg,
        degreewiseCompletionLevelLift_of q n _ hf b y h hh,
        degreewiseCompletionLevelLift_of q n _ hf (a + b) (q.coordinatewiseProduct a b x y)
          ⟨(g : P) * h, hmul a b g h⟩]
      · simp
      · rw [q.degreewise_inverse_limits.2.1 a b x y n, hg, hh, q.product_mk]


end HodgeAtoms
