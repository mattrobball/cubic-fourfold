module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewiseCompletionLevelLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.representative_compatibility

public section

open scoped DirectSum Classical

universe u v w

namespace HodgeAtoms

/-- The level-`n` lift of an `R`-linear map `f` vanishing on `J n` sends `x` to `f` of the sum of
representatives, at any level `m` above `n`, of the finitely many nonzero degree components of `x`. -/
@[blueprint "cone_bulk_level_lift_sum_rep"]
theorem degreewiseCompletionLevelLift_eq_sum_rep
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (Q : QuotientComponentProductData G K J alg_mem hmul)
    (x : degreewiseBulkCoordinateCompletion Q) {m : ℕ} (r : ∀ w : ℤ, G w)
    (hr : ∀ w : ℤ,
      TauCeti.ModuleTower.quotientsObjEquiv (K w) (Q.kernel_antitone w) m
          ((degreewiseCompletionComponent Q x w).val m) =
        Submodule.Quotient.mk (r w))
    {n : ℕ} (hnm : n ≤ m)
    {T : Type w} [AddCommGroup T] [Module R T] (f : P →ₗ[R] T) (hf : ∀ y ∈ J n, f y = 0) :
    degreewiseCompletionLevelLift Q n f hf x =
      f (∑ i ∈ (show ⨁ j : ℤ, ↥((Q.quotientTower j).lim) from x).support, (r i : P)) := by
  classical
  have hxsum : x = ∑ i ∈ (show ⨁ j : ℤ, ↥((Q.quotientTower j).lim) from x).support,
      degreewiseCompletionOf Q i (degreewiseCompletionComponent Q x i) := by
    have hterm : ∀ i : ℤ, degreewiseCompletionOf Q i (degreewiseCompletionComponent Q x i) =
        DirectSum.of (fun j => ↥((Q.quotientTower j).lim)) i
          ((show ⨁ j : ℤ, ↥((Q.quotientTower j).lim) from x) i) := by
      intro i
      rw [degreewiseCompletionComponent_eq_apply]
      exact DirectSum.lof_eq_of R ℤ _ i _
    simp only [hterm]
    exact (DirectSum.sum_support_of _).symm
  have hterm : ∀ i : ℤ,
      degreewiseCompletionLevelLift Q n f hf
          (degreewiseCompletionOf Q i (degreewiseCompletionComponent Q x i)) = f (r i : P) := by
    intro i
    exact degreewiseCompletionLevelLift_of Q n f hf i _ (r i)
      (Q.representative_compatibility i _ hnm (r i) (hr i))
  calc degreewiseCompletionLevelLift Q n f hf x
      = ∑ i ∈ (show ⨁ j : ℤ, ↥((Q.quotientTower j).lim) from x).support,
          degreewiseCompletionLevelLift Q n f hf
            (degreewiseCompletionOf Q i (degreewiseCompletionComponent Q x i)) := by
        conv_lhs => rw [hxsum]
        rw [map_sum]
    _ = ∑ i ∈ (show ⨁ j : ℤ, ↥((Q.quotientTower j).lim) from x).support, f (r i : P) :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = f (∑ i ∈ (show ⨁ j : ℤ, ↥((Q.quotientTower j).lim) from x).support, (r i : P)) :=
        (map_sum f _ _).symm

end HodgeAtoms
