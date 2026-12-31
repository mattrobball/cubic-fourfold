module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.level_lift_sum_rep
import HodgeAtoms.Blueprint.Attr

public section

open scoped DirectSum Classical

universe u v w'

namespace HodgeAtoms

/-- The level-`n` lift of `f` vanishes on an element all of whose degree
components vanish at level `n`: the zero representatives compute the lift by
`degreewiseCompletionLevelLift_eq_sum_rep`. This is the level-`n` form of
`degreewiseCompletionLevelZeroLift_eq_zero_of_limπ`, with the quotient data
`Q` kept abstract so the application does not unfold concrete projections. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.level_lift_eq_zero_of_forall_limπ"]
theorem degreewiseCompletionLevelLift_eq_zero_of_forall_limπ
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (Q : QuotientComponentProductData G K J alg_mem hmul)
    {N : Type w'} [AddCommGroup N] [Module R N] {n : ℕ}
    (f : P →ₗ[R] N) (hf : ∀ x ∈ J n, f x = 0)
    (x : degreewiseBulkCoordinateCompletion Q)
    (hx : ∀ w : ℤ, (Q.quotientTower w).limπ n (degreewiseCompletionComponent Q x w) = 0) :
    degreewiseCompletionLevelLift Q n f hf x = 0 := by
  classical
  have hr : ∀ w : ℤ,
      TauCeti.ModuleTower.quotientsObjEquiv (K w) (Q.kernel_antitone w) n
          ((degreewiseCompletionComponent Q x w).val n) =
        Submodule.Quotient.mk (0 : G w) := by
    intro w
    have hw := hx w
    rw [TauCeti.ModuleTower.limπ_apply] at hw
    have h := congrArg
      (TauCeti.ModuleTower.quotientsObjEquiv (K w) (Q.kernel_antitone w) n) hw
    rw [h]
    exact (map_zero _).trans (Submodule.Quotient.mk_zero _).symm
  rw [degreewiseCompletionLevelLift_eq_sum_rep Q x (fun w => (0 : G w)) hr
    (le_refl n) f hf]
  simp

end HodgeAtoms
