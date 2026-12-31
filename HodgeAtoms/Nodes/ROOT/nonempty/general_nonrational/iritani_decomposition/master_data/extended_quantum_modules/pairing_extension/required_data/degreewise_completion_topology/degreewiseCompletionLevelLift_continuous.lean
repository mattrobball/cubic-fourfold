module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewiseCompletionLevelLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.level_lift_sum_rep

public section

open scoped DirectSum

universe u v w'

namespace HodgeAtoms

/-- A level-`n` lift of a linear map vanishing on `J n` is continuous from the degreewise
completion with its filtration topology to the target with the discrete topology: the lift
depends only on the simultaneous level-`n` projection, whose fibers are open. -/
theorem degreewiseCompletionLevelLift_continuous
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) (n : ℕ)
    {N : Type w'} [AddCommGroup N] [Module R N] (f : P →ₗ[R] N)
    (hf : ∀ x ∈ J n, f x = 0) :
    @Continuous (degreewiseBulkCoordinateCompletion q) N
      (degreewiseCompletionTopology q) ⊥ (degreewiseCompletionLevelLift q n f hf) := by
  classical
  let : TopologicalSpace (degreewiseBulkCoordinateCompletion q) :=
    degreewiseCompletionTopology q
  let : TopologicalSpace N := ⊥
  have : DiscreteTopology N := discreteTopology_bot N
  -- Components of a sum are sums of components.
  have hcomp_add : ∀ (x y : degreewiseBulkCoordinateCompletion q) (w : ℤ),
      degreewiseCompletionComponent q (x + y) w =
        degreewiseCompletionComponent q x w + degreewiseCompletionComponent q y w := by
    intro x y w
    simp only [degreewiseCompletionComponent_eq_apply]
    exact DFinsupp.add_apply _ _ _
  -- Hence components of a difference are differences of components.
  have hcomp_sub : ∀ (x y : degreewiseBulkCoordinateCompletion q) (w : ℤ),
      degreewiseCompletionComponent q (x - y) w =
        degreewiseCompletionComponent q x w - degreewiseCompletionComponent q y w := by
    intro x y w
    have hadd := hcomp_add (x - y) y w
    rw [sub_add_cancel] at hadd
    rw [hadd]
    simp
  -- The simultaneous level-`n` projection is continuous into the discrete product.
  have htrunc_cont : @Continuous (degreewiseBulkCoordinateCompletion q)
      (∀ w : ℤ, (q.quotientTower w).obj (Opposite.op n))
      (degreewiseCompletionTopology q) ⊥
      (fun x w => (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) := by
    rw [degreewiseCompletionTopology_eq_iInf]
    exact continuous_iInf_dom (i := n) continuous_induced_dom
  -- Equal level-`n` projections give equal lifts, via the difference and zero representatives.
  have hfactor : ∀ x y : degreewiseBulkCoordinateCompletion q,
      (fun x w => (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) x =
        (fun x w => (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) y →
      degreewiseCompletionLevelLift q n f hf x =
        degreewiseCompletionLevelLift q n f hf y := by
    intro x y hxy
    have hcomp : ∀ w : ℤ,
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q (x - y) w) = 0 := by
      intro w
      have hw : (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w) =
          (q.quotientTower w).limπ n (degreewiseCompletionComponent q y w) :=
        congrFun hxy w
      rw [hcomp_sub, map_sub, hw, sub_self]
    have hzero : degreewiseCompletionLevelLift q n f hf (x - y) = 0 := by
      have hz := degreewiseCompletionLevelLift_eq_sum_rep q (x - y) (fun _ => 0)
        (n := n) (m := n) (by
          intro w
          have h0 : (degreewiseCompletionComponent q (x - y) w).val n = 0 := by
            have h := hcomp w
            rw [TauCeti.ModuleTower.limπ_apply] at h
            exact h
          rw [h0]
          exact (map_zero _).trans (Submodule.Quotient.mk_zero _).symm) (le_refl n) f hf
      simpa using hz
    rw [map_sub] at hzero
    exact eq_of_sub_eq_zero hzero
  -- Hence every fiber of the lift is a union of open projection fibers.
  refine continuous_discrete_rng.mpr fun b => ?_
  have heq : (degreewiseCompletionLevelLift q n f hf) ⁻¹' {b} =
      ⋃ x ∈ (degreewiseCompletionLevelLift q n f hf) ⁻¹' {b},
        (fun x w => (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⁻¹'
          {(fun x w => (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · intro hy
      exact ⟨y, hy, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      rw [hfactor y x hxy]
      exact hx
  rw [heq]
  refine isOpen_biUnion fun x _ => ?_
  exact @IsOpen.preimage _ _ (degreewiseCompletionTopology q) ⊥ _
    htrunc_cont _ (by trivial)

end HodgeAtoms
