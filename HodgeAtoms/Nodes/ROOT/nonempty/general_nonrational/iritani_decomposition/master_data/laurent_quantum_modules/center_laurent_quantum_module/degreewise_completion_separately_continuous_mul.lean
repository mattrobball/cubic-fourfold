module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits

public section

open scoped DirectSum Classical Topology

universe u v

namespace HodgeAtoms

/-- Multiplication on a degreewise completion is continuous in each argument separately
for the filtration topology. -/
@[blueprint "degreewise_completion_separately_continuous_mul"]
theorem degreewiseCompletionSeparatelyContinuousMul
    {R : Type v} [CommRing R]
    {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) :
    (∀ a : degreewiseBulkCoordinateCompletion q,
      @Continuous (degreewiseBulkCoordinateCompletion q)
        (degreewiseBulkCoordinateCompletion q)
        (degreewiseCompletionTopology q) (degreewiseCompletionTopology q)
        (fun x => a * x)) ∧
    (∀ a : degreewiseBulkCoordinateCompletion q,
      @Continuous (degreewiseBulkCoordinateCompletion q)
        (degreewiseBulkCoordinateCompletion q)
        (degreewiseCompletionTopology q) (degreewiseCompletionTopology q)
        (fun x => x * a)) := by
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion q) :=
    degreewiseCompletionTopology q
  letI : ∀ w : ℤ, AddCommGroup ↥((q.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  let trunc (n : ℕ) (x : degreewiseBulkCoordinateCompletion q) (w : ℤ) :=
    (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)
  have hcomp_add : ∀ (x y : degreewiseBulkCoordinateCompletion q) (w : ℤ),
      degreewiseCompletionComponent q (x + y) w =
        degreewiseCompletionComponent q x w + degreewiseCompletionComponent q y w := by
    intro x y w
    simp only [degreewiseCompletionComponent_eq_apply]
    exact DFinsupp.add_apply _ _ _
  have htrunc_add : ∀ (n : ℕ) (x y : degreewiseBulkCoordinateCompletion q),
      trunc n (x + y) = trunc n x + trunc n y := by
    intro n x y
    funext w
    show (q.quotientTower w).limπ n (degreewiseCompletionComponent q (x + y) w) =
      (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w) +
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q y w)
    rw [hcomp_add, map_add]
  have htrunc_sub : ∀ (n : ℕ) (x y : degreewiseBulkCoordinateCompletion q),
      trunc n (x - y) = trunc n x - trunc n y := by
    intro n x y
    funext w
    change (q.quotientTower w).limπ n (degreewiseCompletionComponent q (x - y) w) =
      (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w) -
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q y w)
    rw [← map_sub]
    congr 1
  have hcomp_zero : ∀ w : ℤ,
      degreewiseCompletionComponent q (0 : degreewiseBulkCoordinateCompletion q) w = 0 := by
    intro w
    simp only [degreewiseCompletionComponent_eq_apply]
    exact DFinsupp.zero_apply w
  have htrunc_zero : ∀ n : ℕ, trunc n (0 : degreewiseBulkCoordinateCompletion q) = 0 := by
    intro n
    funext w
    show (q.quotientTower w).limπ n
        (degreewiseCompletionComponent q (0 : degreewiseBulkCoordinateCompletion q) w) = 0
    rw [hcomp_zero, map_zero]
  have htrunc_sum : ∀ (n : ℕ) (s : Finset ℤ)
      (f : ℤ → degreewiseBulkCoordinateCompletion q),
      trunc n (∑ i ∈ s, f i) = ∑ i ∈ s, trunc n (f i) := by
    intro n s f
    induction s using Finset.induction with
    | empty => simp [htrunc_zero n]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, htrunc_add, ih]
  have hcompOf_same : ∀ (s : ℤ) (t : (q.quotientTower s).lim),
      degreewiseCompletionComponent q (degreewiseCompletionOf q s t) s = t := by
    intro s t
    rw [degreewiseCompletionComponent_eq_apply]
    show (show ⨁ w : ℤ, ↥((q.quotientTower w).lim)
      from degreewiseCompletionOf q s t) s = t
    change (DirectSum.of (fun w => ↥((q.quotientTower w).lim)) s t) s = t
    exact DirectSum.of_eq_same (β := fun w => ↥((q.quotientTower w).lim)) s t
  have hcompOf_ne : ∀ {s w : ℤ} (hw : w ≠ s) (t : (q.quotientTower s).lim),
      degreewiseCompletionComponent q (degreewiseCompletionOf q s t) w = 0 := by
    intro s w hw t
    rw [degreewiseCompletionComponent_eq_apply]
    show (show ⨁ w' : ℤ, ↥((q.quotientTower w').lim)
      from degreewiseCompletionOf q s t) w = 0
    change (DirectSum.of (fun w' => ↥((q.quotientTower w').lim)) s t) w = 0
    exact DirectSum.of_eq_of_ne (β := fun w' => ↥((q.quotientTower w').lim)) s w t hw
  have htruncOf_zero : ∀ (n : ℕ) (s : ℤ) (t : (q.quotientTower s).lim),
      (q.quotientTower s).limπ n t = 0 → trunc n (degreewiseCompletionOf q s t) = 0 := by
    intro n s t ht
    funext w
    by_cases hw : w = s
    · subst hw
      show (q.quotientTower w).limπ n
          (degreewiseCompletionComponent q (degreewiseCompletionOf q w t) w) = 0
      rw [hcompOf_same]
      exact ht
    · show (q.quotientTower w).limπ n
          (degreewiseCompletionComponent q (degreewiseCompletionOf q s t) w) = 0
      rw [hcompOf_ne hw, map_zero]
  have hprod_zero_left : ∀ (n : ℕ) (u v : ℤ) (x : (q.quotientTower u).lim)
      (y : (q.quotientTower v).lim),
      (q.quotientTower u).limπ n x = 0 →
      (q.quotientTower (u + v)).limπ n (q.coordinatewiseProduct u v x y) = 0 := by
    intro n u v x y hx
    have hxval : x.val n = 0 := by
      have h2 := hx
      rw [TauCeti.ModuleTower.limπ_apply] at h2
      exact h2
    have hx0 : TauCeti.ModuleTower.quotientsObjEquiv (K u) (q.kernel_antitone u) n
        (x.val n) = 0 := by
      rw [hxval]
      exact map_zero _
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K (u + v))
      (q.kernel_antitone (u + v)) n).injective
    have h0 : TauCeti.ModuleTower.quotientsObjEquiv (K (u + v)) (q.kernel_antitone (u + v)) n
        ((q.quotientTower (u + v)).limπ n (q.coordinatewiseProduct u v x y)) = 0 := by
      rw [TauCeti.ModuleTower.limπ_apply]
      show TauCeti.ModuleTower.quotientsObjEquiv (K (u + v)) (q.kernel_antitone (u + v)) n
          ((q.coordinatewiseProduct u v x y).val n) = 0
      rw [(q.degreewise_inverse_limits).2.1 u v x y n, hx0]
      simp
    rw [h0]
    exact (map_zero _).symm
  have hprod_zero_right : ∀ (n : ℕ) (u v : ℤ) (x : (q.quotientTower u).lim)
      (y : (q.quotientTower v).lim),
      (q.quotientTower v).limπ n y = 0 →
      (q.quotientTower (u + v)).limπ n (q.coordinatewiseProduct u v x y) = 0 := by
    intro n u v x y hy
    have hyval : y.val n = 0 := by
      have h2 := hy
      rw [TauCeti.ModuleTower.limπ_apply] at h2
      exact h2
    have hy0 : TauCeti.ModuleTower.quotientsObjEquiv (K v) (q.kernel_antitone v) n
        (y.val n) = 0 := by
      rw [hyval]
      exact map_zero _
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K (u + v))
      (q.kernel_antitone (u + v)) n).injective
    have h0 : TauCeti.ModuleTower.quotientsObjEquiv (K (u + v)) (q.kernel_antitone (u + v)) n
        ((q.quotientTower (u + v)).limπ n (q.coordinatewiseProduct u v x y)) = 0 := by
      rw [TauCeti.ModuleTower.limπ_apply]
      show TauCeti.ModuleTower.quotientsObjEquiv (K (u + v)) (q.kernel_antitone (u + v)) n
          ((q.coordinatewiseProduct u v x y).val n) = 0
      rw [(q.degreewise_inverse_limits).2.1 u v x y n, hy0]
      simp
    rw [h0]
    exact (map_zero _).symm
  have hhom_left : ∀ (n : ℕ) (u v : ℤ) (x : (q.quotientTower u).lim)
      (y : (q.quotientTower v).lim),
      (q.quotientTower u).limπ n x = 0 →
      trunc n (degreewiseCompletionOf q u x * degreewiseCompletionOf q v y) = 0 := by
    intro n u v x y hx
    rw [degreewiseCompletionOf_mul]
    exact htruncOf_zero n (u + v) _ (hprod_zero_left n u v x y hx)
  have hhom_right : ∀ (n : ℕ) (u v : ℤ) (x : (q.quotientTower u).lim)
      (y : (q.quotientTower v).lim),
      (q.quotientTower v).limπ n y = 0 →
      trunc n (degreewiseCompletionOf q u x * degreewiseCompletionOf q v y) = 0 := by
    intro n u v x y hy
    rw [degreewiseCompletionOf_mul]
    exact htruncOf_zero n (u + v) _ (hprod_zero_right n u v x y hy)
  have hsum_rep : ∀ z : degreewiseBulkCoordinateCompletion q,
      z = ∑ w ∈ (show ⨁ w : ℤ, ↥((q.quotientTower w).lim) from z).support,
        degreewiseCompletionOf q w (degreewiseCompletionComponent q z w) := by
    intro z
    exact (DirectSum.sum_support_of
      (show ⨁ w : ℤ, ↥((q.quotientTower w).lim) from z)).symm
  have hkernel_left : ∀ (n : ℕ) (z a : degreewiseBulkCoordinateCompletion q),
      trunc n z = 0 → trunc n (a * z) = 0 := by
    intro n z a hz
    have hcomp0 : ∀ w : ℤ,
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q z w) = 0 := by
      intro w
      have h := congrFun hz w
      exact h
    refine degreewiseCompletion_induction (p := fun a => trunc n (a * z) = 0) q a ?_ ?_ ?_
    · rw [zero_mul]
      exact htrunc_zero n
    · intro u x
      calc trunc n (degreewiseCompletionOf q u x * z)
          = trunc n (∑ w ∈ (show ⨁ w : ℤ, ↥((q.quotientTower w).lim) from z).support,
              degreewiseCompletionOf q u x *
                degreewiseCompletionOf q w (degreewiseCompletionComponent q z w)) := by
            conv_lhs => rw [hsum_rep z]
            rw [Finset.mul_sum]
        _ = ∑ w ∈ (show ⨁ w : ℤ, ↥((q.quotientTower w).lim) from z).support,
              trunc n (degreewiseCompletionOf q u x *
                degreewiseCompletionOf q w (degreewiseCompletionComponent q z w)) :=
            htrunc_sum n _ _
        _ = 0 := Finset.sum_eq_zero fun w _ => hhom_right n u w x _ (hcomp0 w)
    · intro x y hx hy
      rw [add_mul, htrunc_add, hx, hy, add_zero]
  have hkernel_right : ∀ (n : ℕ) (z a : degreewiseBulkCoordinateCompletion q),
      trunc n z = 0 → trunc n (z * a) = 0 := by
    intro n z a hz
    have hcomp0 : ∀ w : ℤ,
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q z w) = 0 := by
      intro w
      have h := congrFun hz w
      exact h
    refine degreewiseCompletion_induction (p := fun a => trunc n (z * a) = 0) q a ?_ ?_ ?_
    · rw [mul_zero]
      exact htrunc_zero n
    · intro u x
      calc trunc n (z * degreewiseCompletionOf q u x)
          = trunc n (∑ w ∈ (show ⨁ w : ℤ, ↥((q.quotientTower w).lim) from z).support,
              degreewiseCompletionOf q w (degreewiseCompletionComponent q z w) *
                degreewiseCompletionOf q u x) := by
            conv_lhs => rw [hsum_rep z]
            rw [Finset.sum_mul]
        _ = ∑ w ∈ (show ⨁ w : ℤ, ↥((q.quotientTower w).lim) from z).support,
              trunc n (degreewiseCompletionOf q w (degreewiseCompletionComponent q z w) *
                degreewiseCompletionOf q u x) :=
            htrunc_sum n _ _
        _ = 0 := Finset.sum_eq_zero fun w _ => hhom_left n w u _ x (hcomp0 w)
    · intro x y hx hy
      rw [mul_add, htrunc_add, hx, hy, add_zero]
  have hnhds : ∀ x : degreewiseBulkCoordinateCompletion q, 𝓝 x =
      ⨅ n : ℕ, Filter.comap (trunc n) (pure (trunc n x)) := by
    intro x
    change @nhds (degreewiseBulkCoordinateCompletion q)
      (⨅ n : ℕ, TopologicalSpace.induced (trunc n) ⊥) x = _
    rw [nhds_iInf]
    refine iInf_congr fun n => ?_
    let : TopologicalSpace
        ((w : ℤ) → (q.quotientTower w).obj (Opposite.op n)) := ⊥
    have : DiscreteTopology
        ((w : ℤ) → (q.quotientTower w).obj (Opposite.op n)) :=
      discreteTopology_bot _
    rw [nhds_induced, nhds_discrete]
  constructor
  · intro a
    rw [continuous_iff_continuousAt]
    intro x
    change Filter.Tendsto (fun x => a * x) (𝓝 x) (𝓝 (a * x))
    rw [hnhds x, hnhds (a * x), Filter.tendsto_iInf]
    intro n
    rw [Filter.tendsto_comap_iff, Filter.tendsto_pure]
    filter_upwards [Filter.mem_iInf_of_mem n
      (Filter.preimage_mem_comap (m := trunc n) (t := {trunc n x}) (by simp))] with y hy
    change trunc n y = trunc n x at hy
    have hdiff : trunc n (y - x) = 0 := by
      rw [htrunc_sub, hy, sub_self]
    have hz := hkernel_left n (y - x) a hdiff
    rw [mul_sub, htrunc_sub, sub_eq_zero] at hz
    exact hz
  · intro a
    rw [continuous_iff_continuousAt]
    intro x
    change Filter.Tendsto (fun x => x * a) (𝓝 x) (𝓝 (x * a))
    rw [hnhds x, hnhds (x * a), Filter.tendsto_iInf]
    intro n
    rw [Filter.tendsto_comap_iff, Filter.tendsto_pure]
    filter_upwards [Filter.mem_iInf_of_mem n
      (Filter.preimage_mem_comap (m := trunc n) (t := {trunc n x}) (by simp))] with y hy
    change trunc n y = trunc n x at hy
    have hdiff : trunc n (y - x) = 0 := by
      rw [htrunc_sub, hy, sub_self]
    have hz := hkernel_right n (y - x) a hdiff
    rw [sub_mul, htrunc_sub, sub_eq_zero] at hz
    exact hz

end HodgeAtoms
