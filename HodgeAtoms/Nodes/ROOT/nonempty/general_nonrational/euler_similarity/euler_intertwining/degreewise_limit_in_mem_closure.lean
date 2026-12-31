module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.degreewiseLimitIn
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.api
import Mathlib.Topology.Algebra.Ring.Basic

public section

open scoped DirectSum Classical

namespace HodgeAtoms.BlowupCoefficientRings

/-- If `x` lies in the degreewise closure of `T`, then `x` lies in the
topological closure of the image of `T` under the canonical completion map. -/
@[blueprint "degreewise_limit_in_mem_closure"]
theorem degreewiseLimitIn_mem_closure
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) (T : Submodule R P)
    (x : degreewiseBulkCoordinateCompletion q) (hx : degreewiseLimitIn q T x) :
    x ∈ @closure _ (degreewiseCompletionTopology q)
      (degreewiseCompletionCanonicalMap q '' ↑T) := by
  classical
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion q) :=
    degreewiseCompletionTopology q
  letI : ∀ w : ℤ, AddCommGroup ↥((q.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  letI : DirectSum.GRing (fun w => ↥((q.quotientTower w).lim)) := q.sequenceGRing
  letI : DirectSum.GAlgebra R (fun w => ↥((q.quotientTower w).lim)) :=
    q.sequenceGAlgebra
  let toDS (y : degreewiseBulkCoordinateCompletion q) :
      ⨁ w : ℤ, ↥((q.quotientTower w).lim) := y
  let trunc : (n : ℕ) → (degreewiseBulkCoordinateCompletion q) →
      (∀ w : ℤ, (q.quotientTower w).obj (Opposite.op n)) :=
    fun n y w => (q.quotientTower w).limπ n (toDS y w)
  let can : P →ₐ[R] degreewiseBulkCoordinateCompletion q :=
    degreewiseCompletionCanonicalMap q
  change x ∈ closure (degreewiseCompletionCanonicalMap q '' ↑T)
  have happrox : ∀ N : ℕ, ∃ p ∈ T, trunc N (can p) = trunc N x := by
    intro N
    choose lift hliftT hlift using fun w => hx w N
    let p : P := ∑ w ∈ (toDS x).support, (lift w : P)
    have hpT : p ∈ T := by
      change (∑ w ∈ (toDS x).support, (lift w : P)) ∈ T
      exact Submodule.sum_mem _ fun w _ => hliftT w
    refine ⟨p, hpT, ?_⟩
    funext w
    have hcan_single : ∀ (u : ℤ) (g : G u),
        toDS (can (g : P)) = DirectSum.of (fun v => ↥((q.quotientTower v).lim)) u
          (TauCeti.ModuleTower.toLimQuotients (K u) (q.kernel_antitone u) g) := by
      intro u g
      exact degreewiseCompletionCanonicalMap_of_mem q u g
    have hp_ds : toDS (can p) =
        ∑ u ∈ (toDS x).support, toDS (can (lift u : P)) := by
      change toDS (can (∑ w ∈ (toDS x).support, (lift w : P))) = _
      rw [map_sum]
      rfl
    have hcomp_sum : (∑ u ∈ (toDS x).support, toDS (can (lift u : P))) w =
        ∑ u ∈ (toDS x).support, toDS (can (lift u : P)) w :=
      map_sum (DirectSum.component R ℤ (fun v => ↥((q.quotientTower v).lim)) w) _ _
    show (q.quotientTower w).limπ N (toDS (can p) w) =
      (q.quotientTower w).limπ N (toDS x w)
    rw [hp_ds, hcomp_sum, map_sum]
    have hterm : ∀ u : ℤ, (q.quotientTower w).limπ N (toDS (can (lift u : P)) w) =
        (q.quotientTower w).limπ N
          ((DirectSum.of (fun v => ↥((q.quotientTower v).lim)) u
            (TauCeti.ModuleTower.toLimQuotients (K u) (q.kernel_antitone u)
              (lift u))) w) := by
      intro u
      rw [hcan_single u (lift u)]
    simp_rw [hterm]
    by_cases hw : w ∈ (toDS x).support
    · rw [Finset.sum_eq_single w]
      · have h := hlift w
        rw [degreewiseCompletionComponent_eq_apply] at h
        have e1 : (q.quotientTower w).limπ N
            ((DirectSum.of (fun v => ↥((q.quotientTower v).lim)) w
              (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w)
                (lift w))) w) =
            (q.quotientTower w).limπ N
              (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w)
                (lift w)) :=
          congrArg _ (DirectSum.of_eq_same w _)
        exact e1.trans h.symm
      · intro u _ huw
        have e0 : (q.quotientTower w).limπ N
            ((DirectSum.of (fun v => ↥((q.quotientTower v).lim)) u
              (TauCeti.ModuleTower.toLimQuotients (K u) (q.kernel_antitone u)
                (lift u))) w) = 0 :=
          (congrArg _ (DirectSum.of_eq_of_ne u w _ huw.symm)).trans (map_zero _)
        exact e0
      · intro hnot; exact absurd hw hnot
    · rw [Finset.sum_eq_zero]
      · have hx0 : toDS x w = 0 := DFinsupp.notMem_support_iff.mp hw
        rw [hx0, map_zero]
      · intro u hu
        have huw : u ≠ w := fun h => hw (h ▸ hu)
        have e0 : (q.quotientTower w).limπ N
            ((DirectSum.of (fun v => ↥((q.quotientTower v).lim)) u
              (TauCeti.ModuleTower.toLimQuotients (K u) (q.kernel_antitone u)
                (lift u))) w) = 0 :=
          (congrArg _ (DirectSum.of_eq_of_ne u w _ huw.symm)).trans (map_zero _)
        exact e0
  rw [mem_closure_iff_nhds]
  intro U hU
  have hnhds : nhds x = ⨅ n : ℕ, Filter.comap (trunc n) (pure (trunc n x)) := by
    have htop := degreewiseCompletionTopology_eq_iInf q
    show @nhds _ (degreewiseCompletionTopology q) x = _
    rw [htop, nhds_iInf]
    refine iInf_congr fun n => ?_
    let : TopologicalSpace (∀ w : ℤ, (q.quotientTower w).obj (Opposite.op n)) := ⊥
    have : DiscreteTopology (∀ w : ℤ, (q.quotientTower w).obj (Opposite.op n)) :=
      discreteTopology_bot _
    rw [nhds_induced, nhds_discrete]
    rfl
  have htrunc_step : ∀ (n : ℕ) (y z : degreewiseBulkCoordinateCompletion q),
      trunc (n + 1) y = trunc (n + 1) z → trunc n y = trunc n z := by
    intro n y z hyz
    funext w
    have h1 := LinearMap.congr_fun ((q.quotientTower w).transition_comp_limπ n) (toDS y w)
    have h2 := LinearMap.congr_fun ((q.quotientTower w).transition_comp_limπ n) (toDS z w)
    exact h1.symm.trans ((congrArg ((q.quotientTower w).transition n) (congrFun hyz w)).trans h2)
  have htrunc_mono : ∀ {m n : ℕ} (hmn : m ≤ n)
      (y z : degreewiseBulkCoordinateCompletion q),
      trunc n y = trunc n z → trunc m y = trunc m z := by
    intro m n hmn y z hyz
    induction hmn with
    | refl => exact hyz
    | step _ ih => exact ih (htrunc_step _ y z hyz)
  have hdir : Directed (· ≥ ·) (fun n : ℕ => Filter.comap (trunc n) (pure (trunc n x))) := by
    intro n₁ n₂
    refine ⟨max n₁ n₂, ?_, ?_⟩
    · intro s hs
      rw [Filter.mem_comap] at hs ⊢
      obtain ⟨t, ht, hts⟩ := hs
      refine ⟨{trunc (max n₁ n₂) x}, Set.mem_singleton _, ?_⟩
      intro y hy
      exact hts (show trunc n₁ y ∈ t by
        rw [htrunc_mono (le_max_left n₁ n₂) y x hy]; exact ht)
    · intro s hs
      rw [Filter.mem_comap] at hs ⊢
      obtain ⟨t, ht, hts⟩ := hs
      refine ⟨{trunc (max n₁ n₂) x}, Set.mem_singleton _, ?_⟩
      intro y hy
      exact hts (show trunc n₂ y ∈ t by
        rw [htrunc_mono (le_max_right n₁ n₂) y x hy]; exact ht)
  rw [hnhds, Filter.mem_iInf_of_directed hdir] at hU
  obtain ⟨N, hN⟩ := hU
  obtain ⟨p, hpT, hp⟩ := happrox N
  refine ⟨can p, ?_, ⟨p, hpT, rfl⟩⟩
  rw [Filter.mem_comap] at hN
  obtain ⟨t, ht, htu⟩ := hN
  exact htu (by simpa [hp] using ht)

end HodgeAtoms.BlowupCoefficientRings
