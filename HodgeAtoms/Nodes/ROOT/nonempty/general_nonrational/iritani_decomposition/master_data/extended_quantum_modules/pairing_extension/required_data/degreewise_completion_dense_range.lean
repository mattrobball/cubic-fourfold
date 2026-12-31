module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import Mathlib.Topology.Algebra.Ring.Basic

public section

open scoped DirectSum Classical

universe u v

namespace HodgeAtoms

/-- For any quotient-component-product data `qdata`, the degreewise graded completion
`A = degreewiseBulkCoordinateCompletion qdata` endowed with `degreewiseCompletionTopology qdata`
is Hausdorff (`T2Space`) and the range of `degreewiseCompletionCanonicalMap qdata` is dense in `A`. -/
@[blueprint "degreewise_completion_dense_range"]
theorem degreewiseCompletionDenseRange
    {R : Type v} [CommRing R]
    {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (qdata : QuotientComponentProductData G K J alg_mem hmul) :
    let A : AlgCat R := degreewiseBulkCoordinateCompletion qdata
    letI : TopologicalSpace A := degreewiseCompletionTopology qdata
    T2Space A ∧
    Dense (Set.range (degreewiseCompletionCanonicalMap qdata)) := by
  intro A
  let : TopologicalSpace A := degreewiseCompletionTopology qdata
  let : ∀ w : ℤ, AddCommGroup ↥((qdata.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  let : DirectSum.GRing (fun w => ↥((qdata.quotientTower w).lim)) := qdata.sequenceGRing
  let : DirectSum.GAlgebra R (fun w => ↥((qdata.quotientTower w).lim)) := qdata.sequenceGAlgebra
  let toDS (x : A) : ⨁ w : ℤ, ↥((qdata.quotientTower w).lim) := x
  let trunc : (n : ℕ) → A → (∀ w : ℤ, (qdata.quotientTower w).obj (Opposite.op n)) :=
    fun n x w => (qdata.quotientTower w).limπ n (toDS x w)
  let can : P →ₐ[R] A := degreewiseCompletionCanonicalMap qdata
  have htrunc_cont : ∀ n : ℕ, @Continuous A (∀ w : ℤ, (qdata.quotientTower w).obj (Opposite.op n))
      (degreewiseCompletionTopology qdata) ⊥ (trunc n) := fun n =>
    continuous_iInf_dom (i := n) continuous_induced_dom
  have hT2 : T2Space A := by
    refine ⟨fun x y hxy => ?_⟩
    have hex : ∃ n : ℕ, trunc n x ≠ trunc n y := by
      by_contra h
      push Not at h
      apply hxy
      change toDS x = toDS y
      ext w n
      exact congrFun (h n) w
    obtain ⟨n, hn⟩ := hex
    refine ⟨trunc n ⁻¹' {trunc n x}, trunc n ⁻¹' {trunc n y}, ?_, ?_, rfl, rfl, ?_⟩
    · exact @IsOpen.preimage _ _ (degreewiseCompletionTopology qdata) ⊥ _
        (htrunc_cont n) _ (by trivial)
    · exact @IsOpen.preimage _ _ (degreewiseCompletionTopology qdata) ⊥ _
        (htrunc_cont n) _ (by trivial)
    · rw [Set.disjoint_left]
      intro z hzx hzy
      exact hn (hzx.symm.trans hzy)
  refine ⟨hT2, ?_⟩
  have happrox : ∀ (x : A) (N : ℕ), ∃ p : P, trunc N (can p) = trunc N x := by
    intro x N
    have hsurj : ∀ (w : ℤ) (y : (qdata.quotientTower w).obj (Opposite.op N)),
        ∃ g : G w, TauCeti.ModuleTower.quotientsπ (K w) (qdata.kernel_antitone w) N g = y := by
      intro w y
      let e := TauCeti.ModuleTower.quotientsObjEquiv (K w) (qdata.kernel_antitone w) N
      obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective (K w N) (e y)
      refine ⟨g, e.injective ?_⟩
      rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, hg]
    choose lift hlift using fun (w : ℤ) => hsurj w ((qdata.quotientTower w).limπ N (toDS x w))
    let p : P := ∑ w ∈ (toDS x).support, (lift w : P)
    refine ⟨p, ?_⟩
    funext w
    have hcan_single : ∀ (u : ℤ) (g : G u),
        toDS (can (g : P)) = DirectSum.of (fun v => ↥((qdata.quotientTower v).lim)) u
          ⟨fun n => TauCeti.ModuleTower.quotientsπ (K u) (qdata.kernel_antitone u) n g,
            (TauCeti.ModuleTower.mem_lim (qdata.quotientTower u)).2
              (fun n => TauCeti.ModuleTower.transition_quotientsπ (K u) (qdata.kernel_antitone u) n g)⟩ := by
      intro u g
      let eG := LinearEquiv.ofBijective (DirectSum.coeLinearMap G) qdata.internal
      have heG : eG.symm (g : P) = DirectSum.lof R ℤ (fun v => ↥(G v)) u g := by
        apply eG.injective
        rw [eG.apply_symm_apply]
        change (g : P) = DirectSum.coeLinearMap G (DirectSum.lof R ℤ (fun v => ↥(G v)) u g)
        rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
      change DirectSum.lmap _ (eG.symm (g : P)) = _
      rw [heG, DirectSum.lof_eq_of, DirectSum.lmap_of]
      congr 1
      apply Subtype.ext
      funext n
      exact TauCeti.ModuleTower.coe_toLimQuotients_apply (K u) (qdata.kernel_antitone u) g n
    have hp_ds : toDS (can p) =
        ∑ u ∈ (toDS x).support, toDS (can (lift u : P)) := by
      change toDS (can (∑ u ∈ (toDS x).support, (lift u : P))) = _
      rw [map_sum]
      rfl
    have hcomp_sum : (∑ u ∈ (toDS x).support, toDS (can (lift u : P))) w =
        ∑ u ∈ (toDS x).support, toDS (can (lift u : P)) w :=
      map_sum (DirectSum.component R ℤ (fun v => ↥((qdata.quotientTower v).lim)) w) _ _
    change (qdata.quotientTower w).limπ N (toDS (can p) w) =
      (qdata.quotientTower w).limπ N (toDS x w)
    rw [hp_ds, hcomp_sum, map_sum]
    simp_rw [hcan_single]
    by_cases hw : w ∈ (toDS x).support
    · rw [Finset.sum_eq_single w]
      · rw [DirectSum.of_eq_same, TauCeti.ModuleTower.limπ_apply]
        exact hlift w
      · intro u _ huw
        rw [DirectSum.of_eq_of_ne u w _ huw.symm, map_zero]
      · intro hnot; exact absurd hw hnot
    · rw [Finset.sum_eq_zero]
      · have hx0 : toDS x w = 0 := DFinsupp.notMem_support_iff.mp hw
        rw [hx0, map_zero]
      · intro u hu
        have huw : u ≠ w := fun h => hw (h ▸ hu)
        rw [DirectSum.of_eq_of_ne u w _ huw.symm, map_zero]
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  have hnhds : nhds x = ⨅ n : ℕ, Filter.comap (trunc n) (pure (trunc n x)) := by
    change @nhds A (⨅ n : ℕ, TopologicalSpace.induced (trunc n) ⊥) x = _
    rw [nhds_iInf]
    refine iInf_congr fun n => ?_
    let : TopologicalSpace (∀ w : ℤ, (qdata.quotientTower w).obj (Opposite.op n)) := ⊥
    have : DiscreteTopology (∀ w : ℤ, (qdata.quotientTower w).obj (Opposite.op n)) :=
      discreteTopology_bot _
    rw [nhds_induced, nhds_discrete]
  have htrunc_step : ∀ (n : ℕ) (y z : A),
      trunc (n + 1) y = trunc (n + 1) z → trunc n y = trunc n z := by
    intro n y z hyz
    funext w
    have h1 := LinearMap.congr_fun ((qdata.quotientTower w).transition_comp_limπ n) (toDS y w)
    have h2 := LinearMap.congr_fun ((qdata.quotientTower w).transition_comp_limπ n) (toDS z w)
    exact h1.symm.trans ((congrArg ((qdata.quotientTower w).transition n) (congrFun hyz w)).trans h2)
  have htrunc_mono : ∀ {m n : ℕ} (hmn : m ≤ n) (y z : A),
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
  obtain ⟨p, hp⟩ := happrox x N
  refine ⟨can p, ?_, ⟨p, rfl⟩⟩
  rw [Filter.mem_comap] at hN
  obtain ⟨t, ht, htu⟩ := hN
  exact htu (by simpa [hp] using ht)

end HodgeAtoms
