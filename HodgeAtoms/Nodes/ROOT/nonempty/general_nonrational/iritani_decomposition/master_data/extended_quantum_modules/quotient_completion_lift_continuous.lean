module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_public.liftQuotientCompletionMap

public section

namespace HodgeAtoms

open scoped DirectSum
open scoped Topology

@[blueprint "lift_quotient_completion_map_continuous"]
theorem liftQuotientCompletionMap_continuous
    {R : Type*} [CommRing R] {P : Type*} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (qdata : QuotientComponentProductData G K J alg_mem hmul)
    (hK_eq : ∀ w n, K w n = ((J n).restrictScalars R).comap (G w).subtype)
    (f : P →ₗ[R] P)
    (hf_grad : ∀ w x, x ∈ G w → f x ∈ G w)
    (hf_J : ∀ n x, x ∈ J n → f x ∈ J n) :
    let C := degreewiseBulkCoordinateCompletion qdata
    @Continuous C C (degreewiseCompletionTopology qdata) (degreewiseCompletionTopology qdata)
      (liftQuotientCompletionMap qdata hK_eq f hf_grad hf_J) := by
  intro C
  letI : TopologicalSpace C := degreewiseCompletionTopology qdata
  letI : ∀ w : ℤ, AddCommGroup ↥((qdata.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  let fr (w : ℤ) : G w →ₗ[R] G w := f.restrict (hf_grad w)
  let Z := liftQuotientCompletionMap qdata hK_eq f hf_grad hf_J
  have hfr_ker : ∀ w n, K w n ≤ (K w n).comap (fr w) := by
    intro w n x hx
    rw [hK_eq w n] at hx ⊢
    exact hf_J n x.1 hx
  let trunc (n : ℕ) (x : C) (w : ℤ) :=
    (qdata.quotientTower w).limπ n (degreewiseCompletionComponent qdata x w)
  have htrunc_sub : ∀ n (x y : C), trunc n (x - y) = trunc n x - trunc n y := by
    intro n x y
    funext w
    change (qdata.quotientTower w).limπ n
        (degreewiseCompletionComponent qdata (x - y) w) =
      (qdata.quotientTower w).limπ n (degreewiseCompletionComponent qdata x w) -
      (qdata.quotientTower w).limπ n (degreewiseCompletionComponent qdata y w)
    rw [← map_sub]
    congr 1
  have hnhds : ∀ x : C, 𝓝 x =
      ⨅ n : ℕ, Filter.comap (trunc n) (pure (trunc n x)) := by
    intro x
    change @nhds C
      (⨅ n : ℕ, TopologicalSpace.induced (trunc n) ⊥) x = _
    rw [nhds_iInf]
    refine iInf_congr fun n => ?_
    let : TopologicalSpace
        ((w : ℤ) → (qdata.quotientTower w).obj (Opposite.op n)) := ⊥
    have : DiscreteTopology
        ((w : ℤ) → (qdata.quotientTower w).obj (Opposite.op n)) :=
      discreteTopology_bot _
    rw [nhds_induced, nhds_discrete]
  have htrunc : ∀ n (x : C), trunc n x = 0 → trunc n (Z x) = 0 := by
    intro n x hx
    funext w
    change (qdata.quotientTower w).limπ n
        (TauCeti.ModuleTower.limQuotientsMap (qdata.kernel_antitone w)
          (qdata.kernel_antitone w) (fr w)
          (fun k =>
            ⟨k, fun y hy => by
              rw [hK_eq w k] at hy ⊢
              exact hf_J k y.1 hy⟩)
          (degreewiseCompletionComponent qdata x w)) = 0
    have hπ := TauCeti.ModuleTower.limπ_limQuotientsMap
      (qdata.kernel_antitone w) (qdata.kernel_antitone w) (fr w)
      (fun k =>
        ⟨k, fun y hy => by
          rw [hK_eq w k] at hy ⊢
          exact hf_J k y.1 hy⟩)
      (hfr_ker w n) (b := 0) (by
        rw [map_zero]
        exact (congrFun hx w).symm)
    change ((TauCeti.ModuleTower.quotients (K w) (qdata.kernel_antitone w)).limπ n)
      (TauCeti.ModuleTower.limQuotientsMap (qdata.kernel_antitone w)
        (qdata.kernel_antitone w) (fr w)
        (fun k =>
          ⟨k, fun y hy => by
            rw [hK_eq w k] at hy ⊢
            exact hf_J k y.1 hy⟩)
        (degreewiseCompletionComponent qdata x w)) = 0
    simpa using hπ
  rw [continuous_iff_continuousAt]
  intro x
  change Filter.Tendsto Z (𝓝 x) (𝓝 (Z x))
  rw [hnhds x, hnhds (Z x), Filter.tendsto_iInf]
  intro n
  rw [Filter.tendsto_comap_iff, Filter.tendsto_pure]
  filter_upwards [Filter.mem_iInf_of_mem n
    (Filter.preimage_mem_comap (m := trunc n) (t := {trunc n x}) (by simp))] with y hy
  change trunc n y = trunc n x at hy
  have hdiff : trunc n (y - x) = 0 := by
    rw [htrunc_sub, hy, sub_self]
  have hz := htrunc n (y - x) hdiff
  rw [map_sub, htrunc_sub, sub_eq_zero] at hz
  exact hz

end HodgeAtoms
