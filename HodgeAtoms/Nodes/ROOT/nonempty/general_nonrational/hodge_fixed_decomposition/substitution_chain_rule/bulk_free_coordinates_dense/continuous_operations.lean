module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.api
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Ring.Basic

public section

open scoped DirectSum

universe u v

namespace HodgeAtoms

/-- If the carrier and topology of a topological `R`-algebra `T` are those of a degreewise
graded completion of quotient-component-product data, then addition on `T` is continuous and
multiplication by each fixed scalar of `R` is continuous. -/
@[blueprint "HodgeAtoms.degreewiseCompletionContinuousOperations"]
theorem degreewiseCompletionContinuousOperations
    {R : Type v} [CommRing R]
    {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (qdata : QuotientComponentProductData G K J alg_mem hmul)
    {T : Type u} [Ring T] [Algebra R T] [TopologicalSpace T]
    (hA : (degreewiseBulkCoordinateCompletion qdata : AlgCat R) = AlgCat.of R T)
    (hτ : HEq ‹TopologicalSpace T› (degreewiseCompletionTopology qdata)) :
    ContinuousAdd T ∧ ContinuousConstSMul R T := by
  classical
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion qdata) :=
    degreewiseCompletionTopology qdata
  have hcomp_add : ∀ (x y : degreewiseBulkCoordinateCompletion qdata) (w : ℤ),
      degreewiseCompletionComponent qdata (x + y) w =
        degreewiseCompletionComponent qdata x w + degreewiseCompletionComponent qdata y w := by
    intro x y w
    simp only [degreewiseCompletionComponent_eq_apply]
    exact DFinsupp.add_apply _ _ _
  have hcomp_smul : ∀ (r : R) (x : degreewiseBulkCoordinateCompletion qdata) (w : ℤ),
      degreewiseCompletionComponent qdata (r • x) w =
        r • degreewiseCompletionComponent qdata x w := by
    intro r x w
    simp only [degreewiseCompletionComponent_eq_apply]
    exact DFinsupp.smul_apply r _ _
  -- Each simultaneous level-`n` truncation is continuous into the discrete product.
  have htrunc_cont : ∀ n : ℕ, @Continuous (degreewiseBulkCoordinateCompletion qdata)
      (∀ w : ℤ, (qdata.quotientTower w).obj (Opposite.op n))
      (degreewiseCompletionTopology qdata) ⊥
      (fun x w => (qdata.quotientTower w).limπ n (degreewiseCompletionComponent qdata x w)) := by
    intro n
    rw [degreewiseCompletionTopology_eq_iInf]
    exact continuous_iInf_dom (i := n) continuous_induced_dom
  have htrunc_add : ∀ (n : ℕ) (x y : degreewiseBulkCoordinateCompletion qdata),
      (fun x w => (qdata.quotientTower w).limπ n (degreewiseCompletionComponent qdata x w))
          (x + y) =
        (fun x w => (qdata.quotientTower w).limπ n (degreewiseCompletionComponent qdata x w)) x +
          (fun x w => (qdata.quotientTower w).limπ n
            (degreewiseCompletionComponent qdata x w)) y := by
    intro n x y
    funext w
    show (qdata.quotientTower w).limπ n (degreewiseCompletionComponent qdata (x + y) w) =
      (qdata.quotientTower w).limπ n (degreewiseCompletionComponent qdata x w) +
        (qdata.quotientTower w).limπ n (degreewiseCompletionComponent qdata y w)
    rw [hcomp_add, map_add]
  have htrunc_smul : ∀ (n : ℕ) (r : R) (x : degreewiseBulkCoordinateCompletion qdata),
      (fun x w => (qdata.quotientTower w).limπ n (degreewiseCompletionComponent qdata x w))
          (r • x) =
        r • (fun x w => (qdata.quotientTower w).limπ n
          (degreewiseCompletionComponent qdata x w)) x := by
    intro n r x
    funext w
    show (qdata.quotientTower w).limπ n (degreewiseCompletionComponent qdata (r • x) w) =
      r • (qdata.quotientTower w).limπ n (degreewiseCompletionComponent qdata x w)
    rw [hcomp_smul, map_smul]
  -- Continuity on the native completion, with `degreewiseCompletionTopology`.
  have hnative : (@ContinuousAdd (degreewiseBulkCoordinateCompletion qdata)
        (degreewiseCompletionTopology qdata) _) ∧
      (@ContinuousConstSMul R (degreewiseBulkCoordinateCompletion qdata)
        (degreewiseCompletionTopology qdata) _) := by
    rw [degreewiseCompletionTopology_eq_iInf]
    refine ⟨@ContinuousAdd.mk _ (⨅ n : ℕ, TopologicalSpace.induced
        (fun x w => (qdata.quotientTower w).limπ n (degreewiseCompletionComponent qdata x w)) ⊥)
        _ ?_,
      @ContinuousConstSMul.mk R _ (⨅ n : ℕ, TopologicalSpace.induced
        (fun x w => (qdata.quotientTower w).limπ n (degreewiseCompletionComponent qdata x w)) ⊥)
        _ fun r => ?_⟩
    · rw [continuous_iInf_rng]
      intro n
      rw [continuous_induced_rng]
      have hfun : (fun x w => (qdata.quotientTower w).limπ n
            (degreewiseCompletionComponent qdata x w)) ∘
            (fun p : (degreewiseBulkCoordinateCompletion qdata) ×
              (degreewiseBulkCoordinateCompletion qdata) => p.1 + p.2) =
          (fun q : (∀ w : ℤ, (qdata.quotientTower w).obj (Opposite.op n)) ×
              (∀ w : ℤ, (qdata.quotientTower w).obj (Opposite.op n)) => q.1 + q.2) ∘
            Prod.map (fun x w => (qdata.quotientTower w).limπ n
              (degreewiseCompletionComponent qdata x w))
              (fun x w => (qdata.quotientTower w).limπ n
                (degreewiseCompletionComponent qdata x w)) := by
        funext ⟨x, y⟩
        exact htrunc_add n x y
      rw [hfun, ← degreewiseCompletionTopology_eq_iInf]
      letI : TopologicalSpace (∀ w : ℤ, (qdata.quotientTower w).obj (Opposite.op n)) := ⊥
      have hdisc : DiscreteTopology (∀ w : ℤ, (qdata.quotientTower w).obj (Opposite.op n)) :=
        discreteTopology_bot _
      exact continuous_of_discreteTopology.comp
        (Continuous.prodMk ((htrunc_cont n).comp continuous_fst)
          ((htrunc_cont n).comp continuous_snd))
    · rw [continuous_iInf_rng]
      intro n
      rw [continuous_induced_rng]
      have hfun : (fun x w => (qdata.quotientTower w).limπ n
            (degreewiseCompletionComponent qdata x w)) ∘
            (fun y : degreewiseBulkCoordinateCompletion qdata => r • y) =
          (fun z : ∀ w : ℤ, (qdata.quotientTower w).obj (Opposite.op n) => r • z) ∘
            (fun x w => (qdata.quotientTower w).limπ n
              (degreewiseCompletionComponent qdata x w)) := by
        funext y
        exact htrunc_smul n r y
      rw [hfun, ← degreewiseCompletionTopology_eq_iInf]
      letI : TopologicalSpace (∀ w : ℤ, (qdata.quotientTower w).obj (Opposite.op n)) := ⊥
      have hdisc : DiscreteTopology (∀ w : ℤ, (qdata.quotientTower w).obj (Opposite.op n)) :=
        discreteTopology_bot _
      exact continuous_of_discreteTopology.comp (htrunc_cont n)
  -- Transport along `hA` and `hτ` by a dependent predicate over `AlgCat R`.
  have key : ∀ (B : AlgCat R) (τ : TopologicalSpace B),
      B = degreewiseBulkCoordinateCompletion qdata →
      HEq τ (degreewiseCompletionTopology qdata) →
      (@ContinuousAdd B τ _) ∧ (@ContinuousConstSMul R B τ _) := by
    intro B τ hB hτ'
    subst hB
    obtain rfl : τ = degreewiseCompletionTopology qdata := eq_of_heq hτ'
    exact hnative
  exact key (AlgCat.of R T) ‹TopologicalSpace T› hA.symm hτ

end HodgeAtoms
