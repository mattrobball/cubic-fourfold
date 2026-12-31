module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Abel

public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.two_stage_filtered_inverse.v1

/-- Let `S` be a ring with a decreasing multiplicative filtration by additive subgroups `F p`,
with `F 0 = S`, which is complete and separated. For every `y ∈ F 1`, the element `1 + y` has a
two-sided inverse `W`, and `W` differs from the partial sum `∑_{k < n} (-y)^k` by an element of
`F n` for every `n`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.two_stage_filtered_inverse.v1.geometric_unit"]
theorem geometricUnit
    {S : Type*} [Ring S] (F : ℕ → AddSubgroup S) (hF0 : F 0 = ⊤)
    (hmul : ∀ p q (f : S) (g : S), f ∈ F p → g ∈ F q → f * g ∈ F (p + q))
    (hcomplete : TauCeti.IsCompleteFiltration (fun p => (F p).toIntSubmodule))
    (y : S) (hy : y ∈ F 1) :
    ∃ W : S, (1 + y) * W = 1 ∧ W * (1 + y) = 1 ∧
      ∀ n : ℕ, W - ∑ k ∈ Finset.range n, (-y) ^ k ∈ F n := by
  have hJ0 : ∀ f : S, f ∈ F 0 := fun f => by
    rw [hF0]
    exact AddSubgroup.mem_top f
  have hpow : ∀ k : ℕ, (-y) ^ k ∈ F k := by
    intro k
    induction k with
    | zero => exact hJ0 _
    | succ k ih =>
      rw [pow_succ]
      exact hmul k 1 _ _ ih ((F 1).neg_mem hy)
  obtain ⟨W, hW⟩ := hcomplete.exists_limit (fun n => ∑ k ∈ Finset.range n, (-y) ^ k)
    (fun n => id (by
      change _ ∈ F n
      rw [Finset.sum_range_succ, add_sub_cancel_left]
      exact hpow n))
  have hW' : ∀ n : ℕ, W - ∑ k ∈ Finset.range n, (-y) ^ k ∈ F n := fun n => hW n
  refine ⟨W, ?_, ?_, hW'⟩
  · rw [← sub_eq_zero]
    refine hcomplete.eq_zero_of_forall_mem _ fun n => ?_
    change _ ∈ F n
    have g : (1 + y) * ∑ k ∈ Finset.range n, (-y) ^ k = 1 - (-y) ^ n := by
      rw [← mul_neg_geom_sum, sub_neg_eq_add]
    have e : (1 + y) * W - 1 =
        (1 + y) * (W - ∑ k ∈ Finset.range n, (-y) ^ k) - (-y) ^ n := by
      rw [mul_sub, g]
      abel
    rw [e]
    have hl := hmul 0 n _ _ (hJ0 (1 + y)) (hW' n)
    rw [zero_add] at hl
    exact sub_mem hl (hpow n)
  · rw [← sub_eq_zero]
    refine hcomplete.eq_zero_of_forall_mem _ fun n => ?_
    change _ ∈ F n
    have g : (∑ k ∈ Finset.range n, (-y) ^ k) * (1 + y) = 1 - (-y) ^ n := by
      rw [← geom_sum_mul_neg, sub_neg_eq_add]
    have e : W * (1 + y) - 1 =
        (W - ∑ k ∈ Finset.range n, (-y) ^ k) * (1 + y) - (-y) ^ n := by
      rw [sub_mul, g]
      abel
    rw [e]
    have hl := hmul n 0 _ _ (hW' n) (hJ0 (1 + y))
    rw [add_zero] at hl
    exact sub_mem hl (hpow n)

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.two_stage_filtered_inverse.v1
