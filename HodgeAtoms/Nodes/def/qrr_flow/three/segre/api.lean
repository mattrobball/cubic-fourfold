module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.three.segre
import all HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.rank_vanishing

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Evaluation on a normalized Segre coefficient amounts to shifting the raw
hyperplane exponent by rank minus one, with its canonical degree transport. -/
theorem qrrFlowRawSegre
    (Y : StackOver (Spec (.of ℂ)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (E : StackFiniteLocallyFreeModule Y.X) (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r)
    (hr' : 1 ≤ r) (P : ∀ z : ℤ, rationalChowGroup Y.X z → ℂ)
    (j : ℕ) (m : ℤ) (x : rationalChowGroup Y.X m) :
    P (m - (j : ℤ)) ((segreOperationsDMStacks Y hY E r hr).2 j m x) =
    P (m + (r : ℤ) - 1 - ((r - 1 + j : ℕ) : ℤ))
      ((segreOperationsDMStacks Y hY E r hr).1 (r - 1 + j) m x) := by
  have aux {a b : ℤ} (e : a = b) (y : rationalChowGroup Y.X a) :
      P b ((e ▸ (LinearMap.id : rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X a) :
        rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X b) y) = P a y := by
    subst b
    rfl
  cases r with
  | zero => omega
  | succ r =>
    simp only [segreOperationsDMStacks, Nat.add_sub_cancel, LinearMap.comp_apply]
    exact aux _ _

/-- A vanishing relation on all raw hyperplane powers implies the normalized
Segre recurrence. The terms below the relative dimension vanish on pushforward. -/
theorem qrrFlowHyperplane
    (Y : StackOver (Spec (.of ℂ)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (E : StackFiniteLocallyFreeModule Y.X) (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r)
    (Q : ℕ → ∀ z : ℤ, rationalChowGroup Y.X z → ℂ)
    (hQ : ∀ i z, Q i z 0 = 0)
    (n : ℕ) (hn : 0 < n) (hnr : n ≤ r) (z : ℤ) (x : rationalChowGroup Y.X z) :
    let R := fun i (e : ℕ) => Q i (z + (r : ℤ) - 1 - (e : ℤ))
      ((segreOperationsDMStacks Y hY E r hr).1 e z x)
    (∑ i ∈ Finset.range (r + 1), R i (r - i + (n - 1))) = 0 →
    ∑ p ∈ Finset.antidiagonal n, Q p.1 (z - (p.2 : ℤ))
      ((segreOperationsDMStacks Y hY E r hr).2 p.2 z x) = 0 := by
  intro R h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Eq.trans ?_ h
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono (show n.succ ≤ r + 1 by omega)) ?_)
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [qrrFlowRawSegre Y hY E r hr (by omega) (Q i) (n - i) z x,
      show r - 1 + (n - i) = r - i + (n - 1) by omega]
  · intro i hi hi'
    have hi₁ := Finset.mem_range.mp hi
    have hi₂ := mt Finset.mem_range.mpr hi'
    dsimp only [R]
    rw [(segreOperations_rankVanishing Y hY E r hr z (r - i + (n - 1))
      (by omega) x).1 (by omega), hQ]
end HodgeAtoms.Stack
