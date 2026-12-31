module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.api
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.api
import HodgeAtoms.Nodes.change.direct_sum_series_is_unit

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- A family of functionals satisfying the projective bundle recurrence up
to the rank pairs with cycles exactly as the corresponding Chern operations. -/
theorem qrrFlowSegrePairing
    (Y : StackOver (Spec (.of ℂ)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (E : StackFiniteLocallyFreeModule Y.X) (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r)
    (P : ∀ z : ℤ, rationalChowGroup Y.X z →ₗ[ℚ] ℂ)
    (Q : ℕ → ∀ z : ℤ, rationalChowGroup Y.X z → ℂ)
    (h0 : ∀ z x, Q 0 z x = P z x)
    (h : ∀ n : ℕ, 0 < n → n ≤ r → ∀ (z : ℤ) (x : rationalChowGroup Y.X z),
      ∑ p ∈ Finset.antidiagonal n, Q p.1 (z - (p.2 : ℤ))
        ((segreOperationsDMStacks Y hY E r hr).2 p.2 z x) = 0)
    (k : ℕ) (hk : k ≤ r) (m : ℤ) (x : rationalChowGroup Y.X m) :
    P (m - (k : ℤ)) (chernOperationsDMStacks Y hY E r hr k m x) = Q k m x := by
  let G := fun z => rationalChowGroup Y.X z
  let s := (segreOperationsDMStacks Y hY E r hr).2
  have hs := segreOperationsDMStacks_zero_eq_id Y hY E r hr
  obtain ⟨u, hu⟩ := directSum_series_isUnit_of_zero_eq_id G s hs
  let C := fun (j : ℕ) (z : ℤ) (y : G z) =>
    P (z - (j : ℤ)) (chernOperationsDMStacks Y hY E r hr j z y)
  have hc (n : ℕ) (z : ℤ) (y : G z) :
      ∑ p ∈ Finset.antidiagonal n, C p.1 (z - (p.2 : ℤ)) (s p.2 z y) =
        if n = 0 then P z y else 0 := by
    let L := fun d => (P d).comp (DirectSum.component ℚ ℤ G d)
    have he := congrArg (fun A : PowerSeries (Module.End ℚ (DirectSum ℤ G)) =>
      L (z - (n : ℤ)) (PowerSeries.coeff n A (DirectSum.lof ℚ ℤ G z y))) (Units.inv_mul u)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, LinearMap.sum_apply, map_sum] at he
    refine (Finset.sum_congr rfl ?_).trans (he.trans ?_)
    · intro p hp
      have hsum := Finset.mem_antidiagonal.mp hp
      dsimp only [C]
      rw [mul_apply_eq_comp, hu, PowerSeries.coeff_mk, DirectSum.toModule_lof,
        LinearMap.comp_apply, chernOperationsDMStacks_coeff_of_unit Y hY E r hr u hu,
        LinearMap.comp_apply, LinearMap.comp_apply,
        show z - (n : ℤ) = z - (p.2 : ℤ) - (p.1 : ℤ) by omega]
      rfl
    · split
      · subst n
        simp [L]
      · simp
  have hz (A : ∀ z, G z → ℂ) (z : ℤ) (y : G z) :
      A (z - ((0 : ℕ) : ℤ)) (s 0 z y) = A z y := by
    have aux {d : ℤ} (e : z = d) :
        A d ((e ▸ (LinearMap.id : G z →ₗ[ℚ] G z) : G z →ₗ[ℚ] G d) y) = A z y := by
      subst d
      rfl
    dsimp only [s]
    rw [hs]
    exact aux _
  change C k m x = Q k m x
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    have he := hc k m x
    cases k with
    | zero =>
      rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hz (C 0), ite_eq_left rfl] at he
      exact he.trans (h0 m x).symm
    | succ k =>
      have hq := h (k + 1) (Nat.succ_pos _) hk m x
      rw [Finset.Nat.sum_antidiagonal_succ', hz (C (k + 1)), ite_eq_right (Nat.succ_ne_zero k)] at he
      rw [Finset.Nat.sum_antidiagonal_succ', hz (Q (k + 1))] at hq
      have heq := he.trans hq.symm
      refine add_right_cancel (heq.trans (congrArg (Q (k + 1) m x + ·) ?_))
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.mem_antidiagonal.mp hp
      exact (ih p.1 (by omega) (by omega) _ _).symm
end HodgeAtoms.Stack
