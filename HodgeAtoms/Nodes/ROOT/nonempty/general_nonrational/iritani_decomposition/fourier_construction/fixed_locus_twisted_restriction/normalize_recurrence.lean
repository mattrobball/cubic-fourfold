module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Module.BigOperators

public section
namespace HodgeAtoms

/-- A common scalar convolution annihilating a family of bilateral sequences gives
a single recurrence in strictly earlier entries, even when the constant term vanishes. -/
theorem bigJFixed_normalize_recurrence {M ι : Type*} [AddCommGroup M] [Module ℂ M]
    (s : Finset ℕ) (c : ℕ → ℂ) (hs : s.Nonempty) (hc : ∀ j ∈ s, c j ≠ 0)
    (u : ι → ℤ → M) (h : ∀ r k, ∑ j ∈ s, c j • u r (k - j) = 0) :
    ∃ (t : Finset ℕ) (b : ℕ → ℂ), ∀ r k,
      u r k = ∑ j ∈ t, b j • u r (k - ((j : ℤ) + 1)) := by
  let m := s.min' hs
  have hm : m ∈ s := s.min'_mem hs
  have hlt (j : ℕ) (hj : j ∈ s.erase m) : m < j :=
    lt_of_le_of_ne (s.min'_le j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj).symm
  let lag (j : ℕ) := j - (m + 1)
  have inj : Set.InjOn lag ↑(s.erase m) := by
    intro i hi j hj he
    have := hlt i hi
    have := hlt j hj
    dsimp [lag] at he
    omega
  refine ⟨(s.erase m).image lag, fun j => (c m)⁻¹ * -c (j + (m + 1)), ?_⟩
  intro r k
  have he := h r (k + m)
  rw [← Finset.add_sum_erase _ _ hm, add_sub_cancel_right] at he
  have hv := congrArg (fun x : M => (c m)⁻¹ • x) (eq_neg_of_add_eq_zero_left he)
  change (c m)⁻¹ • c m • u r k = _ at hv
  rw [inv_smul_smul₀ (hc m hm), ← Finset.sum_neg_distrib, Finset.smul_sum] at hv
  rw [hv, Finset.sum_image inj]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := hlt j hj
  dsimp only
  rw [show lag j + (m + 1) = j by dsimp [lag]; omega,
    show k - ((lag j : ℤ) + 1) = k + m - j by dsimp [lag]; omega, mul_smul, neg_smul]

end HodgeAtoms
