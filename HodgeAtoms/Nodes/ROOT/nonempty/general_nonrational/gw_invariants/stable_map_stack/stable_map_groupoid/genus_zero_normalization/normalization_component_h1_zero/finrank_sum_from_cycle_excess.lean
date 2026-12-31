module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_component_h1_zero.finrank_sum_from_cycle_excess"]
theorem finrank_sum_from_cycle_excess
    {V Q : Type*} [Fintype V] [Fintype Q]
    (d : V → ℕ)
    (hcount : Fintype.card V ≤ Fintype.card Q + 1)
    (hformula :
      (∑ v : V, (d v : ℤ)) + (Fintype.card Q : ℤ) -
        (Fintype.card V : ℤ) + 1 = 0) :
    ∀ v : V, d v = 0 := by
  have hsum : (∑ v : V, (d v : ℤ)) = 0 := by
    have hcycle : (Fintype.card Q : ℤ) - (Fintype.card V : ℤ) + 1 ≥ 0 := by
      omega
    have hterms : 0 ≤ ∑ v : V, (d v : ℤ) := by
      apply Finset.sum_nonneg
      intro v hv
      exact_mod_cast (Nat.zero_le (d v))
    omega
  have hsumNat : (∑ v : V, d v) = 0 := by
    have hcast : (↑(∑ v : V, d v) : ℤ) = 0 := by
      simpa only [Nat.cast_sum] using hsum
    exact_mod_cast hcast
  intro v
  exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := d)
    (fun w _ => Nat.zero_le (d w))).mp hsumNat v (Finset.mem_univ v)

end HodgeAtoms
