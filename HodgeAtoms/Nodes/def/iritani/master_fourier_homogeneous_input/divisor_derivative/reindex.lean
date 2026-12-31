module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module.api
import Mathlib.Data.Fin.SuccPred

public section

namespace HodgeAtoms

/-- Moving a chosen index of a finite type `Fin N` to position `0`: every index is
the value at `0` of some equivalence `Fin (N - 1 + 1) ≃ Fin N`. -/
theorem finUnitReindex {N : ℕ} (one : Fin N) :
    ∃ equ : Fin (N - 1 + 1) ≃ Fin N, equ 0 = one := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le one.val) one.isLt
  have hL : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.succ_le_of_lt hN)
  haveI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  haveI : NeZero (N - 1 + 1) := ⟨by rw [hL]; exact Nat.ne_of_gt hN⟩
  refine ⟨(finCongr hL).trans (Equiv.swap 0 one), ?_⟩
  rw [Equiv.trans_apply]
  have h0 : finCongr hL 0 = (0 : Fin N) := by
    ext
    simp
  rw [h0]
  exact Equiv.swap_apply_left _ _

/-- The canonical enumeration of the bulk coordinates: the pair `(j, k)` of
`Fin (L + 1) × ℕ` is the positive natural `k * (L + 1) + (j + 1)`, inverse
to `equivariantBulkIndex L`. -/
theorem equivariantBulkIndex_canonical (L : ℕ) (q : Fin (L + 1) × ℕ) :
    equivariantBulkIndex L ⟨q.2 * (L + 1) + q.1.val + 1, Nat.succ_pos _⟩ = q := by
  apply Prod.ext
  · apply Fin.ext
    rw [equivariantBulkIndex_def]
    simp only [Fin.val_ofNat]
    rw [show q.2 * (L + 1) + q.1.val + 1 - 1 = q.2 * (L + 1) + q.1.val by omega,
      add_comm (q.2 * (L + 1)) q.1.val, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt q.1.isLt
  · rw [equivariantBulkIndex_def]
    simp only
    have hL1 : 0 < L + 1 := Nat.succ_pos L
    rw [show q.2 * (L + 1) + q.1.val + 1 - 1 = q.2 * (L + 1) + q.1.val by omega,
      add_comm (q.2 * (L + 1)) q.1.val, Nat.add_mul_div_right _ _ hL1,
      Nat.div_eq_of_lt q.1.isLt]
    simp

/-- The inverse direction of the canonical enumeration of the bulk coordinates. -/
theorem equivariantBulkIndex_canonical_left (L : ℕ) (a : {a : ℕ // 0 < a}) :
    (⟨(equivariantBulkIndex L a).2 * (L + 1) + (equivariantBulkIndex L a).1.val + 1,
      Nat.succ_pos _⟩ : {a : ℕ // 0 < a}) = a := by
  apply Subtype.ext
  rw [equivariantBulkIndex_def]
  simp only [Fin.val_ofNat]
  have hdm := Nat.div_add_mod' (a.1 - 1) (L + 1)
  have h1 : a.1 - 1 + 1 = a.1 := by have h2 := a.2; omega
  omega

end HodgeAtoms
