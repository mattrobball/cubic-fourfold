module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module
import Mathlib.Logic.Equiv.Fin.Basic

public section

namespace HodgeAtoms

/-- The quotient and remainder enumeration of the equivariant bulk indices
is a bijection, also after reordering the basis. -/
theorem equivariantBulkIndexEquiv_exists (L : ℕ) (σ : Equiv.Perm (Fin (L + 1))) :
    ∃ e : {a : ℕ // 0 < a} ≃ (Fin (L + 1) ×ₗ ℕ), ∀ a,
      ofLex (e a) = (σ (equivariantBulkIndex L a).1, (equivariantBulkIndex L a).2) := by
  let lower : {a : ℕ // 0 < a} ≃ ℕ := {
    toFun := fun a => a.val - 1
    invFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
    left_inv := by intro a; apply Subtype.ext; simp; omega
    right_inv := by intro n; simp
  }
  exact ⟨(((lower.trans (Nat.divModEquiv (L + 1))).trans (Equiv.prodComm _ _)).trans
    (σ.prodCongr (Equiv.refl ℕ))).trans toLex, fun _ => rfl⟩

end HodgeAtoms
