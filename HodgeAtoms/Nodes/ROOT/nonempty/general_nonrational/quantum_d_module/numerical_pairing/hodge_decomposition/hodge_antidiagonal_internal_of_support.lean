module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Finset.NatAntidiagonal

public section

namespace HodgeAtoms

/-- An integer-indexed direct sum supported on `[0, k]` can be indexed by the
pairs of natural numbers adding to `k`. -/
@[blueprint "hodge_antidiagonal_internal_of_support"]
theorem hodgeAntidiagonalInternalOfSupport {R V : Type*}
    [Ring R] [AddCommGroup V] [Module R V]
    {k : ℕ} {P : ℤ → Submodule R V}
    (hP : DirectSum.IsInternal P)
    (hOut : ∀ p, p < 0 ∨ (k : ℤ) < p → P p = ⊥) :
    DirectSum.IsInternal (fun i : ↥(Finset.antidiagonal k) => P (i.val.1 : ℤ)) := by
  have hinj : Function.Injective (fun i : ↥(Finset.antidiagonal k) => (i.val.1 : ℤ)) := by
    intro i j hij
    exact (Finset.Nat.antidiagonalEquivFin k).injective
      (Fin.ext (Int.ofNat_inj.mp hij))
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (A := fun i : ↥(Finset.antidiagonal k) => P (i.val.1 : ℤ)) ?_ ?_
  · exact hP.submodule_iSupIndep.comp hinj
  · rw [← hP.submodule_iSup_eq_top]
    apply le_antisymm
    · exact iSup_le fun _ => le_iSup P _
    · apply iSup_le
      intro z
      by_cases hz : 0 ≤ z ∧ z ≤ (k : ℤ)
      · have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.1
        let i : ↥(Finset.antidiagonal k) :=
          ⟨(z.toNat, k - z.toNat), Finset.mem_antidiagonal.mpr (by omega)⟩
        simpa only [i, hcast] using
          (le_iSup (fun j : ↥(Finset.antidiagonal k) => P (j.val.1 : ℤ)) i)
      · rw [hOut z (by omega)]
        exact bot_le

end HodgeAtoms
