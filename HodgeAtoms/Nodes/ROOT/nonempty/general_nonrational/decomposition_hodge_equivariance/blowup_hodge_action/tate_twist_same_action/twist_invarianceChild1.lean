module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import Mathlib.Algebra.DirectSum.Module

@[expose] public section

noncomputable section

open scoped DirectSum

universe u

namespace HodgeAtoms.TwistInvariance

/-- For a rational Hodge structure `D` on a finite-dimensional rational vector space `H` and an
integer `m`, the Tate twist `D(m)` is the rational Hodge structure on the same underlying space
whose bidegree `(p, q)` piece is the bidegree `(p + m, q + m)` piece of `D`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invariance.child1"]
def tateTwist {H : Type u} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) (m : ℤ) : RationalHodgeStructure H where
  piece pq := D.piece (pq.1 + m, pq.2 + m)
  isInternal := by
    let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
      { toFun := fun pq => (pq.1 + m, pq.2 + m)
        invFun := fun pq => (pq.1 - m, pq.2 - m)
        left_inv := by intro pq; ext <;> simp
        right_inv := by intro pq; ext <;> simp }
    have hA :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top D.piece).mp D.isInternal
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
    · have hind : iSupIndep (D.piece ∘ e) := hA.1.comp e.injective
      have hfun : D.piece ∘ e = fun pq => D.piece (pq.1 + m, pq.2 + m) := by
        funext pq
        rfl
      rw [← hfun]
      exact hind
    · have hsup : (⨆ pq, D.piece (e pq)) = ⨆ rs, D.piece rs := e.iSup_comp
      have hfun : (fun pq => D.piece (e pq)) = fun pq => D.piece (pq.1 + m, pq.2 + m) := by
        funext pq
        rfl
      rw [congrArg iSup hfun.symm]
      exact hsup.trans hA.2
  finite_support := by
    let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
      { toFun := fun pq => (pq.1 + m, pq.2 + m)
        invFun := fun pq => (pq.1 - m, pq.2 - m)
        left_inv := by intro pq; ext <;> simp
        right_inv := by intro pq; ext <;> simp }
    have hset :
        {pq : ℤ × ℤ | D.piece (pq.1 + m, pq.2 + m) ≠ ⊥} =
          e ⁻¹' {rs | D.piece rs ≠ ⊥} := by
      ext pq
      simp [e]
    rw [hset]
    exact D.finite_support.preimage (fun _ _ _ _ h => e.injective h)
  conj_piece pq := D.conj_piece (pq.1 + m, pq.2 + m)

end HodgeAtoms.TwistInvariance

end
