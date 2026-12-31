module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Defs
import Hironaka.Scheme.BlowUp.Glue.Trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge

@[expose] public noncomputable section

open AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The generic point of an integral scheme lies off the support of every finite product of
nonzero ideal sheaves: it lies off each factor's support (a closed set containing the generic
point is everything, and a reduced scheme's ideal sheaf with full support is `⊥`), and the
support of a product is the union of the supports. -/
private theorem genericPoint_notMem_support_finsetProd
    (X : Scheme.{u}) [IsIntegral X] {n : ℕ} (I : Fin n → X.IdealSheafData)
    (hI : ∀ j : Fin n, I j ≠ ⊥) (s : Finset (Fin n)) :
    genericPoint X ∉ (∏ j ∈ s, I j).support := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty]
      have h1 : (1 : X.IdealSheafData).support = ⊥ :=
        (Scheme.IdealSheafData.support_eq_bot_iff (I := (1 : X.IdealSheafData))).mpr rfl
      rw [h1]
      exact fun h => h
  | insert a s has ih =>
      rw [Finset.prod_insert has, Scheme.IdealSheafData.support_mul]
      intro h
      rcases h with h | h
      · apply hI a
        apply Scheme.IdealSheafData.support_eq_top_iff.mp
        apply le_antisymm le_top
        exact (genericPoint_spec X).mem_closed_set_iff (I a).support.isClosed |>.mp h
      · exact ih h

/-- The blowup of an integral scheme along a finite product of nonzero ideal sheaves is
integral. -/
@[blueprint "blowup_prod_is_integral"]
theorem blowup_prod_is_integral
    (X : Scheme.{u}) [IsIntegral X] {n : ℕ} (I : Fin n → X.IdealSheafData)
    (hI : ∀ j : Fin n, I j ≠ ⊥) :
    IsIntegral (∏ j : Fin n, I j).blowUp := by
  have hη : genericPoint X ∉ (∏ j : Fin n, I j).support :=
    genericPoint_notMem_support_finsetProd X I hI Finset.univ
  obtain ⟨y, -⟩ := exists_π_eq_of_notMem_support _ hη
  rcases hironakaIntegralSchemeBlowUpEmptyOrIntegral X (∏ j : Fin n, I j) with hE | hInt
  · exact (hE.false y).elim
  · exact hInt

end HodgeAtoms
