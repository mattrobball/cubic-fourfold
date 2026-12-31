module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».bulk_involution_homogeneous

public section

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The bulk parity involution acts on a homogeneous element by its degree parity. -/
theorem coneBulkSuperParityMap_of_mem (R : Type) [CommRing R] (d : ℕ+ → ℕ) (w : ℤ)
    (x : ConeBulkSuperPoly R d) (hx : x ∈ (coneBulkSuperGrading R d).piece w) :
    coneBulkSuperParityMap R d x = if (w : ZMod 2) = 1 then -x else x := by
  classical
  let α := bulkSuperParityAlgEquiv R d
  have heq : (natConeBulkSuperGrading R d).piece w =
      CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, (w : ZMod 2)) := by
    apply le_antisymm
    · refine le_trans (le_of_eq (natConeBulkSuperGrading_piece R d w)) ?_
      refine iSup_le fun p => ?_
      by_cases hp : p = (w : ZMod 2)
      · subst p
        exact le_rfl
      · exact le_trans (le_of_eq
          (CountableSuperPolynomialAlgebra.homogeneousComponent_eq_bot_of_parity_ne R d w p hp)) bot_le
    · exact le_trans (le_iSup
        (fun p : ZMod 2 => CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p))
        (w : ZMod 2)) (le_of_eq (natConeBulkSuperGrading_piece R d w).symm)
  have hx' : α.symm x ∈ CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, (w : ZMod 2)) :=
    (le_of_eq heq) ((mem_coneBulkSuperGrading_piece R d w x).mp hx)
  have hn := natBulkSuperParityMap_homogeneous R d (w : ZMod 2) (α.symm x)
    (Submodule.mem_iSup_of_mem w hx')
  have ht : α (natBulkSuperParityMap R d (α.symm x)) = coneBulkSuperParityMap R d x :=
    (bulkSuperParityAlgEquiv_map_involute R d (α.symm x)).trans
      (congrArg (coneBulkSuperParityMap R d) (α.apply_symm_apply x))
  by_cases h : (w : ZMod 2) = 1
  · have hn' : natBulkSuperParityMap R d (α.symm x) = -(α.symm x) := hn.trans (ite_eq_left h)
    calc
      coneBulkSuperParityMap R d x = α (natBulkSuperParityMap R d (α.symm x)) := ht.symm
      _ = α (-(α.symm x)) := congrArg α hn'
      _ = -x := (map_neg α (α.symm x)).trans (congrArg Neg.neg (α.apply_symm_apply x))
      _ = if (w : ZMod 2) = 1 then -x else x := (ite_eq_left h).symm
  · have hn' : natBulkSuperParityMap R d (α.symm x) = α.symm x := hn.trans (ite_eq_right h)
    calc
      coneBulkSuperParityMap R d x = α (natBulkSuperParityMap R d (α.symm x)) := ht.symm
      _ = α (α.symm x) := congrArg α hn'
      _ = x := α.apply_symm_apply x
      _ = if (w : ZMod 2) = 1 then -x else x := (ite_eq_right h).symm

end HodgeAtoms
