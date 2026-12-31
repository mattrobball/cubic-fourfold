module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperGrading
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».bulk_monomial_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading.super_poly_parity_split

public noncomputable section

namespace HodgeAtoms

open BlowupCoefficientRings

/-- A native degree piece lies in the matching parity piece. -/
theorem natConeBulkSuperGrading_le_parity (d : {a : ℕ // 0 < a} → ℕ) (w : ℤ) :
    (natConeBulkSuperGrading ℂ d).piece w ≤
      ⨆ t : ℤ, CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (t, (w : ZMod 2)) := by
  refine le_trans (le_of_eq (natConeBulkSuperGrading_piece ℂ d w)) ?_
  refine iSup_le fun p => ?_
  by_cases hp : p = (w : ZMod 2)
  · subst p
    exact le_iSup (fun t : ℤ => CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (t, (w : ZMod 2))) w
  · exact le_trans (le_of_eq
      (CountableSuperPolynomialAlgebra.homogeneousComponent_eq_bot_of_parity_ne ℂ d w p hp)) bot_le

/-- Homogeneous bulk polynomials commute with the sign of their integer degrees. -/
theorem coneBulkSuperGrading_supercomm {R : Type} [CommRing R] (d : {a : ℕ // 0 < a} → ℕ)
    (u v : ℤ) (x y : ConeBulkSuperPoly R d) (hx : x ∈ (coneBulkSuperGrading R d).piece u)
    (hy : y ∈ (coneBulkSuperGrading R d).piece v) :
    x * y = if (u : ZMod 2) = 1 ∧ (v : ZMod 2) = 1 then -(y * x) else y * x := by
  classical
  let α := bulkSuperParityAlgEquiv R d
  have hle : ∀ w : ℤ, (natConeBulkSuperGrading R d).piece w ≤
      ⨆ t : ℤ, CountableSuperPolynomialAlgebra.homogeneousComponent R d (t, (w : ZMod 2)) := by
    intro w
    refine le_trans (le_of_eq (natConeBulkSuperGrading_piece R d w)) ?_
    refine iSup_le fun p => ?_
    by_cases hp : p = (w : ZMod 2)
    · subst p
      exact le_iSup
        (fun t : ℤ => CountableSuperPolynomialAlgebra.homogeneousComponent R d (t, (w : ZMod 2))) w
    · exact le_trans (le_of_eq
        (CountableSuperPolynomialAlgebra.homogeneousComponent_eq_bot_of_parity_ne R d w p hp)) bot_le
  have hu := (mem_coneBulkSuperGrading_piece R d u x).mp hx
  have hv := (mem_coneBulkSuperGrading_piece R d v y).mp hy
  have hu' := hle u hu
  have hv' := hle v hv
  obtain ⟨π, hsum, hidem, hmem, hfix, hgrade, hfil, hone, hmul, hcomm, hgen⟩ :=
    superPoly_parity_split (R := R) d
  have hraw := hcomm (u : ZMod 2) (v : ZMod 2) hu' hv'
  apply α.symm.injective
  by_cases h : (u : ZMod 2) = 1 ∧ (v : ZMod 2) = 1
  · have hc : α.symm x * α.symm y = -(α.symm y * α.symm x) := by
      exact hraw.trans (ite_eq_left h)
    calc
      α.symm (x * y) = α.symm x * α.symm y := map_mul α.symm x y
      _ = -(α.symm y * α.symm x) := hc
      _ = α.symm (-(y * x)) :=
        ((map_neg α.symm (y * x)).trans (congrArg Neg.neg (map_mul α.symm y x))).symm
      _ = α.symm (if (u : ZMod 2) = 1 ∧ (v : ZMod 2) = 1 then -(y * x) else y * x) :=
        congrArg α.symm (ite_eq_left h).symm
  · have hc : α.symm x * α.symm y = α.symm y * α.symm x := by
      exact hraw.trans (ite_eq_right h)
    calc
      α.symm (x * y) = α.symm x * α.symm y := map_mul α.symm x y
      _ = α.symm y * α.symm x := hc
      _ = α.symm (y * x) := (map_mul α.symm y x).symm
      _ = α.symm (if (u : ZMod 2) = 1 ∧ (v : ZMod 2) = 1 then -(y * x) else y * x) :=
        congrArg α.symm (ite_eq_right h).symm

end HodgeAtoms
