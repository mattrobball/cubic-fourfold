module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral.generic_point_off_center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic

public section

open AlgebraicGeometry CategoryTheory

/-- The blowup of an integral smooth finite-type complex scheme along a proper smooth
closed subscheme is integral. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral"]
theorem HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral
    (Y : Scheme) (f : Y ⟶ Spec (CommRingCat.of ℂ))
    [IsIntegral Y] [ConnectedSpace Y] [Smooth f] [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (I : Y.IdealSheafData) [Smooth (I.subschemeι ≫ f)]
    (hproper : ¬ IsIso I.subschemeι) :
    IsIntegral (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup Y I).1 := by
  have hgeneric := HodgeAtoms.generic_point_off_center Y f I hproper
  let W : Y.Opens := I.support.compl
  have hηW : genericPoint Y ∈ W := by
    change genericPoint Y ∉ I.supportSet
    exact hgeneric.1
  let Bopen : I.blowUp.Opens := I.blowUpπ ⁻¹ᵁ W
  let f' : (Bopen : Scheme) ⟶ (W : Scheme) := I.blowUpπ ∣_ W
  have hIso : IsIso f' := by
    dsimp [f', Bopen, W]
    exact Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I
  have hpoint : Nonempty I.blowUp := by
    let e := asIso f'
    exact ⟨(e.inv ⟨genericPoint Y, hηW⟩).1⟩
  rcases HodgeAtoms.hironakaIntegralSchemeBlowUpEmptyOrIntegral Y I with hEmpty | hIntegral
  · exact False.elim (hEmpty.false hpoint.some)
  · simpa [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup] using hIntegral
