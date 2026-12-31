module

public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs

public meta import HodgeAtoms.Blueprint.Attr

public import Hironaka.Scheme.Modules.IdealSheafFinite
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open scoped AlgebraicGeometry

universe u

namespace HodgeAtoms


@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible"]
theorem «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible»
    {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartierIdeal I) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
      ((ihom I.toModules).obj (SheafOfModules.unit X.ringCatSheaf)) := by
  have hCartier : I.IsEffectiveCartier := by
    apply (Scheme.IdealSheafData.isEffectiveCartier_iff I).mpr
    intro x
    obtain ⟨U, hx, a, ha, hUa⟩ := hI x
    exact ⟨U, hx, a, (isRegular_iff_mem_nonZeroDivisors.mpr ha).isSMulRegular, hUa⟩
  let L := hCartier.toInvertibleSheaf.dual
  have e : L.obj ≅ ((ihom I.toModules).obj (SheafOfModules.unit X.ringCatSheaf)) := by
    dsimp only [L]
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj,
      Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
    exact SheafOfModules.dualIso (R := X.sheaf) (sheafToModulesIso I)
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso e L.property

end HodgeAtoms
