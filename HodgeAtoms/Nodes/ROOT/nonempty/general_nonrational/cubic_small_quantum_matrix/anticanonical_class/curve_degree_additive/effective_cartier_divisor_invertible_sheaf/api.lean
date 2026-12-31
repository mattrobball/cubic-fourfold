module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import TauCeti.AlgebraicGeometry.LineBundle.Dual

public section

open AlgebraicGeometry CategoryTheory MonoidalClosed
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The class of the divisor line bundle of an effective Cartier ideal sheaf is the inverse
of the class of the ideal sheaf itself. -/
theorem effectiveCartierDivisorInvertibleSheaf_class
    {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartierIdeal I)
    (hC : I.IsEffectiveCartier) :
    LineBundleClass.mk
        («ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
          I hI) =
      (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹ := by
  rw [LineBundleClass.inv_mk, LineBundleClass.mk_eq_mk_iff]
  refine ⟨Iso.symm ?_⟩
  change hC.toInvertibleSheaf.dual.obj ≅
    (ihom I.toModules).obj (SheafOfModules.unit X.ringCatSheaf)
  rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj,
    Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
  exact SheafOfModules.dualIso (R := X.sheaf) (sheafToModulesIso I)

end HodgeAtoms
