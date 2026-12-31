module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.numerical_degree_tensor_additive
import TauCeti.AlgebraicGeometry.LineBundle.Class

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

namespace HodgeAtoms

/-- The dual ideal bundle and the divisor bundle have the same numerical degree. -/
theorem degree_dual_toInvertibleSheaf_eq_divisor {V : Scheme}
    (a : V ⟶ Spec (CommRingCat.of ℂ)) [IsProper a] (J : V.IdealSheafData)
    (hJ : J.IsEffectiveCartier) (hI : J.IsEffectiveCartierIdeal)
    (δ : oneCycleGroup V ⧸ (⨅ L : InvertibleSheaf V, (oneCyclePairing a L).ker)) :
    degreeOnNumericalQuotient a hJ.toInvertibleSheaf.dual δ =
      degreeOnNumericalQuotient a
        («ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf» J hI) δ := by
  have h := effectiveCartierDivisorInvertibleSheaf_class J hI hJ
  rw [LineBundleClass.inv_mk, LineBundleClass.mk_eq_mk_iff] at h
  obtain ⟨e⟩ := h
  exact (numericalDegreeTensorAdditive a).2.1 _ _ ⟨ObjectProperty.isoMk _ e.symm⟩ δ

end HodgeAtoms
