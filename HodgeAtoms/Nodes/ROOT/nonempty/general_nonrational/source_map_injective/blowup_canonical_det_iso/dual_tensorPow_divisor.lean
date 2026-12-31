module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.LineBundle.Class

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

open HodgeAtoms

theorem dual_tensorPow_effective_cartier_ideal
    {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartierIdeal I) (n : ℕ) :
    Nonempty
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
          (TauCeti.tensorPow
            («ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
              I hI) n)).obj ≅
        (I ^ n).toModules) := by
  classical
  have hCartier : AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier I := by
    apply (AlgebraicGeometry.Scheme.IdealSheafData.isEffectiveCartier_iff I).mpr
    intro x
    obtain ⟨U, hx, a, ha, hUa⟩ := hI x
    exact ⟨U, hx, a, (isRegular_iff_mem_nonZeroDivisors.mpr ha).isSMulRegular, hUa⟩
  let O_D :=
    «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
      I hI
  let L := hCartier.toInvertibleSheaf
  let Ldual := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual L
  have eDual : Ldual.obj ≅ O_D.obj := by
    dsimp only [Ldual, L, O_D]
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj,
      AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
    exact SheafOfModules.dualIso (R := X.sheaf) (sheafToModulesIso I)
  have hO : TauCeti.AlgebraicGeometry.LineBundleClass.mk O_D =
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)⁻¹ := by
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk]
    exact TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr ⟨eDual.symm⟩
  have hmain : TauCeti.AlgebraicGeometry.LineBundleClass.mk
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
          (TauCeti.tensorPow O_D n)) =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.isEffectiveCartier_pow hCartier n).toInvertibleSheaf) := by
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow,
      hO,
      TauCeti.AlgebraicGeometry.LineBundleClass.mk_toInvertibleSheaf_pow hCartier n,
      inv_pow, inv_inv]
  obtain ⟨eFinal⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mp hmain
  have hsheaf : ((TauCeti.isEffectiveCartier_pow hCartier n).toInvertibleSheaf).obj =
      (I ^ n).sheaf :=
    AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj
      (I := I ^ n) (TauCeti.isEffectiveCartier_pow hCartier n)
  exact ⟨eFinal ≪≫ eqToIso hsheaf ≪≫ HodgeAtoms.sheafToModulesIso (I ^ n)⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
