module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.integral_multiple.finite_homology_integral_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.kernel_torsion_algebraic

public section

open CategoryTheory

namespace HodgeAtoms

/-- If an integral singular homology class rationalizes to zero, it has finite
additive order, provided the plain integral homology group is finitely generated. -/
@[blueprint "integral_homology_torsion_of_rationalization"]
theorem integralHomology_torsion_of_rationalization_eq_zero (X : TopCat.{0}) (k : ℕ)
    [Module.Finite ℤ
      ↥(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj X)]
    (c : ↥(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X))
    (hc : ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).map
        (ModuleCat.ofHom
          ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp
            ULift.moduleEquiv.toLinearMap))).app X ≫
      ((ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)).singularHomologyFunctorObjCompIso
        (ModuleCat.of ℚ ℚ) k).inv.app X).hom c = 0)) :
    ∃ n : ℕ, n ≠ 0 ∧ n • c = 0 := by
  have e : ↥(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj X) ≃ₗ[ℤ]
      ↥(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :=
    (TauCeti.uliftIntHomologyIso X k).symm.toLinearEquiv
  haveI : Module.Finite ℤ
      ↥(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :=
    Module.Finite.equiv e
  apply masterNumericalPairingKernel_kernelTorsionAlgebraic
  intro g
  obtain ⟨a, ha⟩ := exists_integral_cohomology_pairing X k g
  have hac := ha c
  dsimp only at hac
  have h1 := congrArg
    ((X.singularCohomologyDualEquiv k) ((integralCoefficientMap X k).hom a)) hc
  exact Int.cast_eq_zero.mp (hac.symm.trans (h1.trans (map_zero _)))

end HodgeAtoms
