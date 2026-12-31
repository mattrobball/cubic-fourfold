module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.kernel_torsion_algebraic

public section

open CategoryTheory

namespace HodgeAtoms

/-- The UCT step for integral singular homology: if the integral homology module in degree two
is finitely generated and a homology class is annihilated by every integral degree-two
cohomology class under the integral Kronecker pairing, then the class has finite additive
order. Surjectivity of the Kronecker map (universal coefficient theorem over the hereditary
ring `Z`) reduces this to separation by integer linear functionals. -/
@[blueprint "master_numerical_pairing_kernel.kernel_torsion_uct"]
theorem masterNumericalPairingKernel_kernelTorsionUCT {X : TopCat.{0}}
    [Module.Finite ℤ
      ↥(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj X)]
    (x : ↥(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj X))
    (hx : ∀ a : X.integralCohomology 2, X.integralKronecker 2 a x = 0) :
    ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := by
  have hsurj : Function.Surjective (X.integralKronecker 2) := by
    intro φ
    obtain ⟨c, hc⟩ := (TopCat.singularKronecker_surjective (k := ℤ) X
      (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) 2) (ModuleCat.ofHom φ)
    refine ⟨(X.integralCohomologyEquiv 2).symm c, ?_⟩
    ext y
    rw [TopCat.integralKronecker_def]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hc]
    rfl
  haveI : Module.Finite ℤ
      ↥(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj X) := inferInstance
  have key : ∀ φ : ↥(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj X) →ₗ[ℤ] ℤ, φ x = 0 := by
    intro φ
    obtain ⟨a, ha⟩ := hsurj φ
    rw [← ha]
    exact hx a
  exact masterNumericalPairingKernel_kernelTorsionAlgebraic x key

end HodgeAtoms
