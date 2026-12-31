module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twisted_cone_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import Mathlib.LinearAlgebra.TensorProduct.Basis
public section
namespace HodgeAtoms
open QRR

open scoped TensorProduct


/-- Two elements of an Euler loop stage with a chosen basis of the coefficient algebra are equal if all their Laurent coefficients agree. -/
theorem eulerLoopCoeff_ext_of_basis
    {Γ J H : Type} [AddCommMonoid Γ] [LinearOrder J] [Ring H] [Algebra ℂ H]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    {ι : Type} [DecidableEq ι] (b : Module.Basis ι ℂ H) (n : ℕ)
    (x y : EulerLoopStage ω degx pos H n)
    (h : ∀ k, eulerLoopCoeff ω degx pos H n k x = eulerLoopCoeff ω degx pos H n k y) :
    x = y := by
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  apply Finsupp.ext
  intro i
  apply HahnSeries.ext
  funext k
  have coord (v : EulerLoopStage ω degx pos H n) :
      ((TensorProduct.equivFinsuppOfBasisRight b v) i).coeff k =
        TensorProduct.equivFinsuppOfBasisRight b (eulerLoopCoeff ω degx pos H n k v) i := by
    rw [eulerLoopCoeff_def]
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, Finsupp.add_apply, HahnSeries.coeff_add, ha, hc]
    | tmul a c =>
      rw [LinearMap.rTensor_tmul]
      simp only [TensorProduct.equivFinsuppOfBasisRight_apply_tmul, Finsupp.mapRange_apply,
        HahnSeries.coeff_smul]
      rfl
  rw [coord, coord, h]

end HodgeAtoms
