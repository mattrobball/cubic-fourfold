module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public section
open scoped TensorProduct
namespace HodgeAtoms
open QRR

/-- Only the matching last cotangent power contributes to a given negative
loop coefficient. Its Laurent coefficient multiplies on the left. -/
theorem bigJFixed_last_power {Γ J : Type} [AddCommMonoid Γ]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    {H : Type} [AddCommGroup H] [Module ℂ H] (n j : ℕ)
    (g : EulerStage ω degx pos n) (x : LaurentPolynomial ℂ ⊗[ℂ] H)
    (k : ℤ) (hk : k < 0) :
    eulerLoopCoeff ω degx pos H n k (insertLaurentClass ω degx pos n j g x) =
      if j = (-k-1).toNat then
        TensorProduct.map ((LinearMap.mulRight ℂ g).comp
          (laurentToEulerStage ω degx pos n).toLinearMap) LinearMap.id x
      else 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul u h =>
    rw [insertLaurentClass_tmul, eulerLoopCoeff_def, LinearMap.rTensor_tmul]
    change (HahnSeries.single (-(j : ℤ) - 1) (laurentToEulerStage ω degx pos n u * g)).coeff k
      ⊗ₜ[ℂ] h = _
    split
    · rename_i he
      rw [show k = -(j : ℤ) - 1 by omega, HahnSeries.coeff_single_same]
      rfl
    · rename_i he
      rw [HahnSeries.coeff_single_of_ne (show k ≠ -(j : ℤ) - 1 by omega), TensorProduct.zero_tmul]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    split <;> simp

end HodgeAtoms
