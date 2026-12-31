module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopTransition
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function

public section

open scoped TensorProduct

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  {H : Type} [Ring H] [Algebra ℂ H]

/-- Coefficient extraction commutes with the stage transition: applying the stage transition
`P / I_(n+2) → P / I_(n+1)` to the coefficients of an element of stage `n + 1` of the loop
module is the coefficient extraction of its transition to stage `n`. -/
theorem loopCoeff_loopTransition (n : ℕ) (k : ℤ) (t : LoopStage ω degx pos H (n + 1)) :
    TensorProduct.map (stageTransition ω degx pos n).toLinearMap LinearMap.id
        (loopCoeff ω degx pos (n + 1) k t)
      = loopCoeff ω degx pos n k (loopTransition ω degx pos H n t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f x =>
    simp [loopCoeff, loopTransition, laurentTransition, HahnSeries.map_coeff]

/-- On a pure tensor, `loopCoeff` extracts the coefficient of the Laurent factor. -/
theorem loopCoeff_tmul (n : ℕ) (k : ℤ) (f : LaurentSeries (Stage ω degx pos n)) (x : H) :
    loopCoeff ω degx pos n k (f ⊗ₜ[ℂ] x) = (f.coeff k) ⊗ₜ[ℂ] x := by
  simp [loopCoeff, LinearMap.rTensor_tmul]

end HodgeAtoms.QRR
