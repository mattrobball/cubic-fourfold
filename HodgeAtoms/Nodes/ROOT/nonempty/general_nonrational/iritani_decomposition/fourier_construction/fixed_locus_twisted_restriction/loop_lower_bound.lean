module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
public section
namespace HodgeAtoms
open QRR

open scoped TensorProduct

/-- Any element of an Euler loop stage has a lower bound for its Laurent coefficients:
only finitely many `z`-coefficients can be nonzero below some `L : ℤ`. -/
@[blueprint "HodgeAtoms.eulerLoopCoeff_bddBelow"]
theorem eulerLoopCoeff_bddBelow
    {Γ J H : Type} [AddCommMonoid Γ] [LinearOrder J] [AddCommGroup H] [Module ℂ H]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (n : ℕ) (x : EulerLoopStage ω degx pos H n) :
    ∃ L : ℤ, ∀ k < L, eulerLoopCoeff ω degx pos H n k x = 0 := by
  induction x using TensorProduct.inductionOn with
  | add a c ha hc =>
      obtain ⟨L₁, h₁⟩ := ha
      obtain ⟨L₂, h₂⟩ := hc
      refine ⟨min L₁ L₂, fun k hk => ?_⟩
      rw [map_add, h₁ k (lt_of_lt_of_le hk (min_le_left _ _)),
        h₂ k (lt_of_lt_of_le hk (min_le_right _ _)), add_zero]
  | tmul f φ =>
      refine ⟨f.order, fun k hk => ?_⟩
      rw [eulerLoopCoeff_def, LinearMap.rTensor_tmul]
      show f.coeff k ⊗ₜ[ℂ] φ = 0
      rw [HahnSeries.coeff_eq_zero_of_lt_order hk, TensorProduct.zero_tmul]

end HodgeAtoms
