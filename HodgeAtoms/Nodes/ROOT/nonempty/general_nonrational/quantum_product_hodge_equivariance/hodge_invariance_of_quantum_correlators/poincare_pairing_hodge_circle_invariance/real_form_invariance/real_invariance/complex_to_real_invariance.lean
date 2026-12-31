module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.Analysis.Complex.Circle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.rationalRealFormEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.rationalRealFormEquiv.api

@[expose] public section

namespace HodgeAtoms

open scoped TensorProduct
open TauCeti TauCeti.Hodge

/-- Complex invariance implies real invariance via the tower identification. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.real_invariance.complex_to_real_invariance"]
theorem complex_to_real_invariance
    {H : Type*} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (B_Q_form : LinearMap.BilinForm ℚ H)
    (D : RationalHodgeStructure H)
    (hC : ∀ (z : Circle) (α β : ℂ ⊗[ℚ] H),
      LinearMap.BilinForm.baseChange ℂ B_Q_form (D.complexWeightAction z α)
        (D.complexWeightAction z β) =
        LinearMap.BilinForm.baseChange ℂ B_Q_form α β)
    (z : Circle) (x y : ℝ ⊗[ℚ] H) :
    LinearMap.BilinForm.baseChange ℝ B_Q_form
        (CircleAction.circle_action D z x) (CircleAction.circle_action D z y) =
      LinearMap.BilinForm.baseChange ℝ B_Q_form x y := by
  have hsmulℂ : ∀ (c : ℂ) (y : H), c ⊗ₜ[ℚ] y = c • (1 ⊗ₜ[ℚ] y) := fun c y => by
    simp [TensorProduct.smul_tmul']
  have hB' : ∀ (z : Circle) (x : ℝ ⊗[ℚ] H),
      D.complexWeightAction z
          (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x)) =
        TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H
          (1 ⊗ₜ[ℝ] (CircleAction.circle_action D z x)) := by
    intro z x
    rw [(CircleAction.circle_action_complexification D).1 x,
        ← CircleAction.circle_action_apply,
        (CircleAction.circle_action_complexification D).1 (CircleAction.circle_action D z x)]
  have hA : ∀ x x' : ℝ ⊗[ℚ] H,
      LinearMap.BilinForm.baseChange ℂ B_Q_form
          (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x))
          (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x')) =
        (LinearMap.BilinForm.baseChange ℝ B_Q_form x x' : ℂ) := by
    have hsmulℝ : ∀ (r : ℝ) (y : H), r ⊗ₜ[ℚ] y = r • (1 ⊗ₜ[ℚ] y) := fun r y => by
      simp [TensorProduct.smul_tmul']
    have hA1 : ∀ (y : H) (x' : ℝ ⊗[ℚ] H),
        LinearMap.BilinForm.baseChange ℂ B_Q_form (1 ⊗ₜ[ℚ] y)
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x')) =
          (LinearMap.BilinForm.baseChange ℝ B_Q_form (1 ⊗ₜ[ℚ] y) x' : ℂ) := by
      intro y x'
      induction x' using TensorProduct.inductionOn with
      | tmul r' h' =>
        rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
            LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul]
        simp only [one_mul]
        rw [RCLike.real_smul_eq_coe_mul, mul_one]
        rw [← map_rat_smul (algebraMap ℝ ℂ) (B_Q_form y h') r']
        rfl
      | add x1 x2 ih1 ih2 =>
        simp only [TensorProduct.tmul_add, map_add, ih1, ih2, Complex.ofReal_add]
    intro x x'
    induction x using TensorProduct.inductionOn with
    | tmul r y =>
      rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, hsmulℂ (r • (1 : ℂ)) y,
        map_smul, LinearMap.smul_apply]
      have e := hA1 y x'
      rw [e, hsmulℝ r y, map_smul, LinearMap.smul_apply, RCLike.real_smul_eq_coe_mul, mul_one,
        smul_eq_mul, smul_eq_mul]
      exact (RCLike.ofReal_mul r _).symm
    | add x1 x2 ih1 ih2 =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, ih1, ih2,
        Complex.ofReal_add]
  have hCx := hC z
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x))
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] y))
  rw [hB' z x, hB' z y, hA (CircleAction.circle_action D z x) (CircleAction.circle_action D z y),
    hA x y] at hCx
  exact (Complex.ofReal_injective) (by exact hCx)

end HodgeAtoms
