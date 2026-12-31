module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Geometry.Hodge.Realification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.rationalRealFormEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.rationalRealFormEquiv.api
public section
open scoped DirectSum TensorProduct
open TauCeti TauCeti.Hodge
universe u
namespace HodgeAtoms.CircleAction
variable {W : Type u} [AddCommGroup W] [Module ℂ W]
variable {ω : Conjugation W}


namespace Bigrading





end Bigrading


/-- On pure tensors the real form is induced by `ℝ ↪ ℂ`: `r ⊗ h ↦ (r : ℂ) ⊗ h`. -/
@[simp, blueprint "ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action.rational_real_form_tmul"]
theorem rationalRealFormEquiv_tmul (H : Type u) [AddCommGroup H] [Module ℚ H]
    (r : ℝ) (x : H) :
    (rationalRealFormEquiv H (r ⊗ₜ[ℚ] x) : ℂ ⊗[ℚ] H) = (r : ℂ) ⊗ₜ[ℚ] x := by
  have hR := (isBaseChange_ratTensorMap ℝ H).equiv_symm_apply x
  have ha : (isBaseChange_ratTensorMap ℝ H).equiv.symm (r ⊗ₜ[ℚ] x) = r ⊗ₜ[ℤ] x := by
    have : r ⊗ₜ[ℚ] x = r • ratTensorMap ℝ H x := by
      rw [ratTensorMap_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this, map_smul, hR, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  change TauCeti.Hodge.realificationComplexEquiv (isBaseChange_ratTensorMap ℂ H)
    (1 ⊗ₜ[ℝ] ((isBaseChange_ratTensorMap ℝ H).equiv.symm (r ⊗ₜ[ℚ] x))) = _
  rw [ha, TauCeti.Hodge.realificationComplexEquiv_tmul_tmul]
  simp only [TauCeti.ratTensorMap_apply, one_mul]
  change (r : ℂ) • (1 ⊗ₜ[ℚ] x) = (r : ℂ) ⊗ₜ[ℚ] x
  calc
    (r : ℂ) • (1 ⊗ₜ[ℚ] x) = ((r : ℂ) • (1 : ℂ)) ⊗ₜ[ℚ] x := rfl
    _ = (r : ℂ) ⊗ₜ[ℚ] x := by simp

/-- The real-part map `ℂ ⊗[ℚ] H → ℝ ⊗[ℚ] H`: Tau Ceti's real part on the realification,
transported through the comparison equivalences. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action.rational_real_part"]
noncomputable def rationalRealPart (H : Type u) [AddCommGroup H] [Module ℚ H] :
    (ℂ ⊗[ℚ] H) →ₗ[ℝ] (ℝ ⊗[ℚ] H) :=
  (isBaseChange_ratTensorMap ℝ H).equiv.toLinearMap ∘ₗ
    (TauCeti.realPart (W := TauCeti.Hodge.Realification H)) ∘ₗ
      ((TauCeti.Hodge.realificationComplexEquiv
        (isBaseChange_ratTensorMap ℂ H)).symm.toLinearMap.restrictScalars ℝ)

/-- The real part retracts the real form: `Re (ι x) = x`. -/
@[simp, blueprint "ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action.rational_real_part_retraction"]
theorem rationalRealPart_realForm (H : Type u) [AddCommGroup H] [Module ℚ H]
    (x : ℝ ⊗[ℚ] H) :
    rationalRealPart H (rationalRealFormEquiv H x : ℂ ⊗[ℚ] H) = x := by
  change (isBaseChange_ratTensorMap ℝ H).equiv
    (TauCeti.realPart (W := TauCeti.Hodge.Realification H)
      ((TauCeti.Hodge.realificationComplexEquiv
        (isBaseChange_ratTensorMap ℂ H)).symm
          (TauCeti.Hodge.realificationComplexEquiv
            (isBaseChange_ratTensorMap ℂ H)
              (1 ⊗ₜ[ℝ] ((isBaseChange_ratTensorMap ℝ H).equiv.symm x))))) = x
  rw [LinearEquiv.symm_apply_apply, TauCeti.realPart_one_tmul,
    LinearEquiv.apply_symm_apply]

variable {H : Type u} [AddCommGroup H] [Module ℚ H]



/-- The circle action is the real part of the weight action on the real form:
`h z x = Re (w z (ι x))`. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action.circle_action_real_part"]
theorem circle_action_eq_realPart
    (D : Bigrading (ℂ ⊗[ℚ] H)
      (latticeConjugation (isBaseChange_ratTensorMap ℂ H))) (z : Circle)
    (x : ℝ ⊗[ℚ] H) :
    circle_action D z x =
      rationalRealPart H (D.complexWeightAction z (rationalRealFormEquiv H x : ℂ ⊗[ℚ] H)) := by
  rw [← circle_action_apply, rationalRealPart_realForm]

/-- Complexification: under Mathlib's identification `ℂ ⊗[ℝ] (ℝ ⊗[ℚ] H) ≃ ℂ ⊗[ℚ] H`
(`z ⊗ (r ⊗ h) ↦ (z r) ⊗ h`), which sends `1 ⊗ x` to `ι x`, the weight action is the base change to
`ℂ` of the real circle action. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action.circle_action_complexification"]
theorem circle_action_complexification
    (D : Bigrading (ℂ ⊗[ℚ] H)
      (latticeConjugation (isBaseChange_ratTensorMap ℂ H))) :
    (∀ x : ℝ ⊗[ℚ] H,
      TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x) =
        (rationalRealFormEquiv H x : ℂ ⊗[ℚ] H)) ∧
    ∀ (z : Circle) (u : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] H)),
      D.complexWeightAction z
          (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H u) =
        TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H
          (((circle_action D z).toLinearMap).baseChange ℂ u) := by
  have hone (x : ℝ ⊗[ℚ] H) :
      TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H (1 ⊗ₜ[ℝ] x) =
        (rationalRealFormEquiv H x : ℂ ⊗[ℚ] H) := by
    induction x using TensorProduct.inductionOn with
    | tmul r h => simp
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, hx, hy, map_add]
      rfl
  refine ⟨hone, fun z u ↦ ?_⟩
  induction u using TensorProduct.inductionOn with
  | tmul c x =>
    have hc : c ⊗ₜ[ℝ] x = c • (1 ⊗ₜ[ℝ] x) := by simp [TensorProduct.smul_tmul']
    rw [hc]
    simp only [map_smul, LinearMap.baseChange_tmul, hone, LinearEquiv.coe_coe]
    rw [circle_action_apply]
  | add u v hu hv => simp [hu, hv]

end HodgeAtoms.CircleAction
