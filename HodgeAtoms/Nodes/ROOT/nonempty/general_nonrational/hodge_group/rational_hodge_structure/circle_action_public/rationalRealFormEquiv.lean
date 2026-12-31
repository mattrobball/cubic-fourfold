module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Geometry.Hodge.Realification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.realPointsCircleAction
@[expose] public section
open scoped DirectSum TensorProduct
open TauCeti TauCeti.Hodge
universe u
namespace HodgeAtoms.CircleAction
variable {W : Type u} [AddCommGroup W] [Module ℂ W]
variable {ω : Conjugation W}


namespace Bigrading





end Bigrading

/-- The real form of `ℂ ⊗[ℚ] H`: the real-linear equivalence from `ℝ ⊗[ℚ] H` onto the real points
of the conjugation `z ⊗ h ↦ conj z ⊗ h`. It sends `x` to `1 ⊗ x'` through Tau Ceti's comparison
`ℂ ⊗[ℝ] Realification H ≃ ℂ ⊗[ℚ] H`, where `x'` is the image of `x` under the base-change
identification `ℝ ⊗[ℚ] H ≃ ℝ ⊗[ℤ] H` of `isBaseChange_ratTensorMap ℝ H`. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action.rational_real_form_equiv_def"]
noncomputable def rationalRealFormEquiv (H : Type u) [AddCommGroup H] [Module ℚ H] :
    (ℝ ⊗[ℚ] H) ≃ₗ[ℝ]
    TauCeti.realPoints
      (latticeConjugation (isBaseChange_ratTensorMap ℂ H)).toEquiv.toLinearMap :=
  -- the real-scalar structure on `ℂ ⊗[ℚ] H` is the restriction of its complex one
  letI : Module ℝ (ℂ ⊗[ℚ] H) := Module.complexToReal _
  letI f : TauCeti.Hodge.Realification H →ₗ[ℝ] ℂ ⊗[ℚ] H :=
    ((TauCeti.Hodge.realificationComplexEquiv (isBaseChange_ratTensorMap ℂ H)).toLinearMap
      |>.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ (TauCeti.Hodge.Realification H) 1)
  (isBaseChange_ratTensorMap ℝ H).equiv.symm.trans
    ((LinearEquiv.ofInjective f
      (fun x y hxy ↦ Module.Flat.tensorProduct_mk_injective ℝ
        (TauCeti.Hodge.Realification H) ℂ
        ((TauCeti.Hodge.realificationComplexEquiv (isBaseChange_ratTensorMap ℂ H)).injective
          hxy))).trans
      (LinearEquiv.ofEq _ _ (by
        ext y
        rw [LinearMap.mem_range, TauCeti.mem_realPoints, latticeConjugation_toLinearMap]
        refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ?_⟩
        · rw [← hx]
          exact TauCeti.Hodge.latticeConj_realificationComplexEquiv_one_tmul
            (isBaseChange_ratTensorMap ℂ H) x
        · obtain ⟨x, hx⟩ := TauCeti.Hodge.exists_eq_realificationComplexEquiv_one_tmul
            (isBaseChange_ratTensorMap ℂ H) (by simpa [TauCeti.mem_realPoints] using hy)
          exact ⟨x, hx.symm⟩)))




variable {H : Type u} [AddCommGroup H] [Module ℚ H]

/-- The circle action on the real form `ℝ ⊗[ℚ] H` of a rational Hodge structure with
bigrading `D` (all weights), transported from the real points of `ℂ ⊗[ℚ] H`.

Mathlib and Tau Ceti present the complexification on the left. The source's `H ⊗[ℚ] ℂ`,
`H ⊗[ℚ] ℝ` and conjugation `h ⊗ z ↦ h ⊗ conj z` correspond to `ℂ ⊗[ℚ] H`, `ℝ ⊗[ℚ] H` and
`z ⊗ h ↦ conj z ⊗ h` under the tensor symmetry `h ⊗ z ↦ z ⊗ h`. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action"]
noncomputable def circle_action
    (D : Bigrading (ℂ ⊗[ℚ] H)
      (latticeConjugation (isBaseChange_ratTensorMap ℂ H))) :
    Circle →* ((ℝ ⊗[ℚ] H) ≃ₗ[ℝ] (ℝ ⊗[ℚ] H)) where
  toFun z := (rationalRealFormEquiv H).trans
    ((D.realPointsCircleAction z).trans (rationalRealFormEquiv H).symm)
  map_one' := by
    ext x
    simp
  map_mul' z w := by
    ext x
    simp




end HodgeAtoms.CircleAction
