module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.hodge_circle_complex_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.actual_complex_circle_point_group_hom_public.hodgeGroupComplexCirclePointHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.actual_complex_circle_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- The native complex-point action of a Hodge-circle point is the bigrading's weight action. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_diagonal.circle_action_eq_weight"]
theorem hodgeGroupCirclePointActionHom_eq_complexWeightAction
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) (z : Circle) :
    hodgeGroupComplexPointActionHom H D (Offline.hodgeGroupComplexCirclePointHom H D z) =
      D.complexWeightAction z := by
  let b := Module.finBasis ℚ H
  let B := Algebra.TensorProduct.basis ℂ b
  let Br := Algebra.TensorProduct.basis ℝ b
  let phi : ℝ →ₐ[ℚ] ℂ := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  let d := Module.finrank ℚ H
  let p := Offline.hodgeGroupComplexCirclePointHom H D z
  let q := Offline.circleActionRealSchemePoint H d b D z
  let c := (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm.trans
    ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
      (CircleAction.circle_action D z)).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H))
  have hc : c = D.complexWeightAction z := by
    ext x
    simp only [c, LinearEquiv.trans_apply]
    have h := (CircleAction.circle_action_complexification D).2 z
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm x)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  apply B.toGL.injective
  have hmat : TauCeti.GeneralLinear.schemePointsMulEquiv d ℂ
      (p ≫ (Offline.hodgeGroup H D).1.arrow.hom.hom) =
      B.toGL (D.complexWeightAction z) := by
    let CR : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) :=
      Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) (by
        change Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℚ ℝ)) =
            Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ))
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp])
    have hCR : CR =
        (Spec.map (CommRingCat.ofHom phi.toRingHom)).asOver
          (Spec (CommRingCat.of ℚ)) := rfl
    have h1 : TauCeti.GeneralLinear.schemePointsMulEquiv d ℂ
        (p ≫ (Offline.hodgeGroup H D).1.arrow.hom.hom) =
        TauCeti.GeneralLinear.schemePointsMulEquiv d ℂ (CR ≫ q) := by
      have hm : p ≫ (Offline.hodgeGroup H D).1.arrow.hom.hom = CR ≫ q :=
        (Offline.hodgeGroupComplexCirclePointLift H D z).2
      rw [hm]
    have h2 : TauCeti.GeneralLinear.schemePointsMulEquiv d ℂ (CR ≫ q) =
        Matrix.GeneralLinearGroup.map phi.toRingHom
          (TauCeti.GeneralLinear.schemePointsMulEquiv d ℝ q) := by
      rw [hCR]
      exact TauCeti.GeneralLinear.schemePointsMulEquiv_mapValue (R := ℚ) d ℝ phi q
    have h3 : TauCeti.GeneralLinear.schemePointsMulEquiv d ℝ q =
        Br.toGL (CircleAction.circle_action D z) := by
      show (TauCeti.GeneralLinear.schemePointsMulEquiv d ℝ)
        (Offline.circleActionRealSchemePoint H d b D z) =
        (Algebra.TensorProduct.basis ℝ b).toGL (CircleAction.circle_action D z)
      simp [Offline.circleActionRealSchemePoint]
    have h4 : Matrix.GeneralLinearGroup.map phi.toRingHom
        (Br.toGL (CircleAction.circle_action D z)) = B.toGL c :=
      hodgeCircleComplexMatrix H D b z
    rw [h1, h2, h3, h4, hc]
  calc B.toGL (hodgeGroupComplexPointActionHom H D p)
      = TauCeti.GeneralLinear.schemePointsMulEquiv d ℂ
        (p ≫ (Offline.hodgeGroup H D).1.arrow.hom.hom) := by
        change B.toGL (B.toGL.symm _) = _
        exact B.toGL.apply_symm_apply _
    _ = B.toGL (D.complexWeightAction z) := hmat

end HodgeAtoms
