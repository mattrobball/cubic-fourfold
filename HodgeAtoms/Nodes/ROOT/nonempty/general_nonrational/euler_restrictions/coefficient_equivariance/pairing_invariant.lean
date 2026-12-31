module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
public import Mathlib.Analysis.InnerProductSpace.Positive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.baseChangeCircleInvarianceOfPieceMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.fixed_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.pairing_invariant.lifted_piece_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.rational_bilinear_form_hodge_invariant
public import Mathlib.CategoryTheory.Action.Basic

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- Every complex point of the Hodge group of total rational cohomology preserves the Poincaré
pairing on total complex cohomology. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.pairing_invariant"]
theorem eulerBetti_pairing_invariant (Y : SmoothProjectiveComplexVariety) :
    let H : Type := ⨁ r : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r : Type)
    letI : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
    let D : RationalHodgeStructure H := TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over
    let E := eulerBettiComparison Y
    ∀ g (x y : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n),
      (canonicalPoincarePairing Y).1
          (((E.symm.trans (hodgeGroupComplexPointActionHom H D g)).trans E) x)
          (((E.symm.trans (hodgeGroupComplexPointActionHom H D g)).trans E) y) =
        (canonicalPoincarePairing Y).1 x y := by
  intro H D E g x y
  let _ : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
  let n := TopologicalSpace.dim Y.over.left
  let _ : SmoothOfRelativeDimension n Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let HQ : ℕ → Type := fun k =>
    ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op T) : Type)
  let _ : FiniteDimensional ℚ (DirectSum ℕ HQ) :=
    finiteDimensional_smoothProjectiveTotalRationalBetti Y.over (by infer_instance)
  let e : H ≃ₗ[ℚ] DirectSum ℕ HQ := DirectSum.congrLinearEquiv fun k =>
    ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
      (bettiHcCochainIso ℚ T).symm).toLinearEquiv.trans
      (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv
  let D' := Classical.choose (smoothProjectiveRealization Y.over (by infer_instance)).2.2
  let eC := (smoothProjectiveTotalBettiCoefficientComparison Y.over).1.trans
    (DirectSum.congrLinearEquiv fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ k).toLinearEquiv.trans
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) k).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ) T)).toLinearEquiv))
  obtain ⟨BQ, hBQ, hcirc⟩ : ∃ BQ : LinearMap.BilinForm ℚ (DirectSum ℕ HQ),
      (∀ a b, BQ.baseChange ℂ a b = (canonicalPoincarePairing Y).1 (eC a) (eC b)) ∧
      ∀ (s : Circle) a b,
        BQ.baseChange ℂ (D'.complexWeightAction s a) (D'.complexWeightAction s b) =
          BQ.baseChange ℂ a b := by
    have hP := cup_pairing_invariance n Y.over
    rw [canonicalPoincarePairing.eq_def]
    exact ⟨_, hP.1, hP.2.2.2.2.2.2.1⟩
  let BH : LinearMap.BilinForm ℚ H := BQ.compl₁₂ e.toLinearMap e.toLinearMap
  have hle (pq : ℤ × ℤ) :
      (D.piece pq).map (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ) e).toLinearMap ≤
        D'.piece pq :=
    bettiPiece_map_le_liftedRealization n Y.over pq
  have hcircH (s : Circle) (a b : ℂ ⊗[ℚ] H) :
      BH.baseChange ℂ (D.complexWeightAction s a) (D.complexWeightAction s b) =
        BH.baseChange ℂ a b :=
    baseChangeCircleInvarianceOfPieceMap e D D' BH BQ (fun _ _ => LinearMap.compl₁₂_apply _ _ _ _ _)
      hle s (hcirc s) a b
  have hBH (u v : ℂ ⊗[ℚ] H) : BH.baseChange ℂ u v =
      BQ.baseChange ℂ (LinearEquiv.baseChange ℚ ℂ _ _ e u)
        (LinearEquiv.baseChange ℚ ℂ _ _ e v) := by
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul z a =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul t b =>
        simp only [BH, LinearEquiv.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
          LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap]
  have hE (u : ℂ ⊗[ℚ] H) : eC (LinearEquiv.baseChange ℚ ℂ _ _ e u) = E u := by
    have h : E u = complexPointULiftToBetti Y.over
        ((smoothProjectiveTotalBettiCoefficientComparison Y.over).1
          (LinearEquiv.baseChange ℚ ℂ _ _ e u)) := by
      simp only [E, eulerBettiComparison.eq_def, e, T, LinearEquiv.trans_apply]
      rfl
    exact (ulift_total_comparison_eq Y _).trans h.symm
  have hP (u v : ℂ ⊗[ℚ] H) :
      (canonicalPoincarePairing Y).1 (E u) (E v) = BH.baseChange ℂ u v := by
    rw [hBH, hBQ, hE, hE]
  have hg := rationalBilinFormHodgeInvariant H D BH hcircH g (E.symm x) (E.symm y)
  have h := (hP _ _).trans (hg.trans (hP _ _).symm)
  rw [E.apply_symm_apply, E.apply_symm_apply] at h
  exact h

end HodgeAtoms
