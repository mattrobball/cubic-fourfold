module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.hodge_circle_complex_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.piece_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.weight_eigenspace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.actual_complex_circle_point_group_hom_public.hodgeGroupComplexCirclePointHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.actual_complex_circle_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Topology.Instances.ENat

@[expose] public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry
open scoped ContDiff DirectSum Manifold TensorProduct

/-- The sum of the geometric Hodge components with `p - q = 2` is the weight-2
subspace for the circle action on the total complex cohomology. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.child3"]
theorem hodgeWeightRestrictionChild3 (Y : SmoothProjectiveComplexVariety) :
    let T := TopCat.of Y.analyticPoint
    let H : Type := ⨁ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ T k : Type)
    let HC : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    letI : FiniteDimensional ℚ H :=
      (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
    let D := TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over
    let liftRational := DirectSum.congrLinearEquiv fun k : ℕ =>
      let rawToTauCeti :=
        (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
          (bettiHcCochainIso ℚ T).symm
      rawToTauCeti.toLinearEquiv.trans
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv
    let e : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC :=
      (liftRational.baseChange ℚ ℂ _ _).trans
        (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
    let d := TopologicalSpace.dim Y.scheme
    letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
    let piece : ℕ → ℕ → Submodule ℂ (DirectSum ℕ HC) := fun p q =>
      (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p q).map
        (DirectSum.lof ℂ ℕ HC (p + q))
    (∀ (p q : ℕ) (z : Circle) (x : DirectSum ℕ HC), x ∈ piece p q →
      e (hodgeGroupComplexPointActionHom H D
        (Offline.hodgeGroupComplexCirclePointHom H D z) (e.symm x)) =
        (z : ℂ) ^ ((p : ℤ) - q) • x) ∧
    {x : DirectSum ℕ HC | ∀ z : Circle,
      e (hodgeGroupComplexPointActionHom H D
        (Offline.hodgeGroupComplexCirclePointHom H D z) (e.symm x)) =
          (z : ℂ) ^ (2 : ℤ) • x} =
      ↑(⨆ (p : ℕ) (q : ℕ), if (p : ℤ) - q = 2 then piece p q else ⊥) := by
  intro T H HC D liftRational e d piece
  let _ : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
  have hpieces : ∀ p q : ℤ, (D.piece (p, q)).map e.toLinearMap =
      if 0 ≤ p ∧ 0 ≤ q then piece p.toNat q.toNat else ⊥ :=
    hodgeWeightSpaces_pieces Y
  have hBridge : ∀ z : Circle,
      hodgeGroupComplexPointActionHom H D (Offline.hodgeGroupComplexCirclePointHom H D z) =
        D.complexWeightAction z := by
    intro z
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
  have hact : ∀ (p q : ℕ) (z : Circle) (x : DirectSum ℕ HC), x ∈ piece p q →
      e (hodgeGroupComplexPointActionHom H D
        (Offline.hodgeGroupComplexCirclePointHom H D z) (e.symm x)) =
        (z : ℂ) ^ ((p : ℤ) - q) • x := by
    intro p q z x hx
    have hmap : (D.piece ((p : ℤ), (q : ℤ))).map e.toLinearMap = piece p q := by
      have h := hpieces (p : ℤ) (q : ℤ)
      simpa using h
    have hmem : e (e.symm x) ∈ (D.piece ((p : ℤ), (q : ℤ))).map e.toLinearMap := by
      rw [hmap, e.apply_symm_apply]
      exact hx
    obtain ⟨u, hu, hux⟩ := hmem
    have hxu : u = e.symm x := e.injective hux
    subst hxu
    have hact' := CircleAction.Bigrading.complexWeightAction_apply_of_mem D z hu
    rw [hBridge z, hact', map_smul, e.apply_symm_apply]
  constructor
  · exact hact
  · have hweight := weightEigenspace_eq_iSup D e piece hpieces 2
    simpa only [hBridge] using hweight

end HodgeAtoms
