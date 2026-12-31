module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Separation.GDelta
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Geometry.Manifold.ContMDiff.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.hodge_type_of_pairing_orthogonality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms.Stack

/-- A left-separating graded bilinear form, vanishing off total degree `2 * d`, with degree
zero spanned by a nonzero class `u`, has a normalized top-degree class `θ`: pairing `θ`
against `u` gives `1`, and every top-degree class is its pairing against `u` times `θ`. -/
private theorem exists_normalized_top_of_gradedPairing
    {K : Type*} [Field K] {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module K (H n)]
    (B : LinearMap.BilinMap K (DirectSum ℕ H) K) (d : ℕ)
    (hBsep : B.SeparatingLeft)
    (hBdeg : ∀ (a b : ℕ) (x : H a) (y : H b), a + b ≠ 2 * d →
      B (DirectSum.lof K ℕ H a x) (DirectSum.lof K ℕ H b y) = 0)
    (u : H 0) (hu : u ≠ 0) (hspan : ∀ v : H 0, ∃ c : K, v = c • u) :
    ∃ θ : H (2 * d), B (DirectSum.lof K ℕ H (2 * d) θ) (DirectSum.lof K ℕ H 0 u) = 1 ∧
      ∀ γ : H (2 * d), γ =
        B (DirectSum.lof K ℕ H (2 * d) γ) (DirectSum.lof K ℕ H 0 u) • θ := by
  classical
  let φ : H (2 * d) →ₗ[K] K :=
    (B.flip (DirectSum.lof K ℕ H 0 u)).comp (DirectSum.lof K ℕ H (2 * d))
  have hφapply : ∀ x : H (2 * d), φ x =
      B (DirectSum.lof K ℕ H (2 * d) x) (DirectSum.lof K ℕ H 0 u) := fun x => rfl
  have hφinj : Function.Injective φ := by
    intro x y hxy
    have hsub : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hzero : DirectSum.lof K ℕ H (2 * d) (x - y) = 0 := by
      apply hBsep
      intro w
      induction w using DirectSum.induction_on with
      | zero => simp
      | add w₁ w₂ hw₁ hw₂ => rw [map_add, hw₁, hw₂, add_zero]
      | of b z =>
        rw [← DirectSum.lof_eq_of K]
        by_cases hb : b = 0
        · subst hb
          obtain ⟨c, hc⟩ := hspan z
          have h1 : B (DirectSum.lof K ℕ H (2 * d) (x - y))
              (DirectSum.lof K ℕ H 0 (c • u)) = c * φ (x - y) := by
            simp only [map_smul, smul_eq_mul, ← hφapply]
          rw [hc, h1, hsub, mul_zero]
        · exact hBdeg (2 * d) b (x - y) z (by omega)
    have hcomp := congrArg (DirectSum.component K ℕ H (2 * d)) hzero
    simp only [DirectSum.component.lof_self, map_zero] at hcomp
    exact sub_eq_zero.mp hcomp
  have hlofne : DirectSum.lof K ℕ H 0 u ≠ 0 := by
    intro h
    apply hu
    have hcomp := congrArg (DirectSum.component K ℕ H 0) h
    simpa only [DirectSum.component.lof_self, map_zero] using hcomp
  have hex : ∃ w : DirectSum ℕ H, B (DirectSum.lof K ℕ H 0 u) w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hlofne (hBsep _ hcon)
  obtain ⟨w, hw⟩ := hex
  have key : ∀ w : DirectSum ℕ H, B (DirectSum.lof K ℕ H 0 u) w ≠ 0 →
      ∃ b, ∃ y : H b, B (DirectSum.lof K ℕ H 0 u) (DirectSum.lof K ℕ H b y) ≠ 0 := by
    intro w
    induction w using DirectSum.induction_on with
    | zero => intro hw0; simp at hw0
    | add w₁ w₂ hw₁ hw₂ =>
      intro hwsum
      by_cases h1 : B (DirectSum.lof K ℕ H 0 u) w₁ = 0
      · have h2 : B (DirectSum.lof K ℕ H 0 u) w₂ ≠ 0 := by
          intro h2zero
          apply hwsum
          rw [map_add, h1, h2zero, add_zero]
        exact hw₂ h2
      · exact hw₁ h1
    | of b y =>
      intro hwy
      refine ⟨b, y, ?_⟩
      rwa [← DirectSum.lof_eq_of K] at hwy
  obtain ⟨b, y, hby⟩ := key w hw
  have hb : b = 2 * d := by
    by_contra hbne
    exact hby (hBdeg 0 b u y (by omega))
  subst hb
  have hy0 : y ≠ 0 := by
    intro hyzero
    apply hby
    rw [hyzero]
    simp
  have hφyne : φ y ≠ 0 := by
    intro hφy
    apply hy0
    apply hφinj
    rw [hφy, map_zero]
  refine ⟨(φ y)⁻¹ • y, ?_, ?_⟩
  · rw [← hφapply, map_smul, smul_eq_mul, inv_mul_cancel₀ hφyne]
  · intro γ
    apply hφinj
    rw [← hφapply, map_smul, smul_eq_mul]
    have hθ : φ ((φ y)⁻¹ • y) = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hφyne]
    rw [hθ, mul_one]

/-- Pairing the top-degree class `x` against the degree-zero unit under the Tau Ceti Poincaré
pairing equals the mixed Kronecker pairing of `x` against the rational fundamental class. -/
private theorem tauCetiPoincarePairing_lof_top_one_eq_mixed
    (d : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension d Y.hom]
    [IsProjective Y.hom]
    (x : (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (2 * d)) :
    tauCetiPoincarePairing d Y
        (DirectSum.lof ℂ ℕ (fun k => (TopCat.of (ComplexPoint Y)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) (2 * d) x)
        (DirectSum.lof ℂ ℕ (fun k => (TopCat.of (ComplexPoint Y)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) 0
          ((TopCat.of (ComplexPoint Y)).singularCohomologyZeroOne (k := ℂ))) =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y)) (2 * d) x
        (rationalFundamentalClass d Y) := by
  classical
  rw [tauCetiPoincarePairing_apply]
  have hprod : (DirectSum.lof ℂ ℕ (fun k => (TopCat.of (ComplexPoint Y)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) (2 * d) x) *
      (DirectSum.lof ℂ ℕ (fun k => (TopCat.of (ComplexPoint Y)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) 0
          ((TopCat.of (ComplexPoint Y)).singularCohomologyZeroOne (k := ℂ))) =
      DirectSum.lof ℂ ℕ (fun k => (TopCat.of (ComplexPoint Y)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) (2 * d) x := by
    have hone : DirectSum.lof ℂ ℕ (fun k => (TopCat.of (ComplexPoint Y)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) 0
          ((TopCat.of (ComplexPoint Y)).singularCohomologyZeroOne (k := ℂ)) = 1 := by
      rw [DirectSum.lof_eq_of ℂ, DirectSum.one_def, singularCohomology_gOne_eq]
    rw [hone, mul_one]
  rw [hprod, integration_eq_mixedKroneckerPairing]
  have hcomp : (DirectSum.lmap
      (fun n => (complexBettiCompare (TopCat.of (ComplexPoint Y)) n).toLinearMap)
      (DirectSum.lof ℂ ℕ (fun k => (TopCat.of (ComplexPoint Y)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) (2 * d) x)) (2 * d) =
      complexBettiCompare (TopCat.of (ComplexPoint Y)) (2 * d) x := by
    simp [DirectSum.lmap_lof]
  rw [hcomp]
  have hcancel : (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y)) (2 * d)).hom
      (complexBettiCompare (TopCat.of (ComplexPoint Y)) (2 * d) x) = x := by
    have hc : Classical.choose (betti_hc_cochain_comparison ℂ) (TopCat.of (ComplexPoint Y)) =
        bettiHcCochainIso ℂ (TopCat.of (ComplexPoint Y)) := by
      apply Iso.ext
      ext j φ
      exact (Classical.choose_spec (betti_hc_cochain_comparison ℂ)).1
        (TopCat.of (ComplexPoint Y)) j φ
    rw [complexBettiCompare_eq_choose, cochainModelComparison_eq_homologyMapIso, hc]
    simp [HomologicalComplex.homologyMapIso_hom]
    simp only [← CategoryTheory.ConcreteCategory.comp_apply,
      ← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
      HomologicalComplex.homologyMap_id, CategoryTheory.ConcreteCategory.id_apply]
  rw [hcancel]

/-- The complex-oriented fundamental class normalizes the top-degree cohomology of the base. -/
@[blueprint "nodal_curve_base_top_class_fundamental"]
theorem nodalCurve_baseTopClass_fundamental
    (d : ℕ)
    (T : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
    [SmoothOfRelativeDimension d T.hom]
    [LocallyOfFiniteType (T.left ↘ Spec (.of ℂ))] :
    let cZ : Homology ℤ (TopCat.of (ComplexPoint T)) (2 * d) :=
      Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class d T))
    let cQ : Homology ℚ (TopCat.of (ComplexPoint T)) (2 * d) :=
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
        (TopCat.of (ComplexPoint T)) (2 * d) cZ
    ∃ θ : (TopCat.of (ComplexPoint T)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (2 * d),
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T)) (2 * d) θ cQ = 1 ∧
        ∀ γ : (TopCat.of (ComplexPoint T)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) (2 * d),
          γ = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T)) (2 * d) γ cQ • θ := by
  classical
  intro cZ cQ
  haveI : AlgebraicGeometry.Smooth T.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth d T.hom
  haveI : PathConnectedSpace (ComplexPoint T) := by
    have hconn := complexPoint_connectedSpace T
    exact (AlgebraicGeometry.ComplexPoint.pathConnectedSpace_iff_connectedSpace (X := T)).2 hconn
  obtain ⟨x0⟩ : Nonempty (ComplexPoint T) := inferInstance
  have hu : ((TopCat.of (ComplexPoint T)).singularCohomologyZeroOne (k := ℂ)) ≠ 0 := by
    intro h
    have h1 := congrArg
      (TauCeti.singularCohomologyZeroEvalEquiv (X := TopCat.of (ComplexPoint T)) x0) h
    simp at h1
  have hspan : ∀ v : (TopCat.of (ComplexPoint T)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) 0, ∃ c : ℂ, v = c •
        ((TopCat.of (ComplexPoint T)).singularCohomologyZeroOne (k := ℂ)) :=
    fun v => ⟨TauCeti.singularCohomologyZeroEval x0 v,
      TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne x0 v⟩
  let V : AlgebraicGeometry.SmoothProjectiveComplexVariety :=
    { scheme := T.left, structureMap := T.hom }
  haveI : SmoothOfRelativeDimension d V.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension d T.hom)
  obtain ⟨hBsep, hBdeg⟩ := gradedPoincarePairing_nondeg_and_deg V d
  obtain ⟨θ, hθ1, hθ2⟩ := exists_normalized_top_of_gradedPairing (tauCetiPoincarePairing d T) d
    hBsep hBdeg ((TopCat.of (ComplexPoint T)).singularCohomologyZeroOne (k := ℂ)) hu hspan
  have hcQ : cQ = rationalFundamentalClass d T :=
    (rationalFundamentalClass_eq_analytic_orientation d T).symm
  have hθ1' : mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T)) (2 * d) θ cQ = 1 := by
    rw [hcQ, ← tauCetiPoincarePairing_lof_top_one_eq_mixed d T θ]
    exact hθ1
  refine ⟨θ, hθ1', ?_⟩
  intro γ
  have hγ := hθ2 γ
  rw [tauCetiPoincarePairing_lof_top_one_eq_mixed d T γ, ← hcQ] at hγ
  exact hγ

end HodgeAtoms.Stack
