module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.intersection_function
import all HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.intersection_function
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration.api.rationalIntegration_degreeComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.rational_hodge_tau_ceti_kronecker_comparison

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- The cup product and integration formula for the fourfold intersection function. -/
theorem fourfoldIntersection_apply
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [Smooth Y.hom] [SmoothOfRelativeDimension 4 Y.hom] [IsProjective Y.hom]
    [ConnectedSpace Y.left] :
    let T := TopCat.of (ComplexPoint Y)
    let R := ModuleCat.of ℚ ℚ
    ∀ (v w : T.singularCohomology R ℚ R 4),
      fourfoldIntersection Y v w =
        rationalIntegration 4 Y
          (DirectSum.of (β := fun k => Cohomology ℚ T k) 8
            ((cochainModelComparison ℚ T 8).inv
              (T.singularCup ℚ (λ_ R).inv (λ_ R).hom 4 4 8 rfl v w))) := by
  intro T R v w
  have hCancel : ∀ x : T.singularCohomology R ℚ R 8,
      (cochainModelComparison ℚ T 8).hom ((cochainModelComparison ℚ T 8).inv x) = x :=
    fun x => ConcreteCategory.congr_hom (cochainModelComparison ℚ T 8).inv_hom_id x
  calc fourfoldIntersection Y v w
      = (T.singularKronecker ℚ 8
          (T.singularCup ℚ (λ_ R).inv (λ_ R).hom 4 4 8 rfl v w)).hom
          (rationalFundamentalClass 4 Y) :=
        TopCat.singularCupPairing_apply T ℚ rfl _ v w
    _ = cohomologyEquivDualHomology ℚ T 8
          ((cochainModelComparison ℚ T 8).inv
            (T.singularCup ℚ (λ_ R).inv (λ_ R).hom 4 4 8 rfl v w))
          (rationalFundamentalClass 4 Y) := by
        rw [rationalHodgeTauCetiKroneckerComparison, hCancel]
    _ = rationalIntegration 4 Y
          (DirectSum.of (β := fun k => Cohomology ℚ T k) 8
            ((cochainModelComparison ℚ T 8).inv
              (T.singularCup ℚ (λ_ R).inv (λ_ R).hom 4 4 8 rfl v w))) :=
        (rationalIntegration_degreeComponent 4 Y _).symm

/-- The existing fourfold intersection function admits a symmetric bilinear presentation. -/
theorem fourfoldIntersection_bilinear
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [Smooth Y.hom] [SmoothOfRelativeDimension 4 Y.hom] [IsProjective Y.hom]
    [ConnectedSpace Y.left] :
    let T := TopCat.of (ComplexPoint Y)
    let R := ModuleCat.of ℚ ℚ
    ∃ pair : T.singularCohomology R ℚ R 4 →ₗ[ℚ] T.singularCohomology R ℚ R 4 →ₗ[ℚ] ℚ,
      (∀ v w, pair v w = fourfoldIntersection Y v w) ∧
      (∀ v w, pair v w = pair w v) := by
  intro T R
  let cup := T.singularCup ℚ (λ_ R).inv (λ_ R).hom 4 4 8 rfl
  let includeDegreeEight := DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ T k) 8
  let integrate := (rationalIntegration 4 Y).comp
    (includeDegreeEight.comp (cochainModelComparison ℚ T 8).inv.hom)
  refine ⟨cup.compr₂ integrate, ?_, ?_⟩
  · intro v w
    simpa only [LinearMap.compr₂_apply, integrate, LinearMap.comp_apply,
      includeDegreeEight, DirectSum.lof_eq_of] using (fourfoldIntersection_apply Y v w).symm
  · intro v w
    have hμ : (β_ R R).hom ≫ (λ_ R).hom = (λ_ R).hom :=
      (braiding_leftUnitor (𝟙_ (ModuleCat.{0} ℚ))).trans
        (unitors_equal (C := ModuleCat.{0} ℚ)).symm
    have hcomm := TopCat.singularCup_gradedComm_tensorUnit (C := ModuleCat.{0} ℚ)
      T ℚ hμ (show 4 + 4 = 8 from rfl) w v
    have hsign : (-1 : ℤ) ^ (4 * 4 : ℕ) = 1 := by norm_num
    rw [hsign, one_zsmul] at hcomm
    simp only [LinearMap.compr₂_apply]
    exact congrArg integrate hcomm

end HodgeAtoms
