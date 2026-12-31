module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import StacksFrontier.AlgebraicGeometry.SectionsToProjectiveSpace.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.PolynomialModel
public import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.GradedNaturality

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
import HodgeAtoms.Nodes.def.iritani.master_curve_coordinate_equiv.projective_line_coordinates.section_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.standard_projective_pullback_hyperplaneClass_neg_hY
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.standard_projective_weightOneLineBundle_rational_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.complex_coefficient_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.standard_projective_o1_hypotheses
public import StacksFrontier.AlgebraicGeometry.SegreEmbedding.ProjPoly
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.weight_class_eq_topological
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
public import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.standard_projective_hCP_pullback_eRat_eq_hY
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

open HodgeAtoms.Stack HodgeAtoms
open scoped MonObj

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
theorem standardProjectiveComparison_integralMap (s : ℕ) :
    (standardProjectiveComparison s).hom ≫
      Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading s))) =
    Proj.map (Stacks.AlgebraicGeometry.ProjPolyChart.integralGradedHom ℂ s)
      (Stacks.AlgebraicGeometry.ProjBaseChange.irrelevant_le_map_integralGradedHom (R := ℂ) s) := by
  rw [_root_.HodgeAtoms.standardProjectiveComparison_hom_snd s]
  dsimp only [AlgebraicGeometry.Proj.projMap]
  refine AlgebraicGeometry.Proj.map_congr ?_ _ _
  apply GradedRingHom.ext
  intro p
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem standardProjectiveSections_chartIntegralProj
    (s : ℕ) (rsec : Fin (s + 1) → Γ(Spec (CommRingCat.of ℂ), ⊤))
    (hrspan : Ideal.span (Set.range rsec) = ⊤)
    (v : Fin (s + 1) → ℂ) (hv : v ≠ 0)
    (hrsec_eq : ∀ j, rsec j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (v j))
    (j0 : Fin (s + 1)) (hvj0 : v j0 ≠ 0) :
    Stacks.SectionsToProjectiveSpace.toProjectiveSpaceAtUniverse rsec hrspan =
      ComplexProjectiveSpace.chartIntegralProj v hv := by
  let fcoef := ComplexProjectiveSpace.coordinateEvaluationHom v
  have hs : Stacks.SectionsToProjectiveSpace.sectionsHom rsec =
      ComplexProjectiveSpace.coordinateGlobalSectionsHom v := by
    rw [funext hrsec_eq]
    rfl
  have he : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.comp fcoef =
      Stacks.SectionsToProjectiveSpace.sectionsHom rsec := by
    rw [hs]
    apply RingHom.ext
    intro p
    exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom_inv_id_apply _
  have hmaps : Ideal.map fcoef
      (HomogeneousIdeal.irrelevant (ComplexProjectiveSpace.UniversalGrading s)).toIdeal = ⊤ := by
    have h := Stacks.SectionsToProjectiveSpace.map_irrelevant_eq_top rsec hrspan
    rw [hs] at h
    exact (Ideal.map_map (f := ComplexProjectiveSpace.coordinateGlobalSectionsHom v)
      (g := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom)).symm.trans
        (by rw [h, Ideal.map_top])
  have hu_f : IsUnit (fcoef (MvPolynomial.X j0)) := by
    rw [show fcoef (MvPolynomial.X j0) = v j0 from
      ComplexProjectiveSpace.coordinateEvaluationHom_X v j0]
    exact isUnit_iff_ne_zero.mpr hvj0
  have hchart := AlgebraicGeometry.Proj.fromOfGlobalSections_Spec_eq_awayLift
    (𝒜 := ComplexProjectiveSpace.UniversalGrading s) fcoef hmaps
    (t := MvPolynomial.X j0) (d := 1) (by decide)
    (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) j0) hu_f
  refine Eq.trans ?_ (hchart.trans ?_)
  · exact Stacks.AlgebraicGeometry.Proj.fromOfGlobalSections_congr he.symm _ _
  · have haway : HomogeneousLocalization.Away.lift
        (ComplexProjectiveSpace.UniversalGrading s) fcoef hu_f =
        ComplexProjectiveSpace.awayCoordinateEvaluation v j0 hvj0 := by
      apply RingHom.ext
      intro z
      obtain ⟨d, r, hr, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
        (ComplexProjectiveSpace.UniversalGrading s) (MvPolynomial.isHomogeneous_X (ULift ℤ) j0) z
      have hr' : r ∈ ComplexProjectiveSpace.UniversalGrading s d := by simpa using hr
      rw [HomogeneousLocalization.Away.lift_mk,
        ComplexProjectiveSpace.awayCoordinateEvaluation_mk (hr := hr'),
        Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, IsUnit.unit_spec, inv_pow]
      simp only [fcoef, ComplexProjectiveSpace.coordinateEvaluationHom_X]
    rw [haway]
    exact (ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt v hv j0 hvj0).symm

set_option backward.isDefEq.respectTransparency false in
theorem standardProjectiveSections_comparison
    (s : ℕ) (rsec : Fin (s + 1) → Γ(Spec (CommRingCat.of ℂ), ⊤))
    (hrspan : Ideal.span (Set.range rsec) = ⊤)
    (v : Fin (s + 1) → ℂ) (hv : v ≠ 0)
    (hrsec_eq : ∀ j, rsec j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (v j))
    (j0 : Fin (s + 1)) (hvj0 : v j0 ≠ 0) :
    let κ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
    Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule (Fin (s + 1)) ℂ)
        (MvPolynomial.eval₂Hom κ rsec)
        (Stacks.ProjectiveSpaceChartRatio.map_irrelevant_eval₂Hom_eq_top κ rsec hrspan) ≫
      ((standardProjectiveComparison s).hom ≫
        Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
          (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading s)))) =
    ComplexProjectiveSpace.chartIntegralProj v hv := by
  intro κ
  rw [standardProjectiveComparison_integralMap]
  rw [← Stacks.AlgebraicGeometry.ProjBaseChange.coordinateProjMap_eq_projMap ℂ s]
  exact (Stacks.ProjectiveSpaceChartRatio.fromOfGlobalSections_comp_coordinateProjMap
    κ rsec hrspan).trans (standardProjectiveSections_chartIntegralProj s rsec hrspan v hv hrsec_eq j0 hvj0)

set_option backward.isDefEq.respectTransparency false in
theorem standardProjectivePoint_of_renamedSections
    (s : ℕ) {Idx : Type} (pEquiv : Fin (s + 1) ≃ Idx)
    (x : ComplexPoint (standardProjectiveO1 s).1)
    (y : TauCeti.ComplexProjectiveSpace s)
    (v : Fin (s + 1) → ℂ) (hv : v ≠ 0)
    (hy : TauCeti.ComplexProjectiveSpace.homeomorphProjectivization s y =
      Projectivization.mk ℂ v hv)
    (ssec₀ : Idx → Γ(Spec (CommRingCat.of ℂ), ⊤))
    (hcoord : ∀ j, v j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (ssec₀ (pEquiv j))) :
    let κ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
    let A_U := MvPolynomial.homogeneousSubmodule Idx ℂ
    let fgraded := Stacks.AlgebraicGeometry.ProjPoly.renameGradedHom ℂ pEquiv
    ∀ (hf0 : (HomogeneousIdeal.irrelevant A_U).toIdeal.map
          (MvPolynomial.eval₂Hom κ ssec₀) = ⊤),
      x.left = Proj.fromOfGlobalSections A_U (MvPolynomial.eval₂Hom κ ssec₀) hf0 ≫
        Proj.map fgraded
          (Stacks.AlgebraicGeometry.ProjPoly.irrelevant_le_map_renameGradedHom (R := ℂ) pEquiv) →
      x = standardProjectiveComplexPointMap s y := by
  classical
  intro κ A_U fgraded hf0 hx
  let rsec := fun j => ssec₀ (pEquiv j)
  let A_Fin := MvPolynomial.homogeneousSubmodule (Fin (s + 1)) ℂ
  have hfgraded_apply : ∀ p : MvPolynomial (Fin (s + 1)) ℂ,
      fgraded.toRingHom p = MvPolynomial.rename pEquiv p := by
    intro p
    exact Stacks.AlgebraicGeometry.ProjPoly.renameGradedHom_apply (R := ℂ) pEquiv p
  have hsec_comp :
      (MvPolynomial.eval₂Hom κ ssec₀).comp fgraded.toRingHom =
        MvPolynomial.eval₂Hom κ rsec := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, hfgraded_apply]
      simp only [MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]
    · intro j
      rw [RingHom.comp_apply, hfgraded_apply]
      simp only [MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X', rsec]
  have hrsec_eq : ∀ j, rsec j = κ (v j) := by
    intro j
    have hc := congrArg (fun x => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom x)
      (hcoord j)
    have hci : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (rsec j)) = rsec j :=
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom_inv_id_apply (rsec j)
    exact (hc.trans hci).symm
  have hvj : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨j0, hvj0⟩ := hvj
  have hunit : IsUnit (rsec j0) := by
    rw [hrsec_eq j0]
    exact (isUnit_iff_ne_zero.mpr hvj0).map κ
  have hrspan : Ideal.span (Set.range rsec) = ⊤ := by
    exact Ideal.eq_top_of_isUnit_mem (Ideal.span (Set.range rsec))
      (Ideal.subset_span ⟨j0, rfl⟩) hunit
  have hfin : (HomogeneousIdeal.irrelevant A_Fin).toIdeal.map
      (MvPolynomial.eval₂Hom κ rsec) = ⊤ :=
    Stacks.ProjectiveSpaceChartRatio.map_irrelevant_eval₂Hom_eq_top κ rsec hrspan
  have hx' : x.left = Proj.fromOfGlobalSections A_Fin
      (MvPolynomial.eval₂Hom κ rsec) hfin := by
    rw [hx, Proj.fromOfGlobalSections_map]
    exact Stacks.AlgebraicGeometry.Proj.fromOfGlobalSections_congr hsec_comp _ _
  apply complexPoint_standardProjective_ext
  rw [hx', standardProjectiveComplexPointMap_toIntegral y v hv hy]
  exact standardProjectiveSections_comparison s rsec hrspan v hv hrsec_eq j0 hvj0

set_option backward.isDefEq.respectTransparency false in
theorem algebraicLineBundle_complexIntegralClass_eq_image
    (B : Over (Spec (CommRingCat.of ℂ))) (s : ℕ)
    [SmoothOfRelativeDimension s B.hom] [T2Space (ComplexPoint B)]
    [SecondCountableTopology (ComplexPoint B)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf B.left) :
    complexIntegralClass (TopCat.of (ComplexPoint B)) 2
      (algebraicLineBundleFirstChernClass B s L) = complexCoefficientImage B s L := by
  rw [complexIntegralClass_eq]
  unfold complexCoefficientImage
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem standardProjective_weightOne_neg_rationalEuler (s : ℕ) :
    let Y := TopCat.of (TauCeti.ComplexProjectiveSpace s)
    rationalToComplexCohomology Y 2
      (- (integralCoefficientMap Y 2).hom
        (singularCohomologyULiftEquiv ℤ Y 2
          (TauCeti.complexEulerClass (r := 0) ℂ
            (weightOneLineBundle s).Fiber (Module.finrank_self ℂ)))) =
      weightOneChernClass s := by
  intro Y
  let w_int := HodgeAtoms.integralLineFirstChernClass (TauCeti.ComplexProjectiveSpace s) ℂ
    (HodgeAtoms.weightOneLineBundle s).Fiber (Module.finrank_self ℂ)
  let aH := (cochainModelComparison ℤ Y 2).inv w_int
  have hrat' : (integralCoefficientMap Y 2).hom
        (HodgeAtoms.singularCohomologyULiftEquiv ℤ Y 2
          (TauCeti.complexEulerClass (r := 0) ℂ
            (HodgeAtoms.weightOneLineBundle s).Fiber (Module.finrank_self ℂ))) =
      (integralCoefficientMap Y 2).hom w_int :=
    (standardProjective_weightOneLineBundle_rational_eq s).symm
  have hrc : rationalToComplexCohomology Y 2
        ((integralCoefficientMap Y 2).hom w_int) =
      complexIntegralClass Y 2 aH := by
    have hc : (cochainModelComparison ℤ Y 2).hom aH = w_int := by
      dsimp only [aH]
      simp
    rw [← hc, rationalToComplexCohomology_apply, complexIntegralClass_eq]
    rfl
  rw [map_neg, hrat', hrc]
  exact (weightOneChernClass_eq_neg_topological s).symm

set_option backward.isDefEq.respectTransparency false in
theorem standardProjectiveO1_complexClass_weightOne (s : ℕ) :
    letI : SmoothOfRelativeDimension s (standardProjectiveO1 s).1.hom :=
      (standardProjectiveO1_hypotheses s).1
    letI : T2Space (ComplexPoint (standardProjectiveO1 s).1) :=
      (standardProjectiveO1_hypotheses s).2.1
    letI : SecondCountableTopology (ComplexPoint (standardProjectiveO1 s).1) :=
      (standardProjectiveO1_hypotheses s).2.2
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (standardProjectiveComplexPointMap s)) 2).hom
      (complexIntegralClass (TopCat.of (ComplexPoint (standardProjectiveO1 s).1)) 2
        (algebraicLineBundleFirstChernClass (standardProjectiveO1 s).1 s
          (standardProjectiveO1 s).2)) =
      weightOneChernClass s := by
  classical
  cases s with
  | zero =>
    have hz := TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt
      (n := 0) (m := 2) (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) (by omega)
    have : Subsingleton ((TopCat.of (TauCeti.ComplexProjectiveSpace 0)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) := ModuleCat.subsingleton_of_isZero hz
    exact Subsingleton.elim _ _
  | succ m =>
    let s := m + 1
    let P_std := (standardProjectiveO1 s).1
    let X := TopCat.of (ComplexPoint P_std)
    let Y := TopCat.of (TauCeti.ComplexProjectiveSpace s)
    let σTop : Y ⟶ X := TopCat.ofHom (standardProjectiveComplexPointMap s)
    have hstdSmooth : SmoothOfRelativeDimension s P_std.hom :=
      (standardProjectiveO1_hypotheses s).1
    have hstdAlgebraicSmooth : AlgebraicGeometry.Smooth P_std.hom :=
      SmoothOfRelativeDimension.smooth s P_std.hom
    have hstdT2 : T2Space (ComplexPoint P_std) :=
      (standardProjectiveO1_hypotheses s).2.1
    have hstdSC : SecondCountableTopology (ComplexPoint P_std) :=
      (standardProjectiveO1_hypotheses s).2.2
    have hhyp : rationalToComplexCohomology X 2 (hyperplaneClass P_std (𝟙 P_std)) =
        complexCoefficientImage P_std s (standardProjectiveO1 s).2 := by
      exact standardProjective_rationalToComplex_hyperplaneClass s
    have hstd : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) σTop 2).hom (hyperplaneClass P_std (𝟙 P_std)) =
      - (integralCoefficientMap Y 2).hom
        (HodgeAtoms.singularCohomologyULiftEquiv ℤ Y 2
          (TauCeti.complexEulerClass (r := 0) ℂ
            (HodgeAtoms.weightOneLineBundle s).Fiber (Module.finrank_self ℂ))) := by
      exact standardProjectiveComplexPointMap_pullback_hyperplaneClass_eq_neg_hY m
    have hcc := algebraicLineBundle_complexIntegralClass_eq_image P_std s (standardProjectiveO1 s).2
    change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) σTop 2).hom
        (complexIntegralClass X 2 (algebraicLineBundleFirstChernClass P_std s
          (standardProjectiveO1 s).2)) = weightOneChernClass s
    rw [hcc, ← hhyp, rationalToComplexCohomology_naturality, hstd]
    exact standardProjective_weightOne_neg_rationalEuler s

set_option backward.isDefEq.respectTransparency false in
theorem standardProjectiveProjection_on_complexPoints
    (s : ℕ) {Idx : Type} (pEquiv : Fin (s + 1) ≃ Idx)
    {E B : Over (Spec (CommRingCat.of ℂ))}
    (π : E ⟶ B) [Surjective π.left] [LocallyOfFiniteType π.left]
    (ψ : B ⟶ (standardProjectiveO1 s).1)
    (z : (Spec (CommRingCat.of ℂ) ⟶ E.left) → Idx → Γ(Spec (CommRingCat.of ℂ), ⊤))
    (coordinates : ComplexPoint E → Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
    (eB : ComplexPoint B → borelApproximation PUnit.{1} s)
    (hcoord : ∀ u : ComplexPoint E, ∀ j,
      (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (z u.left (pEquiv j)))
    (hπ : ∀ u : ComplexPoint E, eB (Point.map π u) =
      TauCeti.BalancedProduct.mk ℂˣ (coordinates u) PUnit.unit) :
    let S0 := Spec (CommRingCat.of ℂ)
    let A := MvPolynomial.homogeneousSubmodule Idx ℂ
    ∀ (q : B.left ⟶ Proj A),
      ψ.left = q ≫ Proj.map (Stacks.AlgebraicGeometry.ProjPoly.renameGradedHom ℂ pEquiv)
        (Stacks.AlgebraicGeometry.ProjPoly.irrelevant_le_map_renameGradedHom (R := ℂ) pEquiv) →
      (∀ w : S0.asOver S0 ⟶ E,
        let κ := (S0.asOver S0).hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
        let f := MvPolynomial.eval₂Hom κ (z w.left)
        ∃ hf : (HomogeneousIdeal.irrelevant A).toIdeal.map f = ⊤,
          w.left ≫ π.left ≫ q = Proj.fromOfGlobalSections A f hf) →
      ∀ b : ComplexPoint B, Point.map ψ b =
        standardProjectiveComplexPointMap s (finiteModelProjectiveProjection PUnit.{1} s (eB b)) := by
  intro S0 A q hψ hproj b
  obtain ⟨u, rfl⟩ := exists_complexPoint_lift_of_surjective π b
  have hbase : (S0.asOver S0).hom = 𝟙 S0 := Spec.map_id (CommRingCat.of ℂ)
  let w : S0.asOver S0 ⟶ E := Over.homMk u.left (u.w.trans hbase.symm)
  have h := hproj w
  rw [hbase] at h
  obtain ⟨hf, hq⟩ := h
  refine standardProjectivePoint_of_renamedSections s pEquiv _ _
    (coordinates u).val (coordinates u).2 ?_ (z u.left) (hcoord u) hf ?_
  · rw [hπ u]
    exact finiteModelProjectiveProjection_point_mk s (coordinates u) PUnit.unit
  · simp only [Point.map, Over.comp_left, hψ, Category.assoc]
    have he : u.left ≫ π.left ≫ q = _ := hq
    rw [← Category.assoc π.left q, ← Category.assoc u.left, he]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- For the rank-one standard stable pair of stability bound `s + 1`, the first Chern class of the
character line pulled back to the quotient is the pullback of the weight-one class along
the Borel parametrization. -/
theorem standardPair_characterLine_firstChern_eq_weightOne
    (s : ℕ) (v d : ℤ) (hc : d - v < (s + 1 : ℤ)) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    letI := a.pair.action
    ∀ (eB : ComplexPoint a.pair.quotient ≃ₜ borelApproximation PUnit.{1} s)
      (coordinates : ComplexPoint a.pair.torsorObject.E ≃ₜ
        Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (labels : ULift.{0} (Fin a.pair.dimension) ≃
        ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1))),
      (∀ u : ComplexPoint a.pair.torsorObject.E, ∀ j : Fin (s + 1),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ a.pair.openTorsor.eps).left.appTop
            (AffineSpace.coord (Spec (CommRingCat.of ℂ)) (labels.symm (⟨0⟩, ⟨j⟩))))) →
      (∀ u : ComplexPoint a.pair.torsorObject.E,
        eB (Point.map a.pair.torsorObject.π u) =
          TauCeti.BalancedProduct.mk ℂˣ (coordinates u) PUnit.unit) →
      let B := a.pair.quotient
      let split := (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm
      let E_B := stackFiniteLocallyFree_pullback a.classifying.left
        (torusCharacterLine split (Finsupp.single ⟨0⟩ 1))
      let idB : (StackOver.mk (schemeStack B.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map
          B.hom))).X.toSchPseudofunctor.CoGrothendieck :=
        ⟨B.left, ⟨⟨𝟙 B.left⟩⟩⟩
      ∀ (L_B : TauCeti.AlgebraicGeometry.InvertibleSheaf B.left),
        Nonempty ((E_B.pullback idB).obj ≅ L_B.obj) →
        ∀ [SmoothOfRelativeDimension s B.hom] [T2Space (ComplexPoint B)]
          [SecondCountableTopology (ComplexPoint B)],
        complexIntegralClass (TopCat.of (ComplexPoint B)) 2
            (algebraicLineBundleFirstChernClass B s L_B) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ
            ℂ)
            (TopCat.ofHom eB.toContinuousMap ≫
              TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} s)) 2).hom
            (weightOneChernClass s) := by
  classical
  intro a eB coordinates labels hcoord hπ B split E_B idB L_B hLB instSmooth instT2 instSC
  let _ := a.pair.action
  -- Extract the standard-pair geometry witness used by `mkStandardStablePair`.
  let hgeom := edidinGrahamStandardPair_geometry (K := ℂ) 1 (max (s + 1) 1) (by omega)
  let hex := Classical.choose_spec hgeom
  obtain ⟨e, coords₀, hdim, hact, hrange, hproj, hline⟩ := (Classical.choose_spec hex).2
  -- Relabel the `ULift` coordinates to match the given labels.
  have huniq1 : ∀ i : ULift.{0} (Fin 1), i = ⟨0⟩ := by
    rintro ⟨i⟩
    exact congrArg ULift.up (Subsingleton.elim i 0)
  let pFun : Fin (s + 1) → ULift.{0} (Fin (max (s + 1) 1)) := fun j =>
    (coords₀ (labels.symm (⟨0⟩, ⟨j⟩))).2
  have hcoords_symm : ∀ j : Fin (s + 1),
      coords₀.symm (⟨0⟩, pFun j) = labels.symm (⟨0⟩, ⟨j⟩) := by
    intro j
    have hp : coords₀ (labels.symm (⟨0⟩, ⟨j⟩)) = (⟨0⟩, pFun j) := by
      apply Prod.ext
      · exact huniq1 _
      · rfl
    have h1 : coords₀.symm (⟨0⟩, pFun j) =
        coords₀.symm (coords₀ (labels.symm (⟨0⟩, ⟨j⟩))) := by rw [hp]
    exact h1.trans (coords₀.symm_apply_apply (labels.symm (⟨0⟩, ⟨j⟩)))
  let pInv : ULift.{0} (Fin (max (s + 1) 1)) → Fin (s + 1) := fun k =>
    (labels (coords₀.symm (⟨0⟩, k))).2.down
  have hpLeft : ∀ j : Fin (s + 1), pInv (pFun j) = j := by
    intro j
    dsimp only [pInv, pFun]
    rw [hcoords_symm j]
    simp
  have hpRight : ∀ k : ULift.{0} (Fin (max (s + 1) 1)), pFun (pInv k) = k := by
    intro k
    have hl : labels (coords₀.symm (⟨0⟩, k)) = (⟨0⟩, ⟨pInv k⟩) := by
      apply Prod.ext
      · exact huniq1 _
      · rcases (labels (coords₀.symm (⟨0⟩, k))).2 with ⟨j⟩
        rfl
    have hl' : labels.symm (⟨0⟩, ⟨pInv k⟩) = coords₀.symm (⟨0⟩, k) := by
      rw [← hl]
      exact labels.symm_apply_apply (coords₀.symm (⟨0⟩, k))
    dsimp only [pFun, pInv]
    rw [hl']
    simp
  let pEquiv : Fin (s + 1) ≃ ULift.{0} (Fin (max (s + 1) 1)) :=
    { toFun := pFun
      invFun := pInv
      left_inv := hpLeft
      right_inv := hpRight }
  -- The algebraic isomorphism from the witness quotient to standard projective space.
  let A_U := MvPolynomial.homogeneousSubmodule (ULift.{0} (Fin (max (s + 1) 1))) ℂ
  let A_Fin := MvPolynomial.homogeneousSubmodule (Fin (s + 1)) ℂ
  let P_U : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (Proj.toSpecZero A_U ≫
      Spec.map (CommRingCat.ofHom
        (ProjectiveSpace.degreeZeroEquiv (ULift.{0} (Fin (max (s + 1) 1))) ℂ).symm.toRingHom))
  let factors : ULift.{0} (Fin 1) → Over (Spec (CommRingCat.of ℂ)) := fun _ => P_U
  let fgraded : A_Fin →+*ᵍ A_U :=
    Stacks.AlgebraicGeometry.ProjPoly.renameGradedHom ℂ pEquiv
  have hfgraded :
      HomogeneousIdeal.irrelevant A_U ≤ (HomogeneousIdeal.irrelevant A_Fin).map fgraded :=
    Stacks.AlgebraicGeometry.ProjPoly.irrelevant_le_map_renameGradedHom (R := ℂ) pEquiv
  let isoP : Proj A_U ≅ Proj A_Fin :=
    Stacks.AlgebraicGeometry.ProjPoly.projIsoOfEquiv (R := ℂ) pEquiv.symm
  have hdeg : (ProjectiveSpace.degreeZeroEquiv (ULift.{0} (Fin (max (s + 1) 1))) ℂ).symm.toRingHom =
      algebraMap ℂ (MvPolynomial.homogeneousSubmodule
        (ULift.{0} (Fin (max (s + 1) 1))) ℂ 0) := by
    ext r
    rfl
  have hU_hom : P_U.hom = Proj.toSpecCoeff A_U := by
    change Proj.toSpecZero A_U ≫ Spec.map (CommRingCat.ofHom
      (ProjectiveSpace.degreeZeroEquiv (ULift.{0} (Fin (max (s + 1) 1))) ℂ).symm.toRingHom) =
      Proj.toSpecCoeff A_U
    rw [hdeg, Proj.toSpecCoeff_def]
  have hFin_hom : (standardProjectiveO1 s).1.hom = Proj.toSpecCoeff A_Fin := by
    rw [_root_.standardProjectiveO1_hom_eq_projToSpec, Proj.toSpecCoeff_def]
    rfl
  have hRmap : ∀ r : ℂ,
      fgraded.gradedZeroRingHom (algebraMap ℂ (A_Fin 0) r) =
        algebraMap ℂ (A_U 0) r := by
    intro r
    apply Subtype.ext
    change MvPolynomial.rename pEquiv (MvPolynomial.C r) = MvPolynomial.C r
    simp
  have hmap_toSpec : isoP.hom ≫ Proj.toSpecCoeff A_Fin = Proj.toSpecCoeff A_U := by
    change Proj.map fgraded hfgraded ≫ Proj.toSpecCoeff A_Fin = Proj.toSpecCoeff A_U
    exact Proj.map_toSpecCoeff (𝒜 := A_Fin) (ℬ := A_U) fgraded hfgraded hRmap
  let eP : P_U ≅ (standardProjectiveO1 s).1 :=
    Over.isoMk isoP (by
      change isoP.hom ≫ (standardProjectiveO1 s).1.hom = P_U.hom
      rw [hFin_hom, hU_hom]
      exact hmap_toSpec)
  -- The line-bundle comparison with `O(1)` on standard projective space.
  have hXmem : ∀ j : Fin (s + 1),
      (MvPolynomial.X j : MvPolynomial (Fin (s + 1)) ℂ) ∈ A_Fin 1 := fun j =>
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j)
  have hcover : ⨆ j : Fin (s + 1), Proj.basicOpen A_Fin (MvPolynomial.X j) = ⊤ :=
    AlgebraicGeometry.Proj.iSup_basicOpen_X_eq_top ℂ (Fin (s + 1))
  let ePline : (Scheme.Modules.pullback eP.hom.left).obj
        (Proj.twistingSheaf A_Fin 1) ≅ Proj.twistingSheaf A_U 1 :=
    Proj.pullbackTwistingSheafIso (f := fgraded) (hf := hfgraded)
      (a := fun j : Fin (s + 1) => MvPolynomial.X j) hXmem hcover 1
  let eπ : B ⟶ P_U := e.hom ≫ Pi.π factors ⟨0⟩
  let ψ : B ⟶ (standardProjectiveO1 s).1 := eπ ≫ eP.hom
  obtain ⟨hLB_iso⟩ := hLB
  obtain ⟨hline0⟩ := hline ⟨0⟩
  have hLB_pull : L_B.obj ≅
      (Scheme.Modules.pullback eπ.left).obj (Proj.twistingSheaf A_U 1) :=
    hLB_iso.symm ≪≫ hline0
  let ePline_std : (Scheme.Modules.pullback eP.hom.left).obj
        ((standardProjectiveO1 s).2.obj) ≅ Proj.twistingSheaf A_U 1 :=
    (Scheme.Modules.pullback eP.hom.left).mapIso
        (eqToIso (_root_.standardProjectiveO1_snd_obj s)) ≪≫ ePline
  have hpull_ψ : (Scheme.Modules.pullback ψ.left).obj
        ((standardProjectiveO1 s).2.obj) ≅ L_B.obj := by
    have h1 : (Scheme.Modules.pullback ψ.left).obj ((standardProjectiveO1 s).2.obj) ≅
        (Scheme.Modules.pullback eπ.left).obj
          ((Scheme.Modules.pullback eP.hom.left).obj ((standardProjectiveO1 s).2.obj)) :=
      (Scheme.Modules.pullbackComp eπ.left eP.hom.left).symm.app
        ((standardProjectiveO1 s).2.obj)
    exact h1 ≪≫ (Scheme.Modules.pullback eπ.left).mapIso ePline_std ≪≫ hLB_pull.symm
  have hc1_L : algebraicLineBundleFirstChernClass B s L_B =
      algebraicLineBundleFirstChernClass B s
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ψ.left).obj
          (standardProjectiveO1 s).2) :=
    algebraicLineBundleFirstChernClass_of_iso B s ⟨hpull_ψ.symm⟩
  have hstdSmooth : SmoothOfRelativeDimension s (standardProjectiveO1 s).1.hom :=
    (standardProjectiveO1_hypotheses s).1
  have hstdT2 : T2Space (ComplexPoint (standardProjectiveO1 s).1) :=
    (standardProjectiveO1_hypotheses s).2.1
  have hstdSC : SecondCountableTopology (ComplexPoint (standardProjectiveO1 s).1) :=
    (standardProjectiveO1_hypotheses s).2.2
  have hc1_pull : algebraicLineBundleFirstChernClass B s
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ψ.left).obj
          (standardProjectiveO1 s).2) =
      AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap ψ))
        (algebraicLineBundleFirstChernClass (standardProjectiveO1 s).1 s
          (standardProjectiveO1 s).2) :=
    (algebraicLineBundleFirstChernClass_pullback B (standardProjectiveO1 s).1 s s ψ
      (standardProjectiveO1 s).2).symm
  have key_std := standardProjectiveO1_complexClass_weightOne s
  -- The constructed morphism agrees with the Borel parametrization on complex points.
  have hψ_point : ∀ b : ComplexPoint B,
      Point.map ψ b =
        standardProjectiveComplexPointMap s
          (finiteModelProjectiveProjection PUnit.{1} s (eB b)) := by
    have hτsurj : Surjective a.pair.torsorObject.π.left :=
      a.pair.torsorObject.isTorsor.isSurjective
    have hτlfp : LocallyOfFinitePresentation a.pair.torsorObject.π.left :=
      a.pair.torsorObject.isTorsor.locallyOfFinitePresentation
    let z := fun (w : Spec (CommRingCat.of ℂ) ⟶ a.pair.openTorsor.E.left)
        (j : ULift.{0} (Fin (max (s + 1) 1))) =>
      (w ≫ a.pair.openTorsor.eps.left).appTop
        (AffineSpace.coord (Spec (CommRingCat.of ℂ)) (coords₀.symm (⟨0⟩, j)))
    refine standardProjectiveProjection_on_complexPoints s pEquiv a.pair.torsorObject.π
      ψ z coordinates eB ?_ hπ eπ.left rfl ?_
    · intro u j
      dsimp only [z]
      have hj : coords₀.symm (⟨0⟩, pEquiv j) = labels.symm (⟨0⟩, ⟨j⟩) := hcoords_symm j
      rw [hj]
      exact hcoord u j
    · intro w
      exact hproj ℂ w ⟨0⟩
  have hψTop : TopCat.ofHom (Point.continuousMap ψ) =
      TopCat.ofHom eB.toContinuousMap ≫
        TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} s) ≫
        TopCat.ofHom (standardProjectiveComplexPointMap s) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro b
    exact hψ_point b
  have hcomp :
      complexIntegralClass (TopCat.of (ComplexPoint B)) 2
          (algebraicLineBundleFirstChernClass B s L_B) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap ψ)) 2).hom
          (complexIntegralClass (TopCat.of (ComplexPoint (standardProjectiveO1 s).1)) 2
            (algebraicLineBundleFirstChernClass (standardProjectiveO1 s).1 s
              (standardProjectiveO1 s).2)) := by
    rw [hc1_L, hc1_pull]
    exact (complexIntegralClass_singularCohomologyMap
      (TopCat.ofHom (Point.continuousMap ψ)) 2
      (algebraicLineBundleFirstChernClass (standardProjectiveO1 s).1 s
        (standardProjectiveO1 s).2)).symm
  rw [hcomp, hψTop]
  simp only [TopCat.singularCohomologyMap_comp_apply]
  rw [key_std]

end HodgeAtoms
