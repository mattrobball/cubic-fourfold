module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_point_analytic_topology.projectivization_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map_projectivization_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.projectivization_to_complex_point_inverse_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.curve_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Manifold.Complex.FundamentalClass
import SymplecticGeometry.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.RestrictScalars

@[expose] public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- The negative of the transported Tau Ceti class has the chart-positive local image
on any affine projective chart selected by a nonzero homogeneous coordinate. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.projective_line_chart_local_images.chart_one"]
theorem projectiveLineChartLocalImagesChartOne :
    let Y : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec ↧ℂ))
    letI : SmoothOfRelativeDimension 1 Y.hom :=
      projective_space_smooth_relative_dimension 1
    let M := ComplexPoint Y
    let T := TopCat.of M
    let Z := ModuleCat.of ℤ (ULift.{0} ℤ)
    let p : TopCat.of (Projectivization ℂ (Fin 2 → ℂ)) ⟶ T :=
      TopCat.ofHom ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
        ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 1)⟩
    let c := (TauCeti.uliftIntHomologyIso T 2).hom
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Z).map p).hom
        (projectiveComplexFundamentalClass 1))
    ∀ (i : Fin 2) (v : Fin 2 → ℂ) (hv : v ≠ 0), v i ≠ 0 →
      ∀ (φ : OpenPartialHomeomorph M (Fin 1 → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω M →
        ∀ hx : ComplexProjectiveSpace.projectivizationToComplexPoint
            (Projectivization.mk ℂ v hv) ∈ φ.source,
          (relativeHomologyProjection ℤ
            (pointComplementPair (ComplexProjectiveSpace.projectivizationToComplexPoint
              (Projectivization.mk ℂ v hv))) 2).hom (-c) =
              chartLocalClass 1 φ
                (ComplexProjectiveSpace.projectivizationToComplexPoint
                  (Projectivization.mk ℂ v hv)) hx := by
  intro Y M T Z p c i v hv _hvi φ hφ hx
  letI : SmoothOfRelativeDimension 1 Y.hom := projective_space_smooth_relative_dimension 1
  haveI : ConnectedSpace Y.left := projective_line_connected
  haveI : IsProjective Y.hom :=
    ⟨⟨⟨1, 𝟙 Y.left, Category.id_comp _⟩⟩⟩
  letI : ChartedSpace (Fin 1 → ℂ) (Projectivization ℂ (Fin 2 → ℂ)) :=
    Projectivization.instChartedSpace
  letI : T2Space (Projectivization ℂ (Fin 2 → ℂ)) := Projectivization.instT2Space
  letI : IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω (Projectivization ℂ (Fin 2 → ℂ)) :=
    Projectivization.instIsManifold ω
  let e : Projectivization ℂ (Fin 2 → ℂ) ≃ M :=
    Equiv.ofBijective _ ⟨projectivization_injective 1,
      ComplexProjectiveSpace.surjective_projectivizationToComplexPoint⟩
  have he : ∀ y, e y = ComplexProjectiveSpace.projectivizationToComplexPoint y :=
    fun y => rfl
  have hForward : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω e := by
    intro y
    obtain ⟨k, hk⟩ := Projectivization.exists_mem_affineOpen y
    have hchart_at : ContMDiffAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω
        (Projectivization.affineChart (K := ℂ) k) y :=
      (Projectivization.contMDiffOn_affineChart k ω).contMDiffAt
        ((Projectivization.isOpen_affineOpen k).mem_nhds hk)
    have hcomp := ((standardProjectiveComplexPointMapProjectivizationChartHolomorphic 1 k)
      (Projectivization.affineChart (K := ℂ) k y)).comp y hchart_at
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(Projectivization.isOpen_affineOpen k).mem_nhds hk] with z hz
    show e z = ComplexProjectiveSpace.projectivizationToComplexPoint
      (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 1
        (TauCeti.ComplexProjectiveSpace.affineParam k
          (Projectivization.affineChart (K := ℂ) k z)))
    rw [he, TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_affineParam,
      (Projectivization.affineChart (K := ℂ) k).left_inv (by
        rw [Projectivization.affineChart_source]; exact hz)]
  have hInverse : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω e.symm :=
    projectivizationToComplexPointInverseHolomorphic 1 rfl e he
  let G : Diffeomorph 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ)
      (Projectivization ℂ (Fin 2 → ℂ)) M ∞ :=
    { toEquiv := e, contMDiff_toFun := hForward.of_le le_top,
      contMDiff_invFun := hInverse.of_le le_top }
  obtain ⟨hMtgt, hcurve⟩ := complexCurve_fundamentalClass_eq_neg_tauCeti Y
  let B : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  letI : ChartedSpace ℂ M := B.toHomeomorph.chartedSpaceComp M
  letI : IsManifold 𝓘(ℂ, ℂ) 1 M := hMtgt
  let A : (Fin 1 → ℂ) ≃ₘ[ℂ] EuclideanSpace ℂ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℂ).symm.toDiffeomorph
  letI : ChartedSpace (EuclideanSpace ℂ (Fin 1)) (Projectivization ℂ (Fin 2 → ℂ)) :=
    A.toHomeomorph.chartedSpaceComp _
  have hSrcC : IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 1)) 1
      (Projectivization ℂ (Fin 2 → ℂ)) :=
    (A.isManifold_chartedSpaceComp _).of_le (by simp)
  letI : IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 1)) 1
      (Projectivization ℂ (Fin 2 → ℂ)) := hSrcC
  letI : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin 1)) :=
    InnerProductSpace.complexToReal
  letI : IsManifold 𝓘(ℝ, EuclideanSpace ℂ (Fin 1)) 1
      (Projectivization ℂ (Fin 2 → ℂ)) := hSrcC.restrictScalars ℝ
  letI : IsManifold 𝓘(ℝ, ℂ) 1 M := hMtgt.restrictScalars ℝ
  let F : Diffeomorph 𝓘(ℂ, EuclideanSpace ℂ (Fin 1)) 𝓘(ℂ, ℂ)
      (Projectivization ℂ (Fin 2 → ℂ)) M ∞ :=
    ((A.chartedSpaceCompDiffeomorph (Projectivization ℂ (Fin 2 → ℂ))).trans G).trans
      (B.toDiffeomorph.chartedSpaceCompDiffeomorph M).symm
  have hA : ∀ y, A.chartedSpaceCompDiffeomorph (Projectivization ℂ (Fin 2 → ℂ)) y = y :=
    fun y => congrFun (Diffeomorph.coe_chartedSpaceCompDiffeomorph _ _) y
  have hB : ∀ w, (B.toDiffeomorph.chartedSpaceCompDiffeomorph M).symm w = w := by
    intro w
    have h := Diffeomorph.apply_symm_apply
      (B.toDiffeomorph.chartedSpaceCompDiffeomorph M) w
    rwa [show (B.toDiffeomorph.chartedSpaceCompDiffeomorph M)
        ((B.toDiffeomorph.chartedSpaceCompDiffeomorph M).symm w) =
      (B.toDiffeomorph.chartedSpaceCompDiffeomorph M).symm w from
      congrFun (Diffeomorph.coe_chartedSpaceCompDiffeomorph _ _) _] at h
  have hF : ∀ y, F y = ComplexProjectiveSpace.projectivizationToComplexPoint y := by
    intro y
    show (B.toDiffeomorph.chartedSpaceCompDiffeomorph M).symm
        (G (A.chartedSpaceCompDiffeomorph (Projectivization ℂ (Fin 2 → ℂ)) y)) = _
    rw [hA y]
    show (B.toDiffeomorph.chartedSpaceCompDiffeomorph M).symm (e y) = _
    rw [he y, hB]
  have hE1 : Module.finrank ℂ (EuclideanSpace ℂ (Fin 1)) = 0 + 1 := by
    rw [finrank_euclideanSpace_fin]
  have hG1 : Module.finrank ℂ ℂ = 0 + 1 := by simp
  have horient : ∀ y, (SymplecticGeometry.complexManifoldOrientationOfFinrank
        (EuclideanSpace ℂ (Fin 1)) (Projectivization ℂ (Fin 2 → ℂ)) hE1).IsOrientationPreservingAt
      (SymplecticGeometry.complexManifoldOrientationOfFinrank ℂ M hG1)
      (⇑(F.restrictScalars' ℝ)) y := by
    intro y
    have hloc1 : IsLocalDiffeomorphAt 𝓘(ℂ, EuclideanSpace ℂ (Fin 1)) 𝓘(ℂ, ℂ) 1
        (⇑F) y := (F.isLocalDiffeomorph y).of_le (by simp)
    rw [Diffeomorph.coe_restrictScalars']
    exact hloc1.isOrientationPreservingAt_complexManifoldOrientationOfFinrank hE1 hG1 1
  haveI : PathConnectedSpace (Projectivization ℂ (Fin 2 → ℂ)) :=
    Projectivization.instPathConnectedSpace
  haveI : ConnectedSpace M :=
    (Homeomorph.connectedSpace_iff F.toHomeomorph).mp inferInstance
  haveI : CompactSpace M := F.toHomeomorph.compactSpace
  have hEreal : Module.finrank ℝ (EuclideanSpace ℂ (Fin 1)) = 1 + 1 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  have hFreal : Module.finrank ℝ ℂ = 1 + 1 := by rw [Complex.finrank_real_complex]
  have hmap := Diffeomorph.mapFundamentalClass_toHomologicalOrientation hEreal hFreal
    (SymplecticGeometry.complexManifoldOrientationOfFinrank _ _ hE1)
    (SymplecticGeometry.complexManifoldOrientationOfFinrank _ _ hG1)
    (F.restrictScalars' ℝ) (by norm_num) horient
  rw [TauCeti.HomologicalOrientation.mapFundamentalClass_def] at hmap
  have hp_eq : TopCat.ofHom (F.restrictScalars' ℝ).toHomeomorph.toContinuousMap = p := by
    have hcoe : ∀ y, (F.restrictScalars' ℝ).toHomeomorph.toContinuousMap y =
        ComplexProjectiveSpace.projectivizationToComplexPoint y := by
      intro y
      exact (congrFun (Diffeomorph.coe_restrictScalars' ℝ F) y).trans (hF y)
    show TopCat.ofHom (F.restrictScalars' ℝ).toHomeomorph.toContinuousMap =
      TopCat.ofHom ⟨ComplexProjectiveSpace.projectivizationToComplexPoint,
        ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩
    exact congrArg TopCat.ofHom (ContinuousMap.ext hcoe)
  rw [hp_eq] at hmap
  let Φ0 : (Fin (0 + 1) → ℂ) ≃ₘ[ℂ] EuclideanSpace ℂ (Fin (0 + 1)) :=
    (EuclideanSpace.equiv (Fin (0 + 1)) ℂ).symm.toDiffeomorph
  letI : ChartedSpace (Fin (0 + 1) → ℂ) (Projectivization ℂ (Fin (0 + 1 + 1) → ℂ)) :=
    Projectivization.instChartedSpace
  letI : IsManifold 𝓘(ℂ, Fin (0 + 1) → ℂ) ω (Projectivization ℂ (Fin (0 + 1 + 1) → ℂ)) :=
    Projectivization.instIsManifold ω
  letI : ChartedSpace (EuclideanSpace ℂ (Fin (0 + 1)))
      (Projectivization ℂ (Fin (0 + 1 + 1) → ℂ)) :=
    Φ0.toHomeomorph.chartedSpaceComp _
  have hComplex0 : IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin (0 + 1))) 1
      (Projectivization ℂ (Fin (0 + 1 + 1) → ℂ)) :=
    (Φ0.isManifold_chartedSpaceComp _).of_le (by simp)
  letI : IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin (0 + 1))) 1
      (Projectivization ℂ (Fin (0 + 1 + 1) → ℂ)) := hComplex0
  letI : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin (0 + 1))) :=
    InnerProductSpace.complexToReal
  letI : IsManifold 𝓘(ℝ, EuclideanSpace ℂ (Fin (0 + 1))) 1
      (Projectivization ℂ (Fin (0 + 1 + 1) → ℂ)) :=
    hComplex0.restrictScalars ℝ
  have hdim0 : Module.finrank ℝ (EuclideanSpace ℂ (Fin (0 + 1))) = (2 * 0 + 1) + 1 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  have hE10 : Module.finrank ℂ (EuclideanSpace ℂ (Fin (0 + 1))) = 0 + 1 := by
    rw [finrank_euclideanSpace_fin]
  have hEreal0 : Module.finrank ℝ (EuclideanSpace ℂ (Fin (0 + 1))) = 1 + 1 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  let o0 := TauCeti.complexManifoldOrientation (EuclideanSpace ℂ (Fin (0 + 1)))
    (Projectivization ℂ (Fin (0 + 1 + 1) → ℂ))
  let o0' := o0.reindex (finCongr (by
    rw [finrank_euclideanSpace_fin] :
      2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin (0 + 1))) = (2 * 0 + 1) + 1))
  have hsrc : projectiveComplexFundamentalClass 1 =
      (o0'.toHomologicalOrientation hdim0).fundamentalClass hdim0 := by
    unfold projectiveComplexFundamentalClass
    rfl
  have hsrc2 : (o0'.toHomologicalOrientation hdim0).fundamentalClass hdim0 =
      ((SymplecticGeometry.complexManifoldOrientationOfFinrank _ _ hE10).toHomologicalOrientation
        hEreal0).fundamentalClass hEreal0 := by
    rw [SymplecticGeometry.complexManifoldOrientationOfFinrank_def]
  have htgt : ((SymplecticGeometry.complexManifoldOrientationOfFinrank _ _ hG1).toHomologicalOrientation
        hFreal).fundamentalClass hFreal =
      (TauCeti.complexHomologicalOrientation M).fundamentalClass
        Complex.finrank_real_complex := by
    rw [TauCeti.complexHomologicalOrientation_def,
      SymplecticGeometry.complexManifoldOrientationOfFinrank_def]
  have hpush : ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Z).map p).hom
        (projectiveComplexFundamentalClass 1)) =
      (TauCeti.complexHomologicalOrientation M).fundamentalClass
        Complex.finrank_real_complex := by
    rw [hsrc, hsrc2]
    exact hmap.trans htgt
  have hc : c = - Classical.choose
      (ExistsUnique.exists (integral_complex_fundamental_class 1 Y)) := by
    have h1 : c = (TauCeti.uliftIntHomologyIso T 2).hom
        ((TauCeti.complexHomologicalOrientation M).fundamentalClass
          Complex.finrank_real_complex) := by
      show (TauCeti.uliftIntHomologyIso T 2).hom _ = _
      rw [hpush]
    rw [h1]
    exact hcurve
  have hη := Classical.choose_spec
    (ExistsUnique.exists (integral_complex_fundamental_class 1 Y))
  have hc' : -c = Classical.choose
      (ExistsUnique.exists (integral_complex_fundamental_class 1 Y)) := by
    rw [hc]
    exact neg_neg _
  rw [hc']
  exact hη _ φ hφ hx

end HodgeAtoms
