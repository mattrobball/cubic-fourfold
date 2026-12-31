module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import Mathlib.Algebra.Category.Grp.Abelian
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_value
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
import TauCeti.LinearAlgebra.Complex.Orientation
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.naturality
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_integral_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.neighborhood_excision_bijective
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.real_model_normalization
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.complex_real_orientation_transport
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.complex_real_pair_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear
/-- For a smooth cubic fourfold, the chosen integral fundamental class of `X(ℂ)` (the class
selected by `integral_complex_fundamental_class` through its local chart classes) equals the
fundamental class of the homological orientation of the complex orientation of the underlying
real `8`-manifold, read with integral coefficients. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.cup_eq_integral.fundamental_eq_tau_ceti"]
theorem cupEqIntegral_fundamental_eq_tauCeti
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let _fourfold := «def.cubic_fourfold» F hF hhom hSmooth
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : QuasiSeparated Y.hom := inferInstance
    letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
    letI : ConnectedSpace Y.left := inferInstance
    letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
      AlgebraicGeometry.ComplexPoint.connectedSpace Y
    let _cp := HodgeAtoms.cubicFourfoldComplexPoints F hF hhom
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
        (AlgebraicGeometry.ComplexPoint Y)).2.1
    letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
    letI : CompactSpace (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.1
    Classical.choose (ExistsUnique.exists
        (HodgeAtoms.integral_complex_fundamental_class 4 Y)) =
      (TauCeti.uliftIntHomologyIso (TopCat.of (AlgebraicGeometry.ComplexPoint Y))
          ((2 + 2) + (2 + 2))).hom.hom
        ((((TauCeti.complexManifoldOrientation (Fin 4 → ℂ)
            (AlgebraicGeometry.ComplexPoint Y)).reindex
          (finCongr (show 2 * Module.finrank ℂ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by simp))).toHomologicalOrientation
          (show Module.finrank ℝ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by
            rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex])).fundamentalClass
          (show Module.finrank ℝ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by
            rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex])) := by
  intro _fourfold Y _cp
  classical
  letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  letI : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  letI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  letI : QuasiSeparated Y.hom := inferInstance
  letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
  letI : ConnectedSpace Y.left := inferInstance
  letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
    AlgebraicGeometry.ComplexPoint.connectedSpace Y
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  letI : CompactSpace (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.1
  have hIntClass := HodgeAtoms.integral_complex_fundamental_class 4 Y
  -- Model normalization in complex dimension 4: the Tau Ceti local orientation of
  -- `EuclideanSpace ℂ (Fin 4)` for its complex orientation is the standard complex
  -- local class (the sign `(-1) ^ (7 * 8 / 2)` is `+1`).
  have hstd :
      letI : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin 4)) :=
        InnerProductSpace.complexToReal
      relativeHomologyMap ℤ 8
          (TopPair.isoOfSubset (EuclideanSpace.equiv (Fin 4) ℂ).toHomeomorph
            (fun _ => not_congr (EuclideanSpace.equiv (Fin 4) ℂ).map_eq_zero_iff)).hom
          ((HodgeAtoms.relativeHomologyULiftIntegralIso
            (pointComplementPair (0 : EuclideanSpace ℂ (Fin 4))) 8).hom
            ((OpenPartialHomeomorph.refl (EuclideanSpace ℂ (Fin 4))).localOrientationOfOrientedChart
              (x := 0) (OpenPartialHomeomorph.mem_refl_source (0 : EuclideanSpace ℂ (Fin 4)))
              (n := 7)
              (Orientation.reindex ℝ (EuclideanSpace ℂ (Fin 4)) (finCongr (by
                rw [finrank_euclideanSpace_fin] :
                  2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin 4)) = 8))
                (TauCeti.complexOrientation (EuclideanSpace ℂ (Fin 4))))
              (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin])).val) =
        standardComplexLocalClass ℤ 4 := by
    letI : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin 4)) :=
      InnerProductSpace.complexToReal
    have hconverted :
        relativeHomologyMap ℤ 8
            ((TopPair.isoOfSubset (EuclideanSpace.equiv (Fin 4) ℂ).toHomeomorph
              (fun _ => not_congr (EuclideanSpace.equiv (Fin 4) ℂ).map_eq_zero_iff)).hom ≫
              (standardComplexRealPairIso 4).hom)
            ((HodgeAtoms.relativeHomologyULiftIntegralIso
              (pointComplementPair (0 : EuclideanSpace ℂ (Fin 4))) 8).hom
              ((OpenPartialHomeomorph.refl (EuclideanSpace ℂ (Fin 4))).localOrientationOfOrientedChart
                (x := 0) (OpenPartialHomeomorph.mem_refl_source (0 : EuclideanSpace ℂ (Fin 4)))
                (n := 7)
                (Orientation.reindex ℝ (EuclideanSpace ℂ (Fin 4)) (finCongr (by
                  rw [finrank_euclideanSpace_fin] :
                    2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin 4)) = 8))
                  (TauCeti.complexOrientation (EuclideanSpace ℂ (Fin 4))))
                (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin])).val) =
          standardLocalClass ℤ 8 := by
      rw [HodgeAtoms.projectiveFundamentalClassComparisonComplexRealPairMap]
      rw [AlgebraicTopology.Singular.relativeHomologyMap_comp]
      rw [LinearMap.comp_apply]
      erw [HodgeAtoms.projectiveFundamentalClassComparisonComplexRealOrientationTransport 4
        (by omega)]
      have hFin : finCongr (show 2 * 4 = (2 * 4 - 1) + 1 by omega) = Equiv.refl (Fin 8) := by
        ext i
        rfl
      rw [hFin, Orientation.reindex_refl]
      have hreal := HodgeAtoms.projectiveFundamentalClassComparisonRealModelNormalization 7
      have hpow : ((-1 : ℤ) ^ (7 * (7 + 1) / 2)) = 1 := by decide
      rw [hpow] at hreal
      simpa using hreal
    have hstandard :
        relativeHomologyMap ℤ 8 (standardComplexRealPairIso 4).hom
            (standardComplexLocalClass ℤ 4) = standardLocalClass ℤ 8 := by
      change relativeHomologyMap ℤ 8 (standardComplexRealPairIso 4).hom
          (relativeHomologyMap ℤ 8 (standardComplexRealPairIso 4).inv
            (standardLocalClass ℤ 8)) = standardLocalClass ℤ 8
      rw [← LinearMap.comp_apply]
      rw [← AlgebraicTopology.Singular.relativeHomologyMap_comp]
      simp
    have hcombined :
        relativeHomologyMap ℤ 8 (standardComplexRealPairIso 4).hom
            (relativeHomologyMap ℤ 8
              (TopPair.isoOfSubset (EuclideanSpace.equiv (Fin 4) ℂ).toHomeomorph
                (fun _ => not_congr (EuclideanSpace.equiv (Fin 4) ℂ).map_eq_zero_iff)).hom
              ((HodgeAtoms.relativeHomologyULiftIntegralIso
                (pointComplementPair (0 : EuclideanSpace ℂ (Fin 4))) 8).hom
                ((OpenPartialHomeomorph.refl (EuclideanSpace ℂ (Fin 4))).localOrientationOfOrientedChart
                  (x := 0) (OpenPartialHomeomorph.mem_refl_source (0 : EuclideanSpace ℂ (Fin 4)))
                  (n := 7)
                  (Orientation.reindex ℝ (EuclideanSpace ℂ (Fin 4)) (finCongr (by
                    rw [finrank_euclideanSpace_fin] :
                      2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin 4)) = 8))
                    (TauCeti.complexOrientation (EuclideanSpace ℂ (Fin 4))))
                  (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin])).val)) =
          standardLocalClass ℤ 8 := by
      rw [← LinearMap.comp_apply]
      rw [← AlgebraicTopology.Singular.relativeHomologyMap_comp]
      exact hconverted
    apply (ConcreteCategory.bijective_of_isIso
        (standardComplexRealRelativeHomologyIso ℤ 4).hom).1
    change relativeHomologyMap ℤ 8 (standardComplexRealPairIso 4).hom
        (relativeHomologyMap ℤ 8
          (TopPair.isoOfSubset (EuclideanSpace.equiv (Fin 4) ℂ).toHomeomorph
            (fun _ => not_congr (EuclideanSpace.equiv (Fin 4) ℂ).map_eq_zero_iff)).hom
          ((HodgeAtoms.relativeHomologyULiftIntegralIso
            (pointComplementPair (0 : EuclideanSpace ℂ (Fin 4))) 8).hom
            ((OpenPartialHomeomorph.refl (EuclideanSpace ℂ (Fin 4))).localOrientationOfOrientedChart
              (x := 0) (OpenPartialHomeomorph.mem_refl_source (0 : EuclideanSpace ℂ (Fin 4)))
              (n := 7)
              (Orientation.reindex ℝ (EuclideanSpace ℂ (Fin 4)) (finCongr (by
                rw [finrank_euclideanSpace_fin] :
                  2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin 4)) = 8))
                (TauCeti.complexOrientation (EuclideanSpace ℂ (Fin 4))))
              (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin])).val)) =
      relativeHomologyMap ℤ 8 (standardComplexRealPairIso 4).hom
        (standardComplexLocalClass ℤ 4)
    exact hcombined.trans hstandard.symm
  -- Chart transport: on any complex 4-manifold, the local orientation selected by the
  -- complex manifold orientation in the transferred Euclidean chart is the chart local
  -- class of the preferred complex chart (sign `+1` in complex dimension 4).
  have htransport : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (Fin 4 → ℂ) M] [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω M] (y : M),
      letI : ChartedSpace (EuclideanSpace ℂ (Fin 4)) M :=
        ((EuclideanSpace.equiv (Fin 4) ℂ).symm.toDiffeomorph).toHomeomorph.chartedSpaceComp M
      letI : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin 4)) :=
        InnerProductSpace.complexToReal
      (HodgeAtoms.relativeHomologyULiftIntegralIso (pointComplementPair y) 8).hom
        (((chartAt (EuclideanSpace ℂ (Fin 4)) y).localOrientationOfOrientedChart
          (mem_chart_source _ y)
          (Orientation.reindex ℝ (EuclideanSpace ℂ (Fin 4)) (finCongr (by
            rw [finrank_euclideanSpace_fin] :
              2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin 4)) = 8))
            (TauCeti.complexOrientation (EuclideanSpace ℂ (Fin 4))))
          (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin])).val) =
        HodgeAtoms.chartLocalClass 4 (chartAt (Fin 4 → ℂ) y) y (mem_chart_source _ y) := by
    intro M _ _ _ _ y
    letI : ChartedSpace (EuclideanSpace ℂ (Fin 4)) M :=
      ((EuclideanSpace.equiv (Fin 4) ℂ).symm.toDiffeomorph).toHomeomorph.chartedSpaceComp M
    letI : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin 4)) :=
      InnerProductSpace.complexToReal
    show (HodgeAtoms.relativeHomologyULiftIntegralIso (pointComplementPair y) 8).hom
        (((chartAt (EuclideanSpace ℂ (Fin 4)) y).localOrientationOfOrientedChart
          (mem_chart_source _ y)
          (Orientation.reindex ℝ (EuclideanSpace ℂ (Fin 4)) (finCongr (by
            rw [finrank_euclideanSpace_fin] :
              2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin 4)) = 8))
            (TauCeti.complexOrientation (EuclideanSpace ℂ (Fin 4))))
          (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin])).val) =
        HodgeAtoms.chartLocalClass 4 (chartAt (Fin 4 → ℂ) y) y (mem_chart_source _ y)
    classical
    let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    set ν := Orientation.reindex ℝ (EuclideanSpace ℂ (Fin 4)) (finCongr (by
      rw [finrank_euclideanSpace_fin] :
        2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin 4)) = 8))
      (TauCeti.complexOrientation (EuclideanSpace ℂ (Fin 4))) with hνdef
    have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin 4)) = 7 + 1 := by
      rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    let ψ := chartAt (Fin 4 → ℂ) y
    let φE := chartAt (EuclideanSpace ℂ (Fin 4)) y
    have hx : y ∈ ψ.source := mem_chart_source _ y
    have hyE : y ∈ φE.source := mem_chart_source _ y
    have hchart : φE = ψ ≫ₕ
        (((EuclideanSpace.equiv (Fin 4) ℂ).symm.toDiffeomorph).toHomeomorph).toOpenPartialHomeomorph :=
      Homeomorph.chartAt_chartedSpaceComp _ y
    have hsrc_eq : φE.source = ψ.source := by rw [hchart]; simp
    have happ : ∀ z, φE z = (EuclideanSpace.equiv (Fin 4) ℂ).symm (ψ z) := fun z => by
      rw [hchart]; rfl
    -- The Tau Ceti side: the chart, centred at `y`, carries the local orientation to the model one.
    let gE : C(φE.source, EuclideanSpace ℂ (Fin 4)) :=
      (ContinuousMap.ofClass (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℂ (Fin 4)) :
        EuclideanSpace ℂ (Fin 4) →L[ℝ] EuclideanSpace ℂ (Fin 4))).comp
        ((⟨fun z : EuclideanSpace ℂ (Fin 4) => z - φE y, by fun_prop⟩ :
          C(EuclideanSpace ℂ (Fin 4), EuclideanSpace ℂ (Fin 4))).comp φE.sourceRestrict)
    have hpre : gE ⁻¹' {0} ⊆ {⟨y, hyE⟩} := by
      rintro ⟨z, hz⟩ h0
      have h0' : φE z - φE y = 0 := by
        simpa [gE, Set.mem_preimage, Set.mem_singleton_iff] using h0
      exact Subtype.ext (φE.injOn hz hyE (sub_eq_zero.mp h0'))
    have hT := φE.localHomologyMap_chart_localOrientationOfOrientedChart hyE
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℂ (Fin 4))) ν hdim hdim hpre
    have hmapid : ν.map (Fin (7 + 1))
        (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℂ (Fin 4))).toLinearEquiv = ν := by
      have hrefl : (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℂ (Fin 4))).toLinearEquiv =
          LinearEquiv.refl ℝ (EuclideanSpace ℂ (Fin 4)) := by
        ext z; simp
      rw [hrefl, Orientation.map_refl]
      rfl
    rw [hmapid] at hT
    erw [Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl] at hT
    rw [TauCeti.localHomologyMap_def] at hT
    -- The chart-local-class side, read on the source of `ψ`.
    let inclSrc : neighborhoodPointComplementPair ψ.source y ⟶ pointComplementPair y :=
      neighborhoodPointComplementPairMap ψ.source y
    let chartPair : neighborhoodPointComplementPair ψ.source y ⟶
        neighborhoodPointComplementPair ψ.target (ψ y) :=
      TopPair.ofSubsetHom
        (TopCat.ofHom ⟨fun z => ⟨ψ z.1, ψ.map_source z.2⟩,
          (ψ.continuousOn.comp_continuous continuous_subtypeVal fun z => z.2).subtype_mk _⟩)
        (fun z hz h => hz (ψ.injOn z.2 hx h))
    let invChartPair : neighborhoodPointComplementPair ψ.target (ψ y) ⟶
        neighborhoodPointComplementPair ψ.source y :=
      TopPair.ofSubsetHom
        (TopCat.ofHom ⟨fun v => ⟨ψ.symm v.1, ψ.map_target v.2⟩,
          (ψ.continuousOn_symm.comp_continuous continuous_subtypeVal fun v => v.2).subtype_mk _⟩)
        (fun v hv h => hv (ψ.symm.injOn v.2 (ψ.map_source hx)
          (h.trans (ψ.left_inv hx).symm)))
    have hchart_inv : invChartPair ≫ chartPair = 𝟙 _ := by
      apply MorphismProperty.Arrow.Hom.ext
      · ext v; exact Subtype.ext (Subtype.ext (ψ.right_inv v.1.2))
      · ext v; exact Subtype.ext (ψ.right_inv v.2)
    have hchart_inv' : chartPair ≫ invChartPair = 𝟙 _ := by
      apply MorphismProperty.Arrow.Hom.ext
      · ext z; exact Subtype.ext (Subtype.ext (ψ.left_inv z.1.2))
      · ext z; exact Subtype.ext (ψ.left_inv z.2)
    let τ : puncturedPair ℂ 4 ⟶ pointComplementPair (ψ y) :=
      TopPair.ofSubsetHom
        (TopCat.ofHom ⟨fun w => w + ψ y, by fun_prop⟩)
        (fun w hw h => hw (by simpa using h))
    let τInv : pointComplementPair (ψ y) ⟶ puncturedPair ℂ 4 :=
      TopPair.ofSubsetHom
        (TopCat.ofHom ⟨fun w => w - ψ y, by fun_prop⟩)
        (fun w hw h => hw (sub_eq_zero.mp h))
    have hτ_inv : τ ≫ τInv = 𝟙 _ := by
      apply MorphismProperty.Arrow.Hom.ext
      · ext w; exact Subtype.ext (add_sub_cancel_right (G := Fin 4 → ℂ) w.1 (ψ y))
      · ext w; exact add_sub_cancel_right (G := Fin 4 → ℂ) w (ψ y)
    have hτ_inv' : τInv ≫ τ = 𝟙 _ := by
      apply MorphismProperty.Arrow.Hom.ext
      · ext w; exact Subtype.ext (sub_add_cancel (G := Fin 4 → ℂ) w.1 (ψ y))
      · ext w; exact sub_add_cancel (G := Fin 4 → ℂ) w (ψ y)
    have hExcTgt : Function.Bijective
        (relativeHomologyMap ℤ 8 (neighborhoodPointComplementPairMap ψ.target (ψ y))) :=
      neighborhood_excision_bijective ψ.target (ψ y) ψ.open_target (ψ.map_source hx) 8
    have hgPair_inj : Function.Injective (relativeHomologyMap ℤ 8
        (chartPair ≫ neighborhoodPointComplementPairMap ψ.target (ψ y) ≫ τInv)) := by
      rw [relativeHomologyMap_comp, relativeHomologyMap_comp]
      have h2 : Function.Injective (relativeHomologyMap ℤ 8 τInv) := by
        intro a b hab
        have h := congrArg (relativeHomologyMap ℤ 8 τ) hab
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relativeHomologyMap_comp, hτ_inv',
          relativeHomologyMap_id] at h
        exact h
      have h3 : Function.Injective (relativeHomologyMap ℤ 8 chartPair) := by
        intro a b hab
        have h := congrArg (relativeHomologyMap ℤ 8 invChartPair) hab
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relativeHomologyMap_comp,
          hchart_inv', relativeHomologyMap_id] at h
        exact h
      exact h2.comp (hExcTgt.1.comp h3)
    -- The Tau Ceti local orientation, read on the source of `ψ`.
    let srcIso : TopPair.ofSubset ({⟨y, hyE⟩}ᶜ : Set (TopCat.of φE.source)) ⟶
        neighborhoodPointComplementPair ψ.source y :=
      TopPair.ofSubsetHom
        (TopCat.ofHom ⟨fun z => ⟨z.1, hsrc_eq ▸ z.2⟩, continuous_subtypeVal.subtype_mk _⟩)
        (fun z hz h => hz (Subtype.ext h))
    let uSrc0 := ((φE.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨y, hyE⟩
      8).symm (φE.localOrientationOfOrientedChart hyE ν hdim)).val
    let uSrc : ((neighborhoodPointComplementPair ψ.source y).singularHomology Z 8 :
        ModuleCat.{0} ℤ) :=
      (TopPair.singularHomologyMap srcIso Z 8).hom uSrc0
    have huSrc_exc :
        relativeHomologyMap ℤ 8 inclSrc
            ((HodgeAtoms.relativeHomologyULiftIntegralIso
              (neighborhoodPointComplementPair ψ.source y) 8).hom uSrc) =
          (HodgeAtoms.relativeHomologyULiftIntegralIso (pointComplementPair y) 8).hom
            (φE.localOrientationOfOrientedChart hyE ν hdim).val := by
      rw [← HodgeAtoms.relativeHomologyULiftIntegralIso_naturality inclSrc uSrc]
      congr 1
      dsimp only [uSrc]
      rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp]
      have hmap_eq : TopPair.singularHomologyMap (srcIso ≫ inclSrc) Z 8 =
          (TauCeti.localHomologyIsoOfIsOpenEmbedding Z φE.open_source.isOpenEmbedding_subtypeVal
            ⟨y, hyE⟩ 8).hom := by
        rw [TauCeti.localHomologyIsoOfIsOpenEmbedding_hom, TauCeti.localHomologyMap_def]
        congr 1
        apply TopPair.hom_ext_of_fst
        ext z
        rw [TopPair.ofSubsetMap_fst]
        rfl
      rw [hmap_eq]
      have h1 := ConcreteCategory.congr_hom
        (TauCeti.localHomologyIsoOfIsOpenEmbedding Z φE.open_source.isOpenEmbedding_subtypeVal
          ⟨y, hyE⟩ 8).inv_hom_id (φE.localOrientationOfOrientedChart hyE ν hdim).val
      have hu : uSrc0 = (TauCeti.localHomologyIsoOfIsOpenEmbedding Z
          φE.open_source.isOpenEmbedding_subtypeVal ⟨y, hyE⟩ 8).inv.hom
          (φE.localOrientationOfOrientedChart hyE ν hdim).val := by
        simp [uSrc0]
        rfl
      rw [hu]
      exact h1
    let vTgt := Function.invFun
      (relativeHomologyMap ℤ 8 (neighborhoodPointComplementPairMap ψ.target (ψ y)))
      (relativeHomologyMap ℤ 8 τ (standardComplexLocalClass ℤ 4))
    let vSrc := relativeHomologyMap ℤ 8 invChartPair vTgt
    have hvSrc_exc : relativeHomologyMap ℤ 8 inclSrc vSrc =
        HodgeAtoms.chartLocalClass 4 ψ y hx := by
      have hcomp : invChartPair ≫ inclSrc = chartTargetInverseAtSourcePairMap 4 ψ y := by
        ext t <;> rfl
      rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, hcomp]
      rfl
    have hRHS : relativeHomologyMap ℤ 8
        (chartPair ≫ neighborhoodPointComplementPairMap ψ.target (ψ y) ≫ τInv) vSrc =
          standardComplexLocalClass ℤ 4 := by
      rw [relativeHomologyMap_comp, relativeHomologyMap_comp]
      simp only [LinearMap.comp_apply]
      have hc1 : relativeHomologyMap ℤ 8 chartPair vSrc = vTgt := by
        dsimp only [vSrc]
        rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, hchart_inv,
          relativeHomologyMap_id]
        rfl
      have hc2 : relativeHomologyMap ℤ 8 (neighborhoodPointComplementPairMap ψ.target (ψ y))
          vTgt =
            relativeHomologyMap ℤ 8 τ (standardComplexLocalClass ℤ 4) :=
        Function.rightInverse_invFun hExcTgt.2 _
      rw [hc1, hc2, ← LinearMap.comp_apply, ← relativeHomologyMap_comp, hτ_inv,
        relativeHomologyMap_id]
      rfl
    -- The comparison map, read through `pairIso`, is the centred chart map of the Tau Ceti side.
    let eC := EuclideanSpace.equiv (Fin 4) ℂ
    let pairIso : pointComplementPair (0 : EuclideanSpace ℂ (Fin 4)) ≅ puncturedPair ℂ 4 :=
      TopPair.isoOfSubset eC.toHomeomorph (fun _ => not_congr eC.map_eq_zero_iff)
    have hpair_eq : srcIso ≫ chartPair ≫
        neighborhoodPointComplementPairMap ψ.target (ψ y) ≫ τInv =
        TopPair.ofSubsetMap (X := TopCat.of φE.source)
            (Y := TopCat.of (EuclideanSpace ℂ (Fin 4)))
            (B := ({⟨y, hyE⟩} : Set φE.source)ᶜ)
            (B' := ({0} : Set (EuclideanSpace ℂ (Fin 4)))ᶜ)
            (TopCat.ofHom gE)
            ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 hpre)) ≫
          pairIso.hom := by
      apply TopPair.hom_ext_of_fst
      ext z
      have t1 : (TopPair.Hom.fst (TopPair.ofSubsetMap (X := TopCat.of φE.source)
            (Y := TopCat.of (EuclideanSpace ℂ (Fin 4)))
            (B := ({⟨y, hyE⟩} : Set φE.source)ᶜ)
            (B' := ({0} : Set (EuclideanSpace ℂ (Fin 4)))ᶜ)
            (TopCat.ofHom gE)
            ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 hpre)) ≫
          pairIso.hom)) z = eC.toHomeomorph (gE z) := by
        rw [TopPair.Hom.fst_comp, TopCat.comp_app, TopPair.ofSubsetMap_fst_apply]
        rfl
      have t2 : gE z = (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℂ (Fin 4)))
          (φE.sourceRestrict z - φE y) := rfl
      have t3 : eC.toHomeomorph (gE z) = eC (gE z) := rfl
      rw [t1, t3, t2]
      change (ψ z.1 - ψ y : Fin 4 → ℂ) = _
      erw [OpenPartialHomeomorph.sourceRestrict_apply]
      rw [ContinuousLinearEquiv.refl_apply, happ, happ, map_sub,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    have hLHS : relativeHomologyMap ℤ 8
        (chartPair ≫ neighborhoodPointComplementPairMap ψ.target (ψ y) ≫ τInv)
          ((HodgeAtoms.relativeHomologyULiftIntegralIso
            (neighborhoodPointComplementPair ψ.source y) 8).hom uSrc) =
          standardComplexLocalClass ℤ 4 := by
      rw [← HodgeAtoms.relativeHomologyULiftIntegralIso_naturality _ uSrc]
      have key := congrArg (fun f => (TopPair.singularHomologyMap f Z 8).hom uSrc0) hpair_eq
      simp only [TopPair.singularHomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
        at key ⊢
      dsimp only [uSrc]
      rw [key]
      erw [hT]
      rw [HodgeAtoms.relativeHomologyULiftIntegralIso_naturality]
      exact hstd
    refine huSrc_exc.symm.trans ?_
    rw [← hvSrc_exc]
    congr 1
    apply hgPair_inj
    rw [hLHS, hRHS]
  -- The Euclidean transferred structure on `ComplexPoint Y`, and the two homological
  -- orientations (for the `Fin 4 → ℂ` model and for the Euclidean model).
  letI : ChartedSpace (EuclideanSpace ℂ (Fin 4)) (AlgebraicGeometry.ComplexPoint Y) :=
    ((EuclideanSpace.equiv (Fin 4) ℂ).symm.toDiffeomorph).toHomeomorph.chartedSpaceComp _
  have hComplexEuc : IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 4)) 1
      (AlgebraicGeometry.ComplexPoint Y) :=
    (((EuclideanSpace.equiv (Fin 4) ℂ).symm.toDiffeomorph).isManifold_chartedSpaceComp _).of_le
      (by simp)
  letI : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin 4)) :=
    InnerProductSpace.complexToReal
  letI : IsManifold 𝓘(ℝ, EuclideanSpace ℂ (Fin 4)) 1 (AlgebraicGeometry.ComplexPoint Y) :=
    hComplexEuc.restrictScalars ℝ
  set oManOur := (TauCeti.complexManifoldOrientation (Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).reindex
    (finCongr (show 2 * Module.finrank ℂ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by simp)) with hoManOur
  set hn8 : Module.finrank ℝ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) :=
    (show Module.finrank ℝ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by
      rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex]) with hhn8
  set oHomOur := oManOur.toHomologicalOrientation hn8 with hoHomOur
  set oManEuc := TauCeti.complexManifoldOrientation (EuclideanSpace ℂ (Fin 4))
    (AlgebraicGeometry.ComplexPoint Y) with hoManEuc
  set oManEuc' := oManEuc.reindex (finCongr (by
    rw [finrank_euclideanSpace_fin] :
      2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin 4)) = 8)) with hoManEuc'
  have hdimEuc : Module.finrank ℝ (EuclideanSpace ℂ (Fin 4)) = 7 + 1 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  set oHomEuc := oManEuc'.toHomologicalOrientation hdimEuc with hoHomEuc
  set ν := Orientation.reindex ℝ (EuclideanSpace ℂ (Fin 4)) (finCongr (by
    rw [finrank_euclideanSpace_fin] :
      2 * Module.finrank ℂ (EuclideanSpace ℂ (Fin 4)) = 8))
    (TauCeti.complexOrientation (EuclideanSpace ℂ (Fin 4))) with hνdef
  -- The Euclidean homological orientation at `x` is the oriented preferred Euclidean chart.
  have hEuc : ∀ x : AlgebraicGeometry.ComplexPoint Y, oHomEuc x =
      (chartAt (EuclideanSpace ℂ (Fin 4)) x).localOrientationOfOrientedChart
        (mem_chart_source _ x) ν hdimEuc := by
    intro x
    have hωEuc : oManEuc'.orientationAt x = ν := by
      simp only [hoManEuc', hoManEuc, TauCeti.Manifold.Orientation.orientationAt_reindex,
        TauCeti.orientationAt_complexManifoldOrientation_eq_complexOrientation, hνdef]
      rfl
    have h1 : oHomEuc x =
        TauCeti.localOrientationOfManifoldOrientation oManEuc' hdimEuc x :=
      TauCeti.Manifold.Orientation.toHomologicalOrientation_apply hdimEuc oManEuc' x
    rw [h1, TauCeti.localOrientationOfManifoldOrientation_eq, hωEuc]
  -- The `Fin 4 → ℂ` homological orientation at `x` is the same oriented Euclidean chart.
  have hOur : ∀ x : AlgebraicGeometry.ComplexPoint Y, oHomOur x =
      (chartAt (EuclideanSpace ℂ (Fin 4)) x).localOrientationOfOrientedChart
        (mem_chart_source _ x) ν hdimEuc := by
    intro x
    have hωOur : oManOur.orientationAt x =
        Orientation.reindex ℝ (Fin 4 → ℂ)
          (finCongr (show 2 * Module.finrank ℂ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by simp))
          (TauCeti.complexOrientation (Fin 4 → ℂ)) := by
      simp only [hoManOur, TauCeti.Manifold.Orientation.orientationAt_reindex,
        TauCeti.orientationAt_complexManifoldOrientation_eq_complexOrientation]
      rfl
    let Llin : (Fin 4 → ℂ) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin 4) :=
      LinearEquiv.restrictScalars ℝ (EuclideanSpace.equiv (Fin 4) ℂ).symm.toLinearEquiv
    let L : (Fin 4 → ℂ) ≃L[ℝ] EuclideanSpace ℂ (Fin 4) :=
      Llin.toContinuousLinearEquiv
    have hchartEq : (chartAt (Fin 4 → ℂ) x).transHomeomorph
          ((𝓘(ℝ, Fin 4 → ℂ)).toHomeomorph.trans L.toHomeomorph) =
        chartAt (EuclideanSpace ℂ (Fin 4)) x := by
      rw [Homeomorph.chartAt_chartedSpaceComp]
      have hhomeo : (𝓘(ℝ, Fin 4 → ℂ)).toHomeomorph.trans L.toHomeomorph =
          ((EuclideanSpace.equiv (Fin 4) ℂ).symm.toDiffeomorph).toHomeomorph := by
        ext z
        rfl
      rw [hhomeo, OpenPartialHomeomorph.transHomeomorph_eq_trans]
    have hωEq : (Orientation.reindex ℝ (Fin 4 → ℂ)
          (finCongr (show 2 * Module.finrank ℂ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by simp))
          (TauCeti.complexOrientation (Fin 4 → ℂ))).map (Fin ((2 + 2) + (2 + 2)))
          L.toLinearEquiv = ν := by
      rw [hνdef, Orientation.map_reindex]
      have hmap := LinearEquiv.map_complexOrientation
        (EuclideanSpace.equiv (Fin 4) ℂ).symm.toLinearEquiv
      rw [show L.toLinearEquiv =
          LinearEquiv.restrictScalars ℝ (EuclideanSpace.equiv (Fin 4) ℂ).symm.toLinearEquiv
          from rfl, hmap, ← Orientation.reindex_trans]
      congr 1
    have h1 : oHomOur x =
        TauCeti.localOrientationOfManifoldOrientation oManOur hn8 x :=
      TauCeti.Manifold.Orientation.toHomologicalOrientation_apply hn8 oManOur x
    rw [h1,
      TauCeti.localOrientationOfManifoldOrientation_eq_localOrientationOfOrientedChart_transHomeomorph
        oManOur hn8 x hωOur L hdimEuc]
    congr 1
  have hlocal : ∀ x : AlgebraicGeometry.ComplexPoint Y,
      (oHomOur x).val = (oHomEuc x).val := fun x => by rw [hOur x, hEuc x]
  -- Hence the two fundamental classes agree.
  have hγ : oHomEuc.fundamentalClass hdimEuc = oHomOur.fundamentalClass hn8 := by
    apply TauCeti.HomologicalOrientation.eq_fundamentalClass
    intro x
    rw [TauCeti.HomologicalOrientation.singularHomologyToLocalHomology_fundamentalClass]
    exact (hlocal x).symm
  -- The transported Tau Ceti fundamental class has the chart local classes as its
  -- local images, so by uniqueness it is the chosen integral fundamental class.
  have hRHSprop : ∀ (x : AlgebraicGeometry.ComplexPoint Y)
      (φ : OpenPartialHomeomorph (AlgebraicGeometry.ComplexPoint Y) (Fin 4 → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y) →
      ∀ hx : x ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 4)).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of (AlgebraicGeometry.ComplexPoint Y))
              ((2 + 2) + (2 + 2))).hom.hom (oHomOur.fundamentalClass hn8)) =
          HodgeAtoms.chartLocalClass 4 φ x hx := by
    intro x φ hφ hx
    rw [← HodgeAtoms.chartLocalClass_eq 4 (chartAt (Fin 4 → ℂ) x) φ
      (IsManifold.chart_mem_maximalAtlas x) hφ x (mem_chart_source _ x) hx, ← hγ]
    have hproj := proper_degree_integral_projection (pointComplementPair x) (2 * 4)
    have hstep : (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 4)).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of (AlgebraicGeometry.ComplexPoint Y))
              (2 * 4)).hom.hom (oHomEuc.fundamentalClass hdimEuc)) =
        (HodgeAtoms.relativeHomologyULiftIntegralIso (pointComplementPair x) (2 * 4)).hom
          ((TauCeti.singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x (2 * 4))
            (oHomEuc.fundamentalClass hdimEuc)) := by
      have h := ConcreteCategory.congr_hom hproj (oHomEuc.fundamentalClass hdimEuc)
      rw [TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ]
      exact h
    refine Eq.trans hstep ?_
    rw [TauCeti.HomologicalOrientation.singularHomologyToLocalHomology_fundamentalClass, hEuc x]
    exact htransport _ x
  exact hIntClass.unique (Classical.choose_spec (ExistsUnique.exists hIntClass)) hRHSprop

end
