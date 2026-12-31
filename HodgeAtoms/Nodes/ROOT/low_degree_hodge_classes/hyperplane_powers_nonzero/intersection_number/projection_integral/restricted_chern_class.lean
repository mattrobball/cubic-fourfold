module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import TauCeti.AlgebraicTopology.Cohomology.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_bundle_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Data.Finsupp.Interval

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicTopology.Singular

-- `ModuleCat ℤ` with its `ℤ`-linear structure as a category of modules, as in
-- `integralCoefficientMap`.
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open scoped Manifold ContDiff

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The rational singular first Chern class of the restricted Serre bundle is the pullback of the
ambient rational hyperplane class. Both classes use the same exponential-sequence convention,
constant-sheaf comparison, and integral-to-rational coefficient map. The inclusion is the
analytic map induced by the canonical closed immersion of the cubic hypersurface into projective
five-space. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projection_integral.restricted_chern_class"]
theorem restrictedChernClass_pullback
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let P5 : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    let X : Over (Spec ↧ℂ) := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let projectiveComparison := cubicAmbientProjectiveSpaceComparison
    let e : Proj A ≅ P5.left := Classical.choose projectiveComparison
    let he : e.hom ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0))) :=
        Classical.choose_spec projectiveComparison
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A)
        (Proj.twistingSheaf A 1) := projectiveSpaceTwistInvertible 1
    let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf P5.left :=
      ⟨(Scheme.Modules.pullback e.inv).obj (Proj.twistingSheaf A 1), by infer_instance⟩
    let L5 := generalAnalyticLineBundle P5 O1
    let iScheme : X.left ⟶ P5.left := cubicHypersurfaceInclusion F hF hhom ≫ e.hom
    let iOver : X ⟶ P5 := Over.homMk iScheme
      (cubicHypersurfaceStructureMapFactorization F hF hhom e he)
    let i : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint P5) :=
      TopCat.ofHom (Point.continuousMap iOver)
    let O1X : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left :=
      ⟨restrictedSerreBundle F hF hhom hsmooth, by
        change TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.left
          ((Scheme.Modules.pullback (cubicHypersurfaceInclusion F hF hhom)).obj
            (Proj.twistingSheaf A 1))
        infer_instance⟩
    let LX := generalAnalyticLineBundle X O1X
    letI : SmoothOfRelativeDimension 5 P5.hom := projective_space_smooth_relative_dimension 5
    letI : SmoothOfRelativeDimension 4 X.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    letI : IsProjective X.hom := cubicHypersurface_isProjective F hF hhom hsmooth
    letI : T2Space (ComplexPoint P5) := inferInstance
    letI : T2Space (ComplexPoint X) := inferInstance
    letI : SecondCountableTopology (ComplexPoint P5) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint P5)
    letI : SecondCountableTopology (ComplexPoint X) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint X)
    letI : L5.IsContMDiff 𝓘(ℂ, Fin 5 → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic P5 O1).1 5
    letI : LX.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic X O1X).1 4
    let T5 : TopCat := TopCat.of (ComplexPoint P5)
    let TX : TopCat := TopCat.of (ComplexPoint X)
    let h : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) 2).obj (Opposite.op T5) :=
      (integralCoefficientMap T5 2).hom
        ((cochainModelComparison ℤ T5 2).hom
          (integralFirstChernClass 5 (ComplexPoint P5) L5.Fiber))
    let P : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) 2).obj (Opposite.op TX) :=
      (integralCoefficientMap TX 2).hom
        ((cochainModelComparison ℤ TX 2).hom
          (integralFirstChernClass 4 (ComplexPoint X) LX.Fiber))
    P = TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) i 2 h := by
  intro A P5 X projectiveComparison e he O1 L5 iScheme iOver i O1X LX
    T5 TX h P
  haveI : SmoothOfRelativeDimension 5 P5.hom := projective_space_smooth_relative_dimension 5
  haveI : SmoothOfRelativeDimension 4 X.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  haveI : IsProjective X.hom := cubicHypersurface_isProjective F hF hhom hsmooth
  haveI : T2Space (ComplexPoint P5) := inferInstance
  haveI : T2Space (ComplexPoint X) := inferInstance
  haveI : SecondCountableTopology (ComplexPoint P5) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint P5)
  haveI : SecondCountableTopology (ComplexPoint X) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint X)
  haveI : L5.IsContMDiff 𝓘(ℂ, Fin 5 → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic P5 O1).1 5
  haveI : LX.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic X O1X).1 4
  have hLX_eq_pullback : integralFirstChernClass 4 (ComplexPoint X) LX.Fiber
      = AlgebraicTopology.Singular.cohomologyMap ℤ 2 i
          (integralFirstChernClass 5 (ComplexPoint P5) L5.Fiber) := by
    let ProjOver : Over (Spec ↧ℂ) :=
      Over.mk (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0))))
    let Mproj : TauCeti.AlgebraicGeometry.InvertibleSheaf (Proj A) :=
      ⟨Proj.twistingSheaf A 1, projectiveSpaceTwistInvertible 1⟩
    let LBproj := generalAnalyticLineBundle ProjOver Mproj
    have hProjOver_hom : ProjOver.hom =
        Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0))) := rfl
    have hX_hom : X.hom = cubicHypersurfaceInclusion F hF hhom ≫ ProjOver.hom := by
      unfold ProjOver
      rw [← he]
      exact (cubicHypersurfaceStructureMapFactorization F hF hhom e he).symm
    let gX : X ⟶ ProjOver := Over.homMk (cubicHypersurfaceInclusion F hF hhom) hX_hom.symm
    have hP5_hom : P5.hom = e.inv ≫ ProjOver.hom := by
      unfold ProjOver
      rw [← he]
      calc P5.hom = 𝟙 _ ≫ P5.hom := (Category.id_comp _).symm
        _ = (e.inv ≫ e.hom) ≫ P5.hom := by rw [← e.inv_hom_id]
        _ = e.inv ≫ (e.hom ≫ P5.hom) := Category.assoc _ _ _
    let gP5 : P5 ⟶ ProjOver := Over.homMk e.inv hP5_hom.symm
    have hProj_hom : ProjOver.hom = e.hom ≫ P5.hom := by unfold ProjOver; exact he.symm
    let eHom : ProjOver ⟶ P5 := Over.homMk e.hom hProj_hom.symm
    haveI : SmoothOfRelativeDimension 5 P5.hom :=
      projective_space_smooth_relative_dimension 5
    haveI : SmoothOfRelativeDimension 0 e.hom := inferInstance
    have hSmoothProj : SmoothOfRelativeDimension 5 ProjOver.hom := by
      have h : SmoothOfRelativeDimension (0 + 5) (e.hom ≫ P5.hom) := inferInstance
      simpa [hProj_hom] using h
    haveI := hSmoothProj
    haveI : T2Space (ComplexPoint P5) := inferInstance
    haveI : T2Space (ComplexPoint X) := inferInstance
    have hIsoProjP5 : ProjOver ≅ P5 :=
      { hom := eHom
        inv := gP5
        hom_inv_id := by ext1; simp [eHom, gP5]
        inv_hom_id := by ext1; simp [eHom, gP5] }
    have hHomeoProjP5 : ComplexPoint ProjOver ≃ₜ ComplexPoint P5 :=
      Point.isoMapHomeomorph hIsoProjP5
    haveI : T2Space (ComplexPoint ProjOver) := hHomeoProjP5.symm.t2Space
    haveI : SecondCountableTopology (ComplexPoint P5) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint P5)
    haveI : SecondCountableTopology (ComplexPoint X) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint X)
    haveI : SecondCountableTopology (ComplexPoint ProjOver) :=
      hHomeoProjP5.secondCountableTopology
    haveI : (generalAnalyticLineBundle ProjOver Mproj).IsContMDiff 𝓘(ℂ, Fin 5 → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic ProjOver Mproj).1 5
    have hLX_pullback : integralFirstChernClass 4 (ComplexPoint X) LX.Fiber =
        AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap gX))
          (integralFirstChernClass 5 (ComplexPoint ProjOver) LBproj.Fiber) := by
      haveI : (generalAnalyticLineBundle X ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback gX.left).obj Mproj)).IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω :=
        (algebraicLineBundleCore_isHolomorphic X _).1 4
      have hContPull : ContMDiffVectorBundle ω ℂ ((Point.continuousMap gX) *ᵖ LBproj.Fiber) 𝓘(ℂ, Fin 4 → ℂ) :=
        (algebraicLineBundleCore_isHolomorphic ProjOver Mproj).2 X gX 4
      letI := hContPull
      obtain ⟨e_fib, Φ, _, hΦsymm, _, hΦhol⟩ := analytic_pullback_bundle_iso X ProjOver gX Mproj
      have h1 : integralFirstChernClass 4 (ComplexPoint X) (generalAnalyticLineBundle X ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback gX.left).obj Mproj)).Fiber =
          integralFirstChernClass 4 (ComplexPoint X) ((Point.continuousMap gX) *ᵖ LBproj.Fiber) := by
        have hinv := (hΦhol 4).2
        refine integralFirstChernClass_of_bundleEquiv 4 (ComplexPoint X) _ _ e_fib ?_
        refine hinv.congr ?_
        intro q
        exact (hΦsymm q).symm
      let fHol : ContMDiffMap 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) (ComplexPoint X) (ComplexPoint ProjOver) ω :=
        ⟨Point.map gX, complexPoint_map_contMDiff X ProjOver gX 4 5⟩
      have h2 : integralFirstChernClass 4 (ComplexPoint X) ((Point.continuousMap gX) *ᵖ LBproj.Fiber) =
          AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap gX))
            (integralFirstChernClass 5 (ComplexPoint ProjOver) LBproj.Fiber) :=
        integralFirstChernClass_pullback 4 5 (ComplexPoint X) (ComplexPoint ProjOver) fHol LBproj.Fiber
      exact h1.trans h2
    have hL5_pullback : integralFirstChernClass 5 (ComplexPoint P5) L5.Fiber =
        AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap gP5))
          (integralFirstChernClass 5 (ComplexPoint ProjOver) LBproj.Fiber) := by
      haveI : (generalAnalyticLineBundle P5 ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback gP5.left).obj Mproj)).IsContMDiff 𝓘(ℂ, Fin 5 → ℂ) ω :=
        (algebraicLineBundleCore_isHolomorphic P5 _).1 5
      have hContPull : ContMDiffVectorBundle ω ℂ ((Point.continuousMap gP5) *ᵖ LBproj.Fiber) 𝓘(ℂ, Fin 5 → ℂ) :=
        (algebraicLineBundleCore_isHolomorphic ProjOver Mproj).2 P5 gP5 5
      letI := hContPull
      obtain ⟨e_fib, Φ, _, hΦsymm, _, hΦhol⟩ := analytic_pullback_bundle_iso P5 ProjOver gP5 Mproj
      have h1 : integralFirstChernClass 5 (ComplexPoint P5) (generalAnalyticLineBundle P5 ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback gP5.left).obj Mproj)).Fiber =
          integralFirstChernClass 5 (ComplexPoint P5) ((Point.continuousMap gP5) *ᵖ LBproj.Fiber) := by
        have hinv := (hΦhol 5).2
        refine integralFirstChernClass_of_bundleEquiv 5 (ComplexPoint P5) _ _ e_fib ?_
        refine hinv.congr ?_
        intro q
        exact (hΦsymm q).symm
      let fHol : ContMDiffMap 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) (ComplexPoint P5) (ComplexPoint ProjOver) ω :=
        ⟨Point.map gP5, complexPoint_map_contMDiff P5 ProjOver gP5 5 5⟩
      have h2 : integralFirstChernClass 5 (ComplexPoint P5) ((Point.continuousMap gP5) *ᵖ LBproj.Fiber) =
          AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap gP5))
            (integralFirstChernClass 5 (ComplexPoint ProjOver) LBproj.Fiber) :=
        integralFirstChernClass_pullback 5 5 (ComplexPoint P5) (ComplexPoint ProjOver) fHol LBproj.Fiber
      exact h1.trans h2
    have hOverComp : iOver = gX ≫ eHom := by
      ext1
      rfl
    have hComp : (TopCat.ofHom (Point.continuousMap iOver)) =
        (TopCat.ofHom (Point.continuousMap gX)) ≫ (TopCat.ofHom (Point.continuousMap eHom)) := by
      rw [hOverComp]
      ext1
      rfl
    have hOverInv : eHom ≫ gP5 = 𝟙 ProjOver := by
      ext1
      exact e.hom_inv_id
    have hInv : (TopCat.ofHom (Point.continuousMap eHom)) ≫ (TopCat.ofHom (Point.continuousMap gP5)) =
        𝟙 (TopCat.of (ComplexPoint ProjOver)) := by
      have h1 : TopCat.ofHom (Point.continuousMap eHom) ≫ TopCat.ofHom (Point.continuousMap gP5) =
          TopCat.ofHom (Point.continuousMap (eHom ≫ gP5)) := by ext1; rfl
      rw [h1, hOverInv]
      ext1
      rfl
    have hcohom : AlgebraicTopology.Singular.cohomologyMap ℤ 2
          (TopCat.ofHom (Point.continuousMap gX))
          (integralFirstChernClass 5 (ComplexPoint ProjOver) LBproj.Fiber) =
        AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap iOver))
          (integralFirstChernClass 5 (ComplexPoint P5) L5.Fiber) := by
      rw [hL5_pullback]
      have hCompCoh : AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap iOver)) =
          (AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap gX))).comp
            (AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap eHom))) := by
        rw [hComp]
        exact AlgebraicTopology.Singular.cohomologyMap_comp ℤ 2
          (TopCat.ofHom (Point.continuousMap gX)) (TopCat.ofHom (Point.continuousMap eHom))
      rw [hCompCoh]
      simp only [LinearMap.comp_apply]
      have hId : (AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap eHom))).comp
          (AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap gP5))) =
          LinearMap.id := by
        have h := AlgebraicTopology.Singular.cohomologyMap_comp ℤ 2
          (TopCat.ofHom (Point.continuousMap eHom)) (TopCat.ofHom (Point.continuousMap gP5))
        rw [hInv, AlgebraicTopology.Singular.cohomologyMap_id] at h
        exact h.symm
      have hVal : (AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap eHom)))
          (AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap gP5))
            (integralFirstChernClass 5 (ComplexPoint ProjOver) LBproj.Fiber)) =
          integralFirstChernClass 5 (ComplexPoint ProjOver) LBproj.Fiber := by
        have h1 : ((AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap eHom))).comp
            (AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap gP5))))
            (integralFirstChernClass 5 (ComplexPoint ProjOver) LBproj.Fiber) =
            integralFirstChernClass 5 (ComplexPoint ProjOver) LBproj.Fiber := by
          rw [hId]; simp
        rwa [LinearMap.comp_apply] at h1
      rwa [hVal]
    exact hLX_pullback.trans hcohom
  have hcoeff_natural : P = ((forget₂ (ModuleCat ℚ) AddCommGrpCat).map
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) i 2)).hom h := by
    show (integralCoefficientMap TX 2).hom
        ((cochainModelComparison ℤ TX 2).hom
          (integralFirstChernClass 4 (ComplexPoint X) LX.Fiber)) =
      ((forget₂ (ModuleCat ℚ) AddCommGrpCat).map
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) i 2)).hom
        ((integralCoefficientMap T5 2).hom
          ((cochainModelComparison ℤ T5 2).hom
            (integralFirstChernClass 5 (ComplexPoint P5) L5.Fiber)))
    rw [hLX_eq_pullback]
    exact integralCoefficientMap_cochainModelComparison_natural 2 i _
  rw [hcoeff_natural]
  rfl

end HodgeAtoms
