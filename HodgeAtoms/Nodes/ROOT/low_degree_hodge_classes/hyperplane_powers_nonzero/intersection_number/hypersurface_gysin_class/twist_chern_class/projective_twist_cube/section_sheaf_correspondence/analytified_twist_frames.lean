module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.carrier
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.holomorphic_section_sheaf
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.standard_projective_bundle_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import Mathlib.Data.Finsupp.Interval

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For any scheme isomorphism `e : Proj ℂ[x₀,…,x₅] ≅ ℙ⁵_ℂ` and the two analytified Serre
twists `O(1)` and `O(3)` transported along `e`, their holomorphic section sheaves are isomorphic
to the section sheaves of the associated analytic line bundles, and the isomorphisms identify the
standard `xᵢ` and `xᵢ³` chart frames by evaluation. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.section_sheaf_correspondence.analytified_twist_frames"]
theorem sectionSheafAnalytifiedTwistFrames
    (e : Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≅
      ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))) :
    let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let P5 : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    let F1 : (Proj A).Modules := Proj.twistingSheaf A 1
    let F3 : (Proj A).Modules := Proj.twistingSheaf A 3
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A) F1 :=
      projectiveSpaceTwistInvertible 1
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A) F3 :=
      projectiveSpaceTwistInvertible 3
    let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf P5.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj ⟨F1, inferInstance⟩
    let O3 : TauCeti.AlgebraicGeometry.InvertibleSheaf P5.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj ⟨F3, inferInstance⟩
    let η_e := (Scheme.Modules.pullbackPushforwardAdjunction e.inv).unit
    let L1 := generalAnalyticLineBundle P5 O1
    let L3 := generalAnalyticLineBundle P5 O3
    let I := 𝓘(ℂ, Fin 5 → ℂ)
    letI : SmoothOfRelativeDimension 5 P5.hom :=
      projective_space_smooth_relative_dimension 5
    letI : T2Space (ComplexPoint P5) := inferInstance
    letI : SecondCountableTopology (ComplexPoint P5) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint P5)
    letI : IsManifold I ω (ComplexPoint P5) := inferInstance
    letI : TopologicalSpace L1.TotalSpace := VectorBundleCore.toTopologicalSpace L1
    letI : TopologicalSpace L3.TotalSpace := VectorBundleCore.toTopologicalSpace L3
    letI : L1.IsContMDiff I ω := (algebraicLineBundleCore_isHolomorphic P5 O1).1 5
    letI : L3.IsContMDiff I ω := (algebraicLineBundleCore_isHolomorphic P5 O3).1 5
    let R_P := (sheafCompose (Opens.grothendieckTopology (ComplexPoint P5))
      (forget₂ CommRingCat RingCat)).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 5 → ℂ) (ComplexPoint P5))
    let t1 := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible O1.obj
    let t3 := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible O3.obj
    let S1 : SheafOfModules R_P := holomorphicSectionSheaf 5 (ComplexPoint P5) ℂ t1.I L1
    let S3 : SheafOfModules R_P := holomorphicSectionSheaf 5 (ComplexPoint P5) ℂ t3.I L3
    let incl : ∀ W : Opens (ComplexPoint P5), ContMDiffMap I I W (ComplexPoint P5) ω :=
      fun _ => ⟨Subtype.val, contMDiff_subtypeVal⟩
    letI : ∀ W : Opens (ComplexPoint P5), ContMDiffVectorBundle ω ℂ (⇑(incl W) *ᵖ L1.Fiber) I :=
      fun W => ContMDiffVectorBundle.pullback ℂ L1.Fiber _ (incl W)
    letI : ∀ W : Opens (ComplexPoint P5), ContMDiffVectorBundle ω ℂ (⇑(incl W) *ᵖ L3.Fiber) I :=
      fun W => ContMDiffVectorBundle.pullback ℂ L3.Fiber _ (incl W)
    let eval1 : ∀ W : Opens (ComplexPoint P5), S1.val.obj (op W) → W → ℂ :=
      fun _ s x => TauCeti.holomorphicSectionSheaf.toFun I ℂ L1.Fiber s x
    let eval3 : ∀ W : Opens (ComplexPoint P5), S3.val.obj (op W) → W → ℂ :=
      fun _ s x => TauCeti.holomorphicSectionSheaf.toFun I ℂ L3.Fiber s x
    -- the analytic point map P → X (complex points to Zariski points) and analytification pullback
    let a : TopCat.of (ComplexPoint P5) ⟶ P5.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski P5⟩
    letI : (Opens.map a).IsContinuous
        (Opens.grothendieckTopology P5.left)
        (Opens.grothendieckTopology (ComplexPoint P5)) :=
      Functor.isContinuous_of_coverPreserving
        (compatiblePreserving_opens_map a) (coverPreserving_opens_map a)
    let φ : P5.left.ringCatSheaf ⟶
        ((Opens.map a).sheafPushforwardContinuous RingCat
          (Opens.grothendieckTopology P5.left)
          (Opens.grothendieckTopology (ComplexPoint P5))).obj R_P :=
      pointwiseEvaluationRingSheafMorphism P5 5 a rfl
    letI : (PresheafOfModules.pushforward (F := Opens.map a) φ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward (F := Opens.map a) φ.hom
    letI : (SheafOfModules.pushforward (F := Opens.map a) φ).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward (F := Opens.map a) φ
    let O1_h : SheafOfModules R_P := analytificationOfModule P5 5 O1.obj
    let O3_h : SheafOfModules R_P := analytificationOfModule P5 5 O3.obj
    let η_φ := (SheafOfModules.pullbackPushforwardAdjunction (F := Opens.map a) φ).unit
    -- the standard Zariski chart D₊(x_i) of Proj R, transported to P5, and the analytic chart U_i
    let V : Fin 6 → P5.left.Opens := fun i =>
      e.inv ⁻¹ᵁ Proj.basicOpen A (MvPolynomial.X i)
    let U : Fin 6 → Opens (ComplexPoint P5) := fun i => (Opens.map a).obj (V i)
    -- the canonical algebraic frames on D₊(x_i) induced by x_i and x_i³
    let σ1 : ∀ i : Fin 6, Γ(F1, Proj.basicOpen A (MvPolynomial.X i)) := fun i =>
      Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i)
        ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ i))
        (Proj.basicOpen A (MvPolynomial.X i)) le_rfl
    let σ3 : ∀ i : Fin 6, Γ(F3, Proj.basicOpen A (MvPolynomial.X i)) := fun i =>
      Proj.twistingSheaf.chartGenerator 3 (MvPolynomial.X i)
        ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ i))
        (Proj.basicOpen A (MvPolynomial.X i)) le_rfl
    let τ1 : ∀ i : Fin 6, Γ(O1.obj, V i) := fun i =>
      ((η_e.app F1).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (σ1 i)
    let τ3 : ∀ i : Fin 6, Γ(O3.obj, V i) := fun i =>
      ((η_e.app F3).val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom (σ3 i)
    -- the analytified chart frames on U_i
    let e1_h : ∀ i : Fin 6, O1_h.val.obj (op (U i)) := fun i =>
      ((eqToHom (analytificationOfModule_eq_pullback_pointwiseEvaluation P5 5 O1.obj a rfl).symm).val.app
        (op (U i))).hom (((η_φ.app O1.obj).val.app (op (V i))).hom (τ1 i))
    let e3_h : ∀ i : Fin 6, O3_h.val.obj (op (U i)) := fun i =>
      ((eqToHom (analytificationOfModule_eq_pullback_pointwiseEvaluation P5 5 O3.obj a rfl).symm).val.app
        (op (U i))).hom (((η_φ.app O3.obj).val.app (op (V i))).hom (τ3 i))
    -- the fibre value at z of the x_i-frame of L₁ and the x_i³-frame of L₃
    let c1 : Fin 6 → ComplexPoint P5 → ℂ := fun i z =>
      Point.evaluate (V i ⊓ t1.X (L1.indexAt z))
        (Scheme.Modules.trivializationCoordinate O1.obj (t1.iso (L1.indexAt z))
          (homOfLE inf_le_right)
          (O1.obj.presheaf.map (homOfLE inf_le_left).op (τ1 i))) z
    let c3 : Fin 6 → ComplexPoint P5 → ℂ := fun i z =>
      Point.evaluate (V i ⊓ t3.X (L3.indexAt z))
        (Scheme.Modules.trivializationCoordinate O3.obj (t3.iso (L3.indexAt z))
          (homOfLE inf_le_right)
          (O3.obj.presheaf.map (homOfLE inf_le_left).op (τ3 i))) z

    ∃ (ι1 : O1_h ≅ S1) (ι3 : O3_h ≅ S3),
      ∀ i : Fin 6,
        (∀ x : U i, eval1 (U i) ((ι1.hom.val.app (op (U i))).hom (e1_h i)) x = c1 i x.1) ∧
        (∀ x : U i, eval3 (U i) ((ι3.hom.val.app (op (U i))).hom (e3_h i)) x = c3 i x.1) := by
  classical
  intros locA locP5 locF1 locF3 locO1 locO3 locEtaE locL1 locL3 locI
    locRP locT1 locT3 locS1 locS3 locIncl locEval1 locEval3 locAmap locPhi
    locO1h locO3h locEtaPhi locV locU locSigma1 locSigma3 locTau1 locTau3
    locE1h locE3h locC1 locC3
  have hdata := standard_projective_bundle_data 5
  rcases hdata with ⟨hprojective, _, ha, _hφstd⟩
  let : SmoothOfRelativeDimension 5 locP5.hom := projective_space_smooth_relative_dimension 5
  let : (Opens.map locAmap).IsContinuous
      (Opens.grothendieckTopology locP5.left)
      (Opens.grothendieckTopology (ComplexPoint locP5)) :=
    Functor.isContinuous_of_coverPreserving
      (compatiblePreserving_opens_map locAmap) (coverPreserving_opens_map locAmap)
  let : (PresheafOfModules.pushforward (F := Opens.map locAmap) locPhi.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward (F := Opens.map locAmap) locPhi.hom
  let : (SheafOfModules.pushforward (F := Opens.map locAmap) locPhi).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward (F := Opens.map locAmap) locPhi
  let : T2Space (ComplexPoint locP5) := inferInstance
  let : SecondCountableTopology (ComplexPoint locP5) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint locP5)
  let : IsManifold locI ω (ComplexPoint locP5) := inferInstance
  let : TopologicalSpace locL1.TotalSpace := VectorBundleCore.toTopologicalSpace locL1
  let : TopologicalSpace locL3.TotalSpace := VectorBundleCore.toTopologicalSpace locL3
  let : locL1.IsContMDiff locI ω :=
    (algebraicLineBundleCore_isHolomorphic locP5 locO1).1 5
  let : locL3.IsContMDiff locI ω :=
    (algebraicLineBundleCore_isHolomorphic locP5 locO3).1 5
  have hφ : ∀ (U : locP5.left.Opens) (s : Γ(locP5.left, U)) (z : ComplexPoint locP5)
      (hz : locAmap z ∈ U),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin 5 → ℂ) _ (op ((Opens.map locAmap).obj U))
        (locPhi.hom.app (op U) s) ⟨z, hz⟩ =
          Point.evaluate U s (Point.map (𝟙 locP5) z) := by
    intro U s z hz
    have hz' : Point.underlying z ∈ U := hz
    have happ := pointwiseEvaluationSheafMorphism_apply locP5 5 U s z hz'
    have hmapφ : locPhi = (sheafCompose _ (forget₂ CommRingCat RingCat)).map
        (pointwiseEvaluationSheafMorphism locP5 5) :=
      pointwiseEvaluationRingSheafMorphism_eq_map locP5 5
    rw [hmapφ]
    exact happ
  have hO1eq : locO1h =
      (SheafOfModules.pullback (F := Opens.map locAmap) locPhi).obj locO1.obj :=
    analytificationOfModule_eq_pullback_pointwiseEvaluation locP5 5 locO1.obj locAmap rfl
  have hO3eq : locO3h =
      (SheafOfModules.pullback (F := Opens.map locAmap) locPhi).obj locO3.obj :=
    analytificationOfModule_eq_pullback_pointwiseEvaluation locP5 5 locO3.obj locAmap rfl
  have hPull1 := invertiblePullbackHolomorphicLineBundle locP5 5 hprojective locO1 locAmap ha locPhi hφ
  have hPull3 := invertiblePullbackHolomorphicLineBundle locP5 5 hprojective locO3 locAmap ha locPhi hφ
  obtain ⟨hT2_1, hE_1, ⟨iso1, hprop1, _⟩⟩ := hPull1.2
  obtain ⟨hT2_3, hE_3, ⟨iso3, hprop3, _⟩⟩ := hPull3.2
  let : T2Space (ComplexPoint locP5) := hT2_1
  let : ContMDiffVectorBundle ω ℂ locL1.Fiber locI := hE_1
  let iso1' : locO1h ≅ locS1 := eqToIso hO1eq ≪≫ iso1
  let : T2Space (ComplexPoint locP5) := hT2_3
  let : ContMDiffVectorBundle ω ℂ locL3.Fiber locI := hE_3
  let iso3' : locO3h ≅ locS3 := eqToIso hO3eq ≪≫ iso3
  refine ⟨iso1', iso3', ?_⟩
  intro i
  constructor
  · intro x
    let j := locL1.indexAt x.1
    have hxV : (ConcreteCategory.hom locAmap) x.1 ∈ locV i := by
      have hx : x.1 ∈ ((Opens.map locAmap).obj (locV i) : Set (ComplexPoint locP5)) := x.2
      change (ConcreteCategory.hom locAmap) x.1 ∈ locV i at hx
      exact hx
    have hxChart : (ConcreteCategory.hom locAmap) x.1 ∈ locT1.X j := by
      have h : x.1 ∈ locL1.baseSet j := by
        simp [j]
      simp only [locL1, generalAnalyticLineBundle_eq] at h
      change x.1 ∈ Point.overOpen (locT1.X j) at h
      simpa [Point.overOpen, locAmap] using h
    have hxW : (ConcreteCategory.hom locAmap) x.1 ∈ locV i ⊓ locT1.X j := ⟨hxV, hxChart⟩
    let W := locV i ⊓ locT1.X j
    let hAlg : W ⟶ locV i := homOfLE inf_le_left
    let U' := (Opens.map locAmap).obj W
    let hAnal : U' ⟶ locU i := (Opens.map locAmap).map hAlg
    let θ := locEtaPhi.app locO1.obj ≫
      (SheafOfModules.pushforward (F := Opens.map locAmap) locPhi).map iso1.hom
    let sA := (θ.val.app (op W)).hom
      ((locO1.obj.presheaf.map hAlg.op).hom (locTau1 i))
    let x' : U' := ⟨x.1, by change (ConcreteCategory.hom locAmap) x.1 ∈ W; exact hxW⟩
    have hread := hprop1.1 j W inf_le_right
      (locO1.obj.presheaf.map hAlg.op (locTau1 i)) x.1 hxW
    have htriv :
        (locL1.localTriv j ⟨x.1,
          TauCeti.holomorphicSectionSheaf.toFun locI ℂ locL1.Fiber sA x'⟩).2 =
          TauCeti.holomorphicSectionSheaf.toFun locI ℂ locL1.Fiber sA x' := by
      rw [locL1.localTriv_apply]
      exact locL1.coordChange_self j x.1 (locL1.mem_baseSet_at x.1) _
    rw [htriv, show Point.map (𝟙 locP5) x.1 = x.1 from rfl] at hread
    have hnat := PresheafOfModules.naturality_apply θ.val hAlg.op (locTau1 i)
    change TauCeti.holomorphicSectionSheaf.toFun locI ℂ locL1.Fiber
      ((θ.val.app (op W)).hom
        ((((𝟭 (SheafOfModules locP5.left.ringCatSheaf)).obj locO1.obj).val.map hAlg.op).hom
          (locTau1 i))) x' = _ at hread
    rw [hnat] at hread
    change TauCeti.holomorphicSectionSheaf.toFun locI ℂ locL1.Fiber
      ((TauCeti.holomorphicSectionSheaf locI ℂ locL1.Fiber).obj.map hAnal.op
        ((iso1.hom.val.app (op (locU i))).hom
          (((locEtaPhi.app locO1.obj).val.app (op (locV i))).hom (locTau1 i)))) x' = _ at hread
    have hmap := TauCeti.holomorphicSectionSheaf.map_apply
      (I := locI) (F := ℂ) (V := locL1.Fiber) hAnal.op
      ((iso1.hom.val.app (op (locU i))).hom
        (((locEtaPhi.app locO1.obj).val.app (op (locV i))).hom (locTau1 i))) x'
    rw [hmap] at hread
    have hxinc : Opens.inclusion (leOfHom hAnal) x' = x := by
      apply Subtype.ext
      rfl
    rw [hxinc] at hread
    have hxval : (x' : ComplexPoint locP5) = (x : ComplexPoint locP5) := rfl
    rw [hxval] at hread
    have hcomp :
        (iso1'.hom.val.app (op (locU i))).hom (locE1h i) =
          (iso1.hom.val.app (op (locU i))).hom
            (((locEtaPhi.app locO1.obj).val.app (op (locV i))).hom (locTau1 i)) := by
      dsimp only [iso1', locE1h]
      have hcancel :
          (eqToHom hO1eq.symm ≫ eqToHom hO1eq :
            (SheafOfModules.pullback (F := Opens.map locAmap) locPhi).obj locO1.obj ⟶ _) = 𝟙 _ :=
        eqToHom_trans _ _
      have h1 := congrArg (fun f : _ ⟶ _ => (f.val.app (op (locU i))).hom
        (((locEtaPhi.app locO1.obj).val.app (op (locV i))).hom (locTau1 i))) hcancel
      exact congrArg (fun z => (iso1.hom.val.app (op (locU i))).hom z) h1
    rw [hcomp]
    exact hread
  · intro x
    let j3 := locL3.indexAt x.1
    have hxV3 : (ConcreteCategory.hom locAmap) x.1 ∈ locV i := by
      have hx : x.1 ∈ ((Opens.map locAmap).obj (locV i) : Set (ComplexPoint locP5)) := x.2
      change (ConcreteCategory.hom locAmap) x.1 ∈ locV i at hx
      exact hx
    have hxChart3 : (ConcreteCategory.hom locAmap) x.1 ∈ locT3.X j3 := by
      have h : x.1 ∈ locL3.baseSet j3 := by
        simp [j3]
      simp only [locL3, generalAnalyticLineBundle_eq] at h
      change x.1 ∈ Point.overOpen (locT3.X j3) at h
      simpa [Point.overOpen, locAmap] using h
    have hxW3 : (ConcreteCategory.hom locAmap) x.1 ∈ locV i ⊓ locT3.X j3 :=
      ⟨hxV3, hxChart3⟩
    let W3 := locV i ⊓ locT3.X j3
    let hAlg3 : W3 ⟶ locV i := homOfLE inf_le_left
    let U'3 := (Opens.map locAmap).obj W3
    let hAnal3 : U'3 ⟶ locU i := (Opens.map locAmap).map hAlg3
    let θ3 := locEtaPhi.app locO3.obj ≫
      (SheafOfModules.pushforward (F := Opens.map locAmap) locPhi).map iso3.hom
    let sA3 := (θ3.val.app (op W3)).hom
      ((locO3.obj.presheaf.map hAlg3.op).hom (locTau3 i))
    let x'3 : U'3 := ⟨x.1, by change (ConcreteCategory.hom locAmap) x.1 ∈ W3; exact hxW3⟩
    have hread3 := hprop3.1 j3 W3 inf_le_right
      (locO3.obj.presheaf.map hAlg3.op (locTau3 i)) x.1 hxW3
    have htriv3 :
        (locL3.localTriv j3 ⟨x.1,
          TauCeti.holomorphicSectionSheaf.toFun locI ℂ locL3.Fiber sA3 x'3⟩).2 =
          TauCeti.holomorphicSectionSheaf.toFun locI ℂ locL3.Fiber sA3 x'3 := by
      rw [locL3.localTriv_apply]
      exact locL3.coordChange_self j3 x.1 (locL3.mem_baseSet_at x.1) _
    rw [htriv3, show Point.map (𝟙 locP5) x.1 = x.1 from rfl] at hread3
    have hnat3 := PresheafOfModules.naturality_apply θ3.val hAlg3.op (locTau3 i)
    change TauCeti.holomorphicSectionSheaf.toFun locI ℂ locL3.Fiber
      ((θ3.val.app (op W3)).hom
        ((((𝟭 (SheafOfModules locP5.left.ringCatSheaf)).obj locO3.obj).val.map hAlg3.op).hom
          (locTau3 i))) x'3 = _ at hread3
    rw [hnat3] at hread3
    change TauCeti.holomorphicSectionSheaf.toFun locI ℂ locL3.Fiber
      ((TauCeti.holomorphicSectionSheaf locI ℂ locL3.Fiber).obj.map hAnal3.op
        ((iso3.hom.val.app (op (locU i))).hom
          (((locEtaPhi.app locO3.obj).val.app (op (locV i))).hom (locTau3 i)))) x'3 = _ at hread3
    have hmap3 := TauCeti.holomorphicSectionSheaf.map_apply
      (I := locI) (F := ℂ) (V := locL3.Fiber) hAnal3.op
      ((iso3.hom.val.app (op (locU i))).hom
        (((locEtaPhi.app locO3.obj).val.app (op (locV i))).hom (locTau3 i))) x'3
    rw [hmap3] at hread3
    have hxinc3 : Opens.inclusion (leOfHom hAnal3) x'3 = x := by
      apply Subtype.ext
      rfl
    rw [hxinc3] at hread3
    have hxval3 : (x'3 : ComplexPoint locP5) = (x : ComplexPoint locP5) := rfl
    rw [hxval3] at hread3
    have hcomp3 :
        (iso3'.hom.val.app (op (locU i))).hom (locE3h i) =
          (iso3.hom.val.app (op (locU i))).hom
            (((locEtaPhi.app locO3.obj).val.app (op (locV i))).hom (locTau3 i)) := by
      dsimp only [iso3', locE3h]
      have hcancel :
          (eqToHom hO3eq.symm ≫ eqToHom hO3eq :
            (SheafOfModules.pullback (F := Opens.map locAmap) locPhi).obj locO3.obj ⟶ _) = 𝟙 _ :=
        eqToHom_trans _ _
      have h1 := congrArg (fun f : _ ⟶ _ => (f.val.app (op (locU i))).hom
        (((locEtaPhi.app locO3.obj).val.app (op (locV i))).hom (locTau3 i))) hcancel
      exact congrArg (fun z => (iso3.hom.val.app (op (locU i))).hom z) h1
    rw [hcomp3]
    exact hread3

end HodgeAtoms
