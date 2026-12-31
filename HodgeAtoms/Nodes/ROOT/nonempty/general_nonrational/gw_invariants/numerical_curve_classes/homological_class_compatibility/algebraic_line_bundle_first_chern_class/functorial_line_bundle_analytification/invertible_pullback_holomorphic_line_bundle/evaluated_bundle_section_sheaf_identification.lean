module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.evaluated_bundle_section_sheaf_identification_public.projectiveComplexPointSecondCountable

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms


set_option maxHeartbeats 4000000 in
/-- For a smooth connected projective complex variety and an algebraic invertible sheaf,
the existing evaluated-transition bundle is holomorphic, and the pullback sheaf is uniquely
identified with its holomorphic section sheaf by evaluation in each algebraic local frame. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.evaluated_bundle_section_sheaf_identification"]
theorem evaluatedBundleSectionSheafIdentification
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (hprojective : «def.projective_variety» Y.left Y.hom)
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (ha : ∀ z, a z = Point.underlying (Point.map (𝟙 Y) z))
    [hSite : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y))]
    (φ : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint Y))).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))))
    (hφ : ∀ (U : Y.left.Opens) (s : Γ(Y.left, U))
      (z : ComplexPoint Y) (hz : a z ∈ U),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _ (op ((Opens.map a).obj U))
        (φ.hom.app (op U) s) ⟨z, hz⟩ = Point.evaluate U s (Point.map (𝟙 Y) z))
    :
    letI : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward φ).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward φ
    ∃ hT2 : T2Space (ComplexPoint Y),
    ∃ hE : ContMDiffVectorBundle ω ℂ
        (generalAnalyticLineBundle Y N).Fiber 𝓘(ℂ, Fin d → ℂ),
      ∃! e : (SheafOfModules.pullback φ).obj N.obj ≅
        @holomorphicSectionSheaf d (ComplexPoint Y) inferInstance inferInstance
          inferInstance hT2
          (projectiveComplexPointSecondCountable Y hprojective)
          ℂ inferInstance inferInstance inferInstance
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).I
          (generalAnalyticLineBundle Y N) hE,
      (@readsEvaluatedSectionCoefficient Y Y (𝟙 Y) d _ N.obj a hSite φ
        inferInstance inferInstance hT2 (projectiveComplexPointSecondCountable Y hprojective)
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj)
        (generalAnalyticLineBundle Y N) hE e ∧
    ∀ (t : TauCeti.SheafOfModules.LocalTrivializations N.obj),
      ∃ g : ∀ i j : t.I, Γ(Y.left, t.X i ⊓ t.X j)ˣ,
        ∃ hg : ∀ i j,
          N.obj.presheaf.map (infLELeft (t.X i) (t.X j)).op
              (Scheme.Modules.trivializationGenerator N.obj (t.iso i)) =
            (g i j : Γ(Y.left, t.X i ⊓ t.X j)) •
              N.obj.presheaf.map (infLERight (t.X i) (t.X j)).op
                (Scheme.Modules.trivializationGenerator N.obj (t.iso j)),
          ∃ Z : VectorBundleCore ℂ (ComplexPoint Y) ℂ t.I,
            ∃ hbase : ∀ i, Z.baseSet i =
              (Point.map (𝟙 Y)) ⁻¹' Point.overOpen (t.X i),
            ∃ hcoord : ∀ i j z, Z.coordChange i j z =
              Point.evaluate (t.X i ⊓ t.X j) (g i j) (Point.map (𝟙 Y) z) •
                ContinuousLinearMap.id ℂ ℂ,
              ∃ hZ : ContMDiffVectorBundle ω ℂ Z.Fiber 𝓘(ℂ, Fin d → ℂ),
                ∃! e : (SheafOfModules.pullback φ).obj N.obj ≅
                    @holomorphicSectionSheaf d (ComplexPoint Y) inferInstance inferInstance
                      inferInstance hT2
                      (projectiveComplexPointSecondCountable Y hprojective)
                      ℂ inferInstance inferInstance inferInstance t.I Z hZ,
                  @readsEvaluatedSectionCoefficient Y Y (𝟙 Y) d _ N.obj a hSite φ
                    inferInstance inferInstance hT2
                    (projectiveComplexPointSecondCountable Y hprojective) t Z hZ e) := by
  classical
  let _ : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let _ : (SheafOfModules.pushforward φ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ
  have hT2 : T2Space (ComplexPoint Y) := by
    have : IsProjective Y.hom := hprojective.2
    exact AlgebraicGeometry.IsProjective.complexPoint_t2Space (X := Y)
  let _ : T2Space (ComplexPoint Y) := hT2
  let _ : SecondCountableTopology (ComplexPoint Y) :=
    projectiveComplexPointSecondCountable Y hprojective
  let t0 := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj
  let g0 : ∀ i j : t0.I, Γ(Y.left, t0.X i ⊓ t0.X j)ˣ := fun i j =>
    (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul N.obj
      (t0.iso i) (t0.iso j) (infLELeft (t0.X i) (t0.X j))
        (infLERight (t0.X i) (t0.X j))).exists.choose
  have hg0 : ∀ i j,
      N.obj.presheaf.map (infLELeft (t0.X i) (t0.X j)).op
          (Scheme.Modules.trivializationGenerator N.obj (t0.iso i)) =
        (g0 i j : Γ(Y.left, t0.X i ⊓ t0.X j)) •
          N.obj.presheaf.map (infLERight (t0.X i) (t0.X j)).op
            (Scheme.Modules.trivializationGenerator N.obj (t0.iso j)) :=
    fun i j =>
      (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul N.obj
        (t0.iso i) (t0.iso j) (infLELeft (t0.X i) (t0.X j))
          (infLERight (t0.X i) (t0.X j))).exists.choose_spec
  have hmdiff0 : (generalAnalyticLineBundle Y N).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := by
    apply generalAnalyticLineBundle_holomorphic_gluing Y d t0.I t0.X
      (fun i j => (g0 i j : Γ(Y.left, t0.X i ⊓ t0.X j))) (generalAnalyticLineBundle Y N)
    · intro i
      rw [generalAnalyticLineBundle_eq]
      rfl
    · intro i j z
      rw [generalAnalyticLineBundle_eq]
      rfl
  let _ : (generalAnalyticLineBundle Y N).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := hmdiff0
  have hE : ContMDiffVectorBundle ω ℂ (generalAnalyticLineBundle Y N).Fiber
      𝓘(ℂ, Fin d → ℂ) := inferInstance
  have hbase0 : ∀ i, (generalAnalyticLineBundle Y N).baseSet i =
      (Point.map (𝟙 Y)) ⁻¹' Point.overOpen (t0.X i) := by
    intro i
    ext z
    rw [Set.mem_preimage, Point.map_id, generalAnalyticLineBundle_eq]
    exact Iff.rfl
  have hcoord0 : ∀ i j z, (generalAnalyticLineBundle Y N).coordChange i j z =
      Point.evaluate (t0.X i ⊓ t0.X j) (g0 i j) (Point.map (𝟙 Y) z) •
        ContinuousLinearMap.id ℂ ℂ := by
    intro i j z
    rw [Point.map_id, generalAnalyticLineBundle_eq]
    rfl
  obtain ⟨e0, he0, hu0⟩ := generalAnalyticLineBundle_coefficient_identification
    Y Y (𝟙 Y) d N.obj t0 g0 hg0 a ha φ hφ (generalAnalyticLineBundle Y N) hbase0 hcoord0
  refine ⟨hT2, hE, e0, ⟨⟨he0, ?_⟩, fun y hy => hu0 y hy.1⟩⟩
  intro t
  let g : ∀ i j : t.I, Γ(Y.left, t.X i ⊓ t.X j)ˣ := fun i j =>
    (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul N.obj
      (t.iso i) (t.iso j) (infLELeft (t.X i) (t.X j))
        (infLERight (t.X i) (t.X j))).exists.choose
  have hg : ∀ i j,
      N.obj.presheaf.map (infLELeft (t.X i) (t.X j)).op
          (Scheme.Modules.trivializationGenerator N.obj (t.iso i)) =
        (g i j : Γ(Y.left, t.X i ⊓ t.X j)) •
          N.obj.presheaf.map (infLERight (t.X i) (t.X j)).op
            (Scheme.Modules.trivializationGenerator N.obj (t.iso j)) :=
    fun i j =>
      (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul N.obj
        (t.iso i) (t.iso j) (infLELeft (t.X i) (t.X j))
          (infLERight (t.X i) (t.X j))).exists.choose_spec
  let Z := topologicalLineBundleOnPoints Y N.obj t
  have hmdiff : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := by
    apply generalAnalyticLineBundle_holomorphic_gluing Y d t.I t.X
      (fun i j => (g i j : Γ(Y.left, t.X i ⊓ t.X j))) Z
    · intro i
      rfl
    · intro i j z
      rfl
  let _ : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := hmdiff
  have hbase : ∀ i, Z.baseSet i =
      (Point.map (𝟙 Y)) ⁻¹' Point.overOpen (t.X i) := by
    intro i
    ext z
    rw [Set.mem_preimage, Point.map_id]
    exact Iff.rfl
  have hcoord : ∀ i j z, Z.coordChange i j z =
      Point.evaluate (t.X i ⊓ t.X j) (g i j) (Point.map (𝟙 Y) z) •
        ContinuousLinearMap.id ℂ ℂ := by
    intro i j z
    rw [Point.map_id]
    rfl
  have hZ : ContMDiffVectorBundle ω ℂ Z.Fiber 𝓘(ℂ, Fin d → ℂ) := inferInstance
  exact ⟨g, hg, Z, hbase, hcoord, hZ,
    generalAnalyticLineBundle_coefficient_identification
      Y Y (𝟙 Y) d N.obj t g hg a ha φ hφ Z hbase hcoord⟩

end HodgeAtoms
