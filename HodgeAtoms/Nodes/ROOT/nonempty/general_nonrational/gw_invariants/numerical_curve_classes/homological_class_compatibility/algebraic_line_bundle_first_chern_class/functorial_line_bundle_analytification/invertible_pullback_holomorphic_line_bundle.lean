module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.pullback_locally_free_rank_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.evaluated_bundle_section_sheaf_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.evaluated_bundle_section_sheaf_identification_public.projectiveComplexPointSecondCountable
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For a smooth connected projective complex variety, the sheaf-module pullback of an
algebraic invertible sheaf along the pointwise evaluation morphism is locally free of rank one.
It is canonically identified with the holomorphic section sheaf of the bundle glued from the
evaluated algebraic transition functions; the identification is unique and agrees with
evaluation in every algebraic local frame. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle"]
theorem invertiblePullbackHolomorphicLineBundle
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
        (φ.hom.app (op U) s) ⟨z, hz⟩ =
          Point.evaluate U s (Point.map (𝟙 Y) z)) :
    letI : AlgebraicGeometry.IsIntegral Y.left := hprojective.1
    letI : IsProjective Y.hom := hprojective.2
    letI : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward φ).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward φ
    Nonempty (TauCeti.SheafOfModules.IsInvertible
        ((SheafOfModules.pullback φ).obj N.obj)) ∧
      ∃ hT2 : T2Space (ComplexPoint Y),
      ∃ hE : ContMDiffVectorBundle ω ℂ
          (generalAnalyticLineBundle Y N).Fiber 𝓘(ℂ, Fin d → ℂ),
        ∃! e : (SheafOfModules.pullback φ).obj N.obj ≅
          @holomorphicSectionSheaf d (ComplexPoint Y) inferInstance inferInstance
            inferInstance hT2 (projectiveComplexPointSecondCountable Y hprojective)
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
  letI : AlgebraicGeometry.IsIntegral Y.left := hprojective.1
  letI : IsProjective Y.hom := hprojective.2
  letI : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  letI : (SheafOfModules.pushforward φ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ
  refine ⟨?_, evaluatedBundleSectionSheafIdentification Y d hprojective N a ha φ hφ⟩
  let O := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
  let φ_comm : Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat a).obj O :=
    (sheafCompose _ (forget₂ CommRingCat RingCat)).preimage φ
  have hφ_comm : (sheafCompose _ (forget₂ CommRingCat RingCat)).map φ_comm = φ :=
    Functor.map_preimage _ _
  refine ⟨?_⟩
  simpa only [hφ_comm] using
    pullback_invertible_of_sheaf_morphism Y (ComplexPoint Y) a O φ_comm N.obj
      (inferInstance : TauCeti.SheafOfModules.IsInvertible N.obj)

end HodgeAtoms
