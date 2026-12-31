module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism.transition_class_injective.analytic_bundle_iso_to_pullback_sheaf_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism.transition_class_injective.pullback_sheaf_iso_to_algebraic_iso
import Mathlib.AlgebraicGeometry.Modules.Presheaf
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Category.TopCat.Opens

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens
open scoped Manifold ContDiff

public section

namespace HodgeAtoms

/-- Serre's GAGA comparison for Hom-sheaves, in rank one, on a smooth projective complex
scheme: a holomorphic isomorphism between the analytifications of two algebraic invertible
sheaves is induced by an isomorphism of the invertible sheaves as algebraic O_Y-modules.
Serre, Géométrie algébrique et géométrie analytique (1956), § 4, no. 20, Théorème 3. -/
@[blueprint "invertible_sheaf_iso_of_analytic_bundle_iso"]
theorem invertibleSheaf_iso_of_analyticBundleIso
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [IsProjective Y.hom] [SmoothOfRelativeDimension d Y.hom]
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    letI : (generalAnalyticLineBundle Y L).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y L).1 d
    letI : (generalAnalyticLineBundle Y M).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y M).1 d
    (φ : ∀ x : ComplexPoint Y,
        (generalAnalyticLineBundle Y L).Fiber x ≃L[ℂ] (generalAnalyticLineBundle Y M).Fiber x) →
    ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
        (fun p : Bundle.TotalSpace ℂ (generalAnalyticLineBundle Y L).Fiber =>
          Bundle.TotalSpace.mk' ℂ p.1 (φ p.1 p.2)) →
    Nonempty (L.obj ≅ M.obj) := by
  intro φ hφ
  classical
  let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
  letI hSite : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y)) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map a
    · exact coverPreserving_opens_map a
  have ha : ∀ z, a z = Point.underlying (Point.map (𝟙 Y) z) := by
    intro z
    simp [a, Point.map_id]
  let O := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
  obtain ⟨φ_eval, hφ_eval⟩ := exists_pointwiseEvaluationSheafMorphism Y d
  let φ_ring : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint Y))).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj O) :=
    (sheafCompose (Opens.grothendieckTopology Y.left)
      (forget₂ CommRingCat RingCat)).map φ_eval
  have hφ_ring : ∀ (U : Y.left.Opens) (s : Γ(Y.left, U))
      (z : ComplexPoint Y) (hz : a z ∈ U),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _ (op ((Opens.map a).obj U))
        (φ_ring.hom.app (op U) s) ⟨z, hz⟩ = Point.evaluate U s (Point.map (𝟙 Y) z) := by
    intro U s z hz
    change TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _
      (op ((Opens.map a).obj U)) (φ_eval.hom.app (op U) s) ⟨z, hz⟩ =
        Point.evaluate U s (Point.map (𝟙 Y) z)
    exact hφ_eval U s z hz
  letI : (PresheafOfModules.pushforward φ_ring.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  letI : (SheafOfModules.pushforward φ_ring).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ_ring
  have hanalytic := analyticBundleIso_to_pullbackSheafIso
    Y d L M a ha φ_ring hφ_ring φ hφ
  exact pullbackSheafIso_to_algebraicIso Y d L M a ha φ_ring hφ_ring hanalytic

end HodgeAtoms
