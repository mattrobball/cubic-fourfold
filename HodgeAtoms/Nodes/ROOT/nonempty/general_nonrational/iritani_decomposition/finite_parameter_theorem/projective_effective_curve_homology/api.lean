module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology

public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
public import Mathlib.Topology.ContinuousMap.Star

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The effective integral curve monoid is the additive closure of the
complex-oriented projective curve images. -/
theorem projectiveEffectiveCurveHomology_def (Y : Over (Spec (CommRingCat.of ℂ))) :
    projectiveEffectiveCurveHomology Y = AddSubmonoid.closure {β | IsOrientedProjectiveCurveImage Y β} := by
  rfl

/-- Every morphism of complex schemes carries effective projective curve classes
to effective projective curve classes. -/
theorem projectiveEffectiveCurveHomology_le_comap {X Y : Over (Spec (CommRingCat.of ℂ))}
    (f : X ⟶ Y) :
    projectiveEffectiveCurveHomology X ≤ (projectiveEffectiveCurveHomology Y).comap
      (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))) := by
  rw [projectiveEffectiveCurveHomology_def X, AddSubmonoid.closure_le]
  intro β hβ
  change IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f)) β ∈
    projectiveEffectiveCurveHomology Y
  rw [projectiveEffectiveCurveHomology_def Y]
  apply AddSubmonoid.subset_closure
  change IsOrientedProjectiveCurveImage Y _
  change IsOrientedProjectiveCurveImage X β at hβ
  unfold IsOrientedProjectiveCurveImage at hβ ⊢
  obtain ⟨C, hConnected, hSmooth, hProjective, g, c, hOrientation, hImage⟩ := hβ
  refine ⟨C, hConnected, hSmooth, hProjective, g ≫ f, c, hOrientation, ?_⟩
  have hcomp : TopCat.ofHom (Point.continuousMap (g ≫ f)) =
      TopCat.ofHom (Point.continuousMap g) ≫ TopCat.ofHom (Point.continuousMap f) := by
    ext1
    rfl
  apply (IntegralKronecker.homologyComparison _ 2).injective
  rw [hImage, IntegralKronecker.homologyComparison_naturality,
    IntegralKronecker.homologyComparison_naturality,
    IntegralKronecker.homologyComparison_naturality, hcomp, homologyMap_comp,
    LinearMap.comp_apply]

/-- The image homology class of a complex-oriented smooth connected projective
curve is an oriented projective curve image. -/
theorem isOrientedProjectiveCurveImage_mk
    (Y C : Over (Spec (CommRingCat.of ℂ))) (connected : ConnectedSpace C.left)
    (smooth : SmoothOfRelativeDimension 1 C.hom) (projective : IsProjective C.hom)
    (f : C ⟶ Y) (c : Homology ℤ (TopCat.of (ComplexPoint C)) 2)
    (hc : ∀ (x : ComplexPoint C) (φ : OpenPartialHomeomorph (ComplexPoint C) (Fin 1 → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C) →
      ∀ hx : x ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c =
          chartLocalClass 1 φ x hx) :
    IsOrientedProjectiveCurveImage Y
      (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
        ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c)) :=
  ⟨C, connected, smooth, projective, f, c, hc, rfl⟩

/-- An oriented projective curve image class is effective integral homology. -/
theorem isOrientedProjectiveCurveImage_mem {Y : Over (Spec (CommRingCat.of ℂ))}
    {β : IntegralSingularHomology 2 (ComplexPoint Y)}
    (hβ : IsOrientedProjectiveCurveImage Y β) :
    β ∈ projectiveEffectiveCurveHomology Y := by
  rw [projectiveEffectiveCurveHomology_def]
  exact AddSubmonoid.subset_closure hβ

/-- An integral homology class of `Y` is an oriented projective curve image
exactly when it is the image class of a complex-oriented smooth connected
projective curve mapping to `Y`. -/
theorem isOrientedProjectiveCurveImage_iff {Y : Over (Spec (CommRingCat.of ℂ))}
    {β : IntegralSingularHomology 2 (ComplexPoint Y)} :
    IsOrientedProjectiveCurveImage Y β ↔
    ∃ (C : Over (Spec (CommRingCat.of ℂ))) (connected : ConnectedSpace C.left)
      (smooth : SmoothOfRelativeDimension 1 C.hom)
      (projective : IsProjective C.hom)
      (f : C ⟶ Y) (c : Homology ℤ (TopCat.of (ComplexPoint C)) 2),
      (∀ (x : ComplexPoint C) (φ : OpenPartialHomeomorph (ComplexPoint C) (Fin 1 → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C) →
        ∀ hx : x ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c =
            chartLocalClass 1 φ x hx) ∧
      β = IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
        ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c) := by
  unfold IsOrientedProjectiveCurveImage
  constructor
  · rintro ⟨C, hConnected, hSmooth, hProjective, f, c, hc, hβ⟩
    exact ⟨C, hConnected, hSmooth, hProjective, f, c, hc, hβ⟩
  · rintro ⟨C, hConnected, hSmooth, hProjective, f, c, hc, hβ⟩
    exact ⟨C, hConnected, hSmooth, hProjective, f, c, hc, hβ⟩

end HodgeAtoms
