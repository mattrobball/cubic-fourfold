module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_metric.immersion_pullback_kahler_metric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.projective_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
public import HodgeAtoms.Nodes.«def».projective_variety
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti
open scoped Manifold ContDiff TauCeti.ComplexManifold LinearAlgebra.Projectivization

namespace HodgeAtoms

/-- The complex points of a smooth connected projective complex variety of dimension at least two
carry a Kähler metric. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_cohomology.complex_points_kahler"]
theorem complexPoint_nonempty_kahlerMetric
    (Y : Over (Spec (CommRingCat.of ℂ))) (N : ℕ) (hN : 2 ≤ N)
    (hY : «def.projective_variety» Y.left Y.hom)
    [ConnectedSpace Y.left] [SmoothOfRelativeDimension N Y.hom] :
    letI : AlgebraicGeometry.IsIntegral Y.left := hY.1
    letI : IsProjective Y.hom := hY.2
    ∃ σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin N → ℂ) (ComplexPoint Y),
      σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
        (ComplexPoint Y)) := by
  have : AlgebraicGeometry.IsIntegral Y.left := hY.1
  have : IsProjective Y.hom := hY.2
  have : IsGrothendieckProjective (Y.left ↘ Spec (.of ℂ)) :=
    projectiveToGrothendieckProjective Y.hom
  obtain ⟨H, hH⟩ := projectiveHasAmpleInvertibleSheaf ℂ Y.left
  obtain ⟨n, f, _, _, _, _, _, _, hDiff, hImm⟩ :=
    ampleClassProjectiveImmersion Y N hN hY H hH
  exact immersionPullbackKahlerMetric (E := Fin N → ℂ) (ComplexPoint Y) n f hDiff hImm

end HodgeAtoms
