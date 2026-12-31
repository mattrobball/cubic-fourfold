module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map.api
import StacksFrontier.LinearAlgebra.ExteriorPower.DerivedSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_neg_euler
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.fiber_equivalences_from_compatible_frames
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.coordinate_cover_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map_projectivization_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class_helpers
import TauCeti.Geometry.Manifold.Instances.Projectivization
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.holomorphicity_of_frame_preserving_equivalences
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.naturality
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.c1_euler_pullback_part1
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.c1_euler_pullback_part2

public section

open AlgebraicGeometry AlgebraicTopology Bundle CategoryTheory MonoidalCategory TauCeti
open scoped ContDiff Manifold

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- Pulling the exponential-sequence class of the Serre twist back to the projectivization
gives the negative of the rationalized Tau Ceti Euler class of its standard twist. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.c1_euler_pullback"]
theorem projectiveHyperplaneChernEulerPullback (n : ℕ) :
    let A (d : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) (ULift ℤ)
    let Y (d : ℕ) : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ)))
    letI (d : ℕ) : SmoothOfRelativeDimension d (Y d).hom :=
      projective_space_smooth_relative_dimension d
    let P (d : ℕ) : Type := ComplexPoint (Y d)
    let T (d : ℕ) : TopCat := TopCat.of (P d)
    letI (d : ℕ) : SecondCountableTopology (P d) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) (P d)
    let projMap (d : ℕ) : (Y d).left ⟶ Proj (A d) :=
      Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj (A d)))
    letI (d : ℕ) : TauCeti.SheafOfModules.IsInvertible (R := (Proj (A d)).ringCatSheaf)
        (Proj.twistingSheaf (A d) 1) :=
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (fun i : Fin (d + 1) => MvPolynomial.X i)
        (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
          (MvPolynomial.isHomogeneous_X (R := ULift ℤ) i))
        (ComplexProjectiveSpace.iSup_coordinateBasicOpen_eq_top d) 1
    let N (d : ℕ) : TauCeti.AlgebraicGeometry.InvertibleSheaf (Y d).left :=
      ⟨(Scheme.Modules.pullback (projMap d)).obj (Proj.twistingSheaf (A d) 1),
        TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
          (projMap d) (Proj.twistingSheaf (A d) 1)⟩
    let L (d : ℕ) := generalAnalyticLineBundle (Y d) (N d)
    letI (d : ℕ) : (L d).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic (Y d) (N d)).1 d
    let R : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
    let H (d k : ℕ) := (T d).singularCohomology R ℚ R k
    let h : H (n + 1) 2 :=
      (integralCoefficientMap (T (n + 1)) 2).hom
        ((cochainModelComparison ℤ (T (n + 1)) 2).hom
          (sheafSingularComparisonWithChernClass (n + 1) (P (n + 1)) (L (n + 1)).Fiber).2)
    let CP (d : ℕ) := Projectivization ℂ (Fin (d + 1) → ℂ)
    let pToCP (d : ℕ) : TopCat.of (CP d) ⟶ T d :=
      TopCat.ofHom
        ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := d),
          ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := d)⟩
    let V := Projectivization.twistCore (𝕜 := ℂ) (n := n + 1) 1
    letI : ∀ x : CP (n + 1), TopologicalSpace (V.Fiber x) :=
      fun x => VectorBundleCore.topologicalSpaceFiber V x
    letI : ∀ x : CP (n + 1), AddCommGroup (V.Fiber x) :=
      fun x => VectorBundleCore.addCommGroupFiber V x
    letI : ∀ x : CP (n + 1), Module ℂ (V.Fiber x) :=
      fun x => VectorBundleCore.moduleFiber V x
    letI : ∀ x : CP (n + 1), Module ℝ (V.Fiber x) :=
      fun x => Module.compHom (V.Fiber x) (algebraMap ℝ ℂ)
    letI : FiberBundle ℂ V.Fiber := VectorBundleCore.fiberBundle V
    letI : VectorBundle ℂ ℂ V.Fiber := VectorBundleCore.vectorBundle V
    (TopCat.singularCohomologyMap (R := R) (k := ℚ) (M := R) (pToCP (n + 1)) 2).hom h =
      -(((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℚ (TopCat.of (CP (n + 1)))).1).hom
        ((singularCoefficientChange (Int.castRingHom ℚ)
          (TopCat.of (CP (n + 1)))).1.2 2
          (complexEulerClass ℂ V.Fiber (r := 0) (Module.finrank_self ℂ)))) := by
  intro A Y P T projMap N L R _ h CP pToCP V
  exact (c1EulerPullbackPart1 n).trans (c1EulerPullbackPart2 n)

end HodgeAtoms
