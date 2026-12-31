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

public section

open AlgebraicGeometry AlgebraicTopology Bundle CategoryTheory MonoidalCategory TauCeti
open scoped ContDiff Manifold

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- First half of the Chern-Euler pullback: the rational pullback of the exponential class
is the integral coefficient map applied to the plain pullback of the negated ULift-transported
first Chern class of the analytic twist. -/
theorem c1EulerPullbackPart1 (n : ℕ) :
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
    (TopCat.singularCohomologyMap (R := R) (k := ℚ) (M := R) (pToCP (n + 1)) 2).hom h =
      (integralCoefficientMap (TopCat.of (CP (n + 1))) 2).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
            (M := ModuleCat.of ℤ ℤ) (pToCP (n + 1)) 2).hom
          (-(((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
              (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso ℤ (T (n + 1))).1).hom
            (TauCeti.firstChernClass ℂ (L (n + 1)).Fiber)))) := by
  intro A Y P T projMap N L R _ h CP pToCP
  let d : ℕ := n + 1
  haveI : SmoothOfRelativeDimension d (Y d).hom :=
    projective_space_smooth_relative_dimension d
  haveI : (L d).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic (Y d) (N d)).1 d
  haveI : SecondCountableTopology (P d) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) (P d)
  haveI : T2Space (P d) :=
    AlgebraicGeometry.ComplexProjectiveSpace.instT2SpaceProjectiveSpaceComplexPoint d
  haveI : CompactSpace (P d) := inferInstance
  haveI : CompactSpace (CP d) := inferInstance
  letI : ∀ x : P d, Module ℝ ((L d).Fiber x) :=
    fun x => Module.restrictScalars ℝ ℂ ((L d).Fiber x)
  letI : ∀ x : P d, IsScalarTower ℝ ℂ ((L d).Fiber x) :=
    fun x => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : VectorBundle ℝ ℂ (L d).Fiber :=
    VectorBundle.restrictScalars ℝ ℂ ℂ (L d).Fiber
  have hsnd : (sheafSingularComparisonWithChernClass d (P d) (L d).Fiber).2 =
      integralFirstChernClass d (P d) (L d).Fiber :=
    sheafSingularComparisonWithChernClass_snd d (P d) (L d).Fiber
  have hChern := complexLineBundleC1_eq_neg_tauCetiEuler d (P d) (L d).Fiber
  have hFirstL := integralLinePullback_aux_euler (E := (L d).Fiber)
    (h := (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))
  have hh : h = (integralCoefficientMap (T d) 2).hom
      ((cochainModelComparison ℤ (T d) 2).hom
        (integralFirstChernClass d (P d) (L d).Fiber)) := by
    show (integralCoefficientMap (T d) 2).hom
        ((cochainModelComparison ℤ (T d) 2).hom
          (sheafSingularComparisonWithChernClass d (P d) (L d).Fiber).2) = _
    rw [hsnd]
  have step1 : (TopCat.singularCohomologyMap (R := R) (k := ℚ) (M := R)
        (pToCP d) 2).hom h =
      (integralCoefficientMap (TopCat.of (CP d)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (CP d)) 2).hom
          (AlgebraicTopology.Singular.cohomologyMap ℤ 2 (pToCP d)
            (integralFirstChernClass d (P d) (L d).Fiber))) := by
    rw [hh]
    exact (integralCoefficientMap_cochainModelComparison_natural 2 (pToCP d) _).symm
  have step2 : (integralCoefficientMap (TopCat.of (CP d)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (CP d)) 2).hom
          (AlgebraicTopology.Singular.cohomologyMap ℤ 2 (pToCP d)
            (integralFirstChernClass d (P d) (L d).Fiber))) =
      (integralCoefficientMap (TopCat.of (CP d)) 2).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
          (M := ModuleCat.of ℤ ℤ) (pToCP d) 2).hom
          ((cochainModelComparison ℤ (T d) 2).hom
            (integralFirstChernClass d (P d) (L d).Fiber))) :=
    congrArg (integralCoefficientMap (TopCat.of (CP d)) 2).hom
      (integralCochainModelComparison_naturality 2 (pToCP d)
        (integralFirstChernClass d (P d) (L d).Fiber))
  have step3 : (integralCoefficientMap (TopCat.of (CP d)) 2).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
          (M := ModuleCat.of ℤ ℤ) (pToCP d) 2).hom
          ((cochainModelComparison ℤ (T d) 2).hom
            (integralFirstChernClass d (P d) (L d).Fiber))) =
      (integralCoefficientMap (TopCat.of (CP d)) 2).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
            (M := ModuleCat.of ℤ ℤ) (pToCP d) 2).hom
          (-(((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
              (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso ℤ (T d)).1).hom
            (TauCeti.firstChernClass ℂ (L d).Fiber)))) :=
    congrArg (integralCoefficientMap (TopCat.of (CP d)) 2).hom
      (congrArg (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
          (M := ModuleCat.of ℤ ℤ) (pToCP d) 2).hom
        (hChern.trans (congrArg Neg.neg
          (congrArg (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
              (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso ℤ (T d)).1).hom)
            hFirstL.symm))))
  exact step1.trans (step2.trans step3)

end HodgeAtoms
