module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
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
import StacksFrontier.AlgebraicGeometry.Spaces.AffineLineTranslationNotDecent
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
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

public section

open AlgebraicGeometry AlgebraicTopology Bundle CategoryTheory MonoidalCategory TauCeti
open scoped ContDiff Manifold

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- Flat form of the away-chart germ evaluation: for a ring hom `φ` from the
away localization at coordinate `i`, the stalk-closed-point image of the germ of
`awayToSection (chartCoordinate i k)` along `Spec.map φ ≫ awayι` equals `φ` of
that chart coordinate. -/
theorem c1EulerPullbackAppLEStep (n : ℕ) (i k : Fin (n + 2))
    (φ : HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) (ULift ℤ))
      (MvPolynomial.X i) →+* ℂ)
    (hXmem : MvPolynomial.X i ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 2)) (ULift ℤ) 1)
    (htopcomp : (⊤ : (Spec ↧ℂ).Opens) ≤
      (Spec.map (CommRingCat.ofHom φ) ≫
          Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) (ULift ℤ))
            (MvPolynomial.X i) hXmem one_pos) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) (ULift ℤ))
          (MvPolynomial.X i)) :
    (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).hom
        ((Spec ↧ℂ).presheaf.germ ⊤ (IsLocalRing.closedPoint ℂ) trivial
          ((Spec.map (CommRingCat.ofHom φ) ≫
              Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) (ULift ℤ))
                (MvPolynomial.X i) hXmem one_pos).appLE
            (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) (ULift ℤ))
              (MvPolynomial.X i)) ⊤ htopcomp
            (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) (ULift ℤ))
              (MvPolynomial.X i) (ComplexProjectiveSpace.chartCoordinate i k)))) =
      φ (ComplexProjectiveSpace.chartCoordinate i k) := by
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 2)) (ULift ℤ)
  have key := Proj.comp_awayι_appLE_awayToSection hXmem one_pos
    (Spec.map (CommRingCat.ofHom φ)) htopcomp
    (ComplexProjectiveSpace.chartCoordinate i k)
  calc (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).hom
        ((Spec ↧ℂ).presheaf.germ ⊤ (IsLocalRing.closedPoint ℂ) trivial
          ((Spec.map (CommRingCat.ofHom φ) ≫ Proj.awayι A (MvPolynomial.X i) hXmem one_pos).appLE
            (Proj.basicOpen A (MvPolynomial.X i)) ⊤ htopcomp
            (Proj.awayToSection A (MvPolynomial.X i)
              (ComplexProjectiveSpace.chartCoordinate i k))))
      = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((Spec.map (CommRingCat.ofHom φ) ≫ Proj.awayι A (MvPolynomial.X i) hXmem one_pos).appLE
            (Proj.basicOpen A (MvPolynomial.X i)) ⊤ htopcomp
            (Proj.awayToSection A (MvPolynomial.X i)
              (ComplexProjectiveSpace.chartCoordinate i k))) :=
        CategoryTheory.ConcreteCategory.congr_hom
          (AlgebraicGeometry.germ_stalkClosedPointIso_hom (R := CommRingCat.of ℂ)) _
    _ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          (((Scheme.ΓSpecIso ↧(HomogeneousLocalization.Away A (MvPolynomial.X i))).inv ≫
              (Spec.map (CommRingCat.ofHom φ)).appTop)
            (ComplexProjectiveSpace.chartCoordinate i k)) :=
        congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom key
    _ = φ (ComplexProjectiveSpace.chartCoordinate i k) := by
        rw [CategoryTheory.ConcreteCategory.comp_apply]
        exact Stacks.AlgebraicGeometry.Scheme.ΓSpecIso_hom_specMap_appTop_apply (CommRingCat.ofHom φ)
          (ComplexProjectiveSpace.chartCoordinate i k)


set_option backward.isDefEq.respectTransparency false in
/-- The stalk of the chart section at the closed point, transported along the canonical
map and evaluated, is the away-coordinate evaluation. -/
theorem c1EulerPullbackGermStep (n : ℕ)
    [SmoothOfRelativeDimension (n + 1)
      (Over.mk (ProjectiveSpace.toBase (Fin (n + 2)) (Spec ↧ℂ))).hom]
    (qhat : C^ω⟮𝓘(ℂ, Fin (n + 1) → ℂ), Projectivization ℂ (Fin (n + 2) → ℂ);
      𝓘(ℂ, Fin (n + 1) → ℂ),
        ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin (n + 2)) (Spec ↧ℂ)))⟯)
    (hqhat : ∀ x, qhat x =
      ComplexProjectiveSpace.projectivizationToComplexPoint x) :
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
    letI : ∀ x : P (n + 1), AddCommGroup ((L (n + 1)).Fiber x) :=
      fun x => VectorBundleCore.addCommGroupFiber (L (n + 1)) x
    ∀ (i k : Fin (n + 2)) (y : Projectivization ℂ (Fin (n + 2) → ℂ))
        (hi : y.rep i ≠ 0)
        (hprojmem' : projMap (n + 1) ((qhat y).left (IsLocalRing.closedPoint ℂ)) ∈
          Proj.basicOpen (A (n + 1)) (MvPolynomial.X i)),
        (qhat y).left ≫ projMap (n + 1) =
          ComplexProjectiveSpace.chartIntegralProjAt y.rep i hi →
        (⊤ : (Spec ↧ℂ).Opens) ≤
          ComplexProjectiveSpace.chartIntegralProjAt y.rep i hi ⁻¹ᵁ
            Proj.basicOpen (A (n + 1)) (MvPolynomial.X i) →
      Scheme.stalkClosedPointTo ((qhat y).left ≫ projMap (n + 1))
          ((Proj (A (n + 1))).presheaf.germ (Proj.basicOpen (A (n + 1)) (MvPolynomial.X i))
            (projMap (n + 1) ((qhat y).left (IsLocalRing.closedPoint ℂ))) hprojmem'
            (Proj.awayToSection (A (n + 1)) (MvPolynomial.X i)
              (ComplexProjectiveSpace.chartCoordinate i k))) =
        (y.rep k / y.rep i : ℂ) := by
  intro A Y P T projMap N L CP pToCP V
  let d : ℕ := n + 1
  intro i k y hi hprojmem' hcomp htop
  have hXmem : ∀ i : Fin (d + 1), MvPolynomial.X i ∈ A d 1 :=
    fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
      (MvPolynomial.isHomogeneous_X (R := ULift ℤ) i)
  have hcomp2 : (qhat y).left ≫ projMap d =
      Spec.map (CommRingCat.ofHom
          (ComplexProjectiveSpace.awayCoordinateEvaluation y.rep i hi)) ≫
        Proj.awayι (A d) (MvPolynomial.X i) (hXmem i) one_pos := hcomp
  have htopcomp : (⊤ : (Spec ↧ℂ).Opens) ≤
      ((qhat y).left ≫ projMap d) ⁻¹ᵁ
        Proj.basicOpen (A d) (MvPolynomial.X i) := hcomp.symm ▸ htop
  have hmemC : ((qhat y).left ≫ projMap d) (IsLocalRing.closedPoint ℂ) ∈
      Proj.basicOpen (A d) (MvPolynomial.X i) := htopcomp trivial
  rw [show Scheme.stalkClosedPointTo ((qhat y).left ≫ projMap d) =
      ((qhat y).left ≫ projMap d).stalkMap (IsLocalRing.closedPoint ℂ) ≫
        (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).hom from rfl]
  simp only [CategoryTheory.ConcreteCategory.comp_apply]
  show (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).hom
      (((qhat y).left ≫ projMap d).stalkMap (IsLocalRing.closedPoint ℂ)
        ((Proj (A d)).presheaf.germ _ (((qhat y).left ≫ projMap d)
            (IsLocalRing.closedPoint ℂ)) hmemC
          (Proj.awayToSection (A d) (MvPolynomial.X i)
            (ComplexProjectiveSpace.chartCoordinate i k)))) =
      (y.rep k / y.rep i : ℂ)
  rw [((qhat y).left ≫ projMap d).germ_stalkMap_apply
    (Proj.basicOpen (A d) (MvPolynomial.X i)) (IsLocalRing.closedPoint ℂ) hmemC
    (Proj.awayToSection (A d) (MvPolynomial.X i)
      (ComplexProjectiveSpace.chartCoordinate i k))]
  show (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).hom
      ((Spec ↧ℂ).presheaf.germ
        (((qhat y).left ≫ projMap d) ⁻¹ᵁ Proj.basicOpen (A d) (MvPolynomial.X i))
        (IsLocalRing.closedPoint ℂ) hmemC
        (((qhat y).left ≫ projMap d).app (Proj.basicOpen (A d) (MvPolynomial.X i))
          (Proj.awayToSection (A d) (MvPolynomial.X i)
            (ComplexProjectiveSpace.chartCoordinate i k)))) =
      (y.rep k / y.rep i : ℂ)
  simp only [← (Spec ↧ℂ).presheaf.germ_res_apply (homOfLE htopcomp)
    (IsLocalRing.closedPoint ℂ) trivial
    (((qhat y).left ≫ projMap d).app (Proj.basicOpen (A d) (MvPolynomial.X i))
      (Proj.awayToSection (A d) (MvPolynomial.X i)
        (ComplexProjectiveSpace.chartCoordinate i k)))]
  show (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).hom
      ((Spec ↧ℂ).presheaf.germ ⊤ (IsLocalRing.closedPoint ℂ) trivial
        (((qhat y).left ≫ projMap d).appLE
          (Proj.basicOpen (A d) (MvPolynomial.X i)) ⊤ htopcomp
          (Proj.awayToSection (A d) (MvPolynomial.X i)
            (ComplexProjectiveSpace.chartCoordinate i k)))) =
      (y.rep k / y.rep i : ℂ)
  have htopcomp' : (⊤ : (Spec ↧ℂ).Opens) ≤
      (Spec.map (CommRingCat.ofHom
          (ComplexProjectiveSpace.awayCoordinateEvaluation y.rep i hi)) ≫
        Proj.awayι (A d) (MvPolynomial.X i) (hXmem i) one_pos) ⁻¹ᵁ
        Proj.basicOpen (A d) (MvPolynomial.X i) := hcomp2 ▸ htopcomp
  have hcongr :=
    CategoryTheory.ConcreteCategory.congr_hom
      (AlgebraicGeometry.Scheme.Hom.congr_appLE ((qhat y).left ≫ projMap d) hcomp2
        (Proj.basicOpen (A d) (MvPolynomial.X i)) ⊤ htopcomp htopcomp')
      (Proj.awayToSection (A d) (MvPolynomial.X i)
        (ComplexProjectiveSpace.chartCoordinate i k))
  -- Transport the appLE argument into the Spec.map ≫ awayι form (same A d context).
  rw [show ((qhat y).left ≫ projMap d).appLE
        (Proj.basicOpen (A d) (MvPolynomial.X i)) ⊤ htopcomp
        (Proj.awayToSection (A d) (MvPolynomial.X i)
          (ComplexProjectiveSpace.chartCoordinate i k)) =
      (Spec.map (CommRingCat.ofHom
          (ComplexProjectiveSpace.awayCoordinateEvaluation y.rep i hi)) ≫
        Proj.awayι (A d) (MvPolynomial.X i) (hXmem i) one_pos).appLE
        (Proj.basicOpen (A d) (MvPolynomial.X i)) ⊤ htopcomp'
        (Proj.awayToSection (A d) (MvPolynomial.X i)
          (ComplexProjectiveSpace.chartCoordinate i k)) from hcongr]
  -- Inline the flat AppLEStep calc in this A d context (avoids universe bridge).
  let φ := ComplexProjectiveSpace.awayCoordinateEvaluation y.rep i hi
  have key := Proj.comp_awayι_appLE_awayToSection (hXmem i) one_pos
    (Spec.map (CommRingCat.ofHom φ)) htopcomp'
    (ComplexProjectiveSpace.chartCoordinate i k)
  calc (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).hom
        ((Spec ↧ℂ).presheaf.germ ⊤ (IsLocalRing.closedPoint ℂ) trivial
          ((Spec.map (CommRingCat.ofHom φ) ≫
              Proj.awayι (A d) (MvPolynomial.X i) (hXmem i) one_pos).appLE
            (Proj.basicOpen (A d) (MvPolynomial.X i)) ⊤ htopcomp'
            (Proj.awayToSection (A d) (MvPolynomial.X i)
              (ComplexProjectiveSpace.chartCoordinate i k))))
      = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((Spec.map (CommRingCat.ofHom φ) ≫
              Proj.awayι (A d) (MvPolynomial.X i) (hXmem i) one_pos).appLE
            (Proj.basicOpen (A d) (MvPolynomial.X i)) ⊤ htopcomp'
            (Proj.awayToSection (A d) (MvPolynomial.X i)
              (ComplexProjectiveSpace.chartCoordinate i k))) :=
        CategoryTheory.ConcreteCategory.congr_hom
          (AlgebraicGeometry.germ_stalkClosedPointIso_hom (R := CommRingCat.of ℂ)) _
    _ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          (((Scheme.ΓSpecIso ↧(HomogeneousLocalization.Away (A d)
                (MvPolynomial.X i))).inv ≫
              (Spec.map (CommRingCat.ofHom φ)).appTop)
            (ComplexProjectiveSpace.chartCoordinate i k)) :=
        congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom key
    _ = (φ (ComplexProjectiveSpace.chartCoordinate i k) : ℂ) := by
        rw [CategoryTheory.ConcreteCategory.comp_apply]
        exact Stacks.AlgebraicGeometry.Scheme.ΓSpecIso_hom_specMap_appTop_apply (CommRingCat.ofHom φ)
          (ComplexProjectiveSpace.chartCoordinate i k)
    _ = (y.rep k / y.rep i : ℂ) := by
        unfold ComplexProjectiveSpace.chartCoordinate
        rw [ComplexProjectiveSpace.awayCoordinateEvaluation_mk (n := d) y.rep i hi 1
            (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X (ULift ℤ) k),
          ComplexProjectiveSpace.coordinateEvaluationHom_X]
        simp [div_eq_mul_inv]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the pushed-forward chart section at a point of the
canonical map over the chart of `i` is the coordinate ratio `y.rep k / y.rep i`. -/
theorem c1EulerPullbackEval (n : ℕ)
    [SmoothOfRelativeDimension (n + 1)
      (Over.mk (ProjectiveSpace.toBase (Fin (n + 2)) (Spec ↧ℂ))).hom]
    (qhat : C^ω⟮𝓘(ℂ, Fin (n + 1) → ℂ), Projectivization ℂ (Fin (n + 2) → ℂ);
      𝓘(ℂ, Fin (n + 1) → ℂ),
        ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin (n + 2)) (Spec ↧ℂ)))⟯)
    (hqhat : ∀ x, qhat x =
      ComplexProjectiveSpace.projectivizationToComplexPoint x) :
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
    letI : ∀ x : P (n + 1), AddCommGroup ((L (n + 1)).Fiber x) :=
      fun x => VectorBundleCore.addCommGroupFiber (L (n + 1)) x
    ∀ (i k : Fin (n + 2)) (y : Projectivization ℂ (Fin (n + 2) → ℂ)),
        y.rep i ≠ 0 →
      Point.evaluate (projMap (n + 1) ⁻¹ᵁ Proj.basicOpen (A (n + 1)) (MvPolynomial.X i))
        ((projMap (n + 1)).app (Proj.basicOpen (A (n + 1)) (MvPolynomial.X i))
          (Proj.awayToSection (A (n + 1)) (MvPolynomial.X i)
            (ComplexProjectiveSpace.chartCoordinate i k))) (qhat y) =
        y.rep k / y.rep i := by
  intro A Y P T projMap N L CP pToCP V
  let d : ℕ := n + 1
  have hXmem : ∀ i : Fin (d + 1), MvPolynomial.X i ∈ A d 1 :=
    fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
      (MvPolynomial.isHomogeneous_X (R := ULift ℤ) i)
  have hqvec : ∀ y : CP d, qhat y =
      ComplexProjectiveSpace.vectorToComplexPoint y.rep y.rep_ne_zero := by
    intro y
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) y.rep y.rep_ne_zero
    rw [hqhat y, ← Projectivization.mk_rep (K := ℂ) y,
      ComplexProjectiveSpace.projectivizationToComplexPoint_mk]
    simp only [← ha]
    exact (ComplexProjectiveSpace.vectorToComplexPoint_smul y.rep y.rep_ne_zero
      (a : ℂ) (Units.ne_zero a)).symm
  intro i k y hi
  have hzleft : (qhat y).left =
      ComplexProjectiveSpace.vectorToProjectiveSpace y.rep y.rep_ne_zero :=
    congrArg Over.Hom.left (hqvec y)
  have hcomp : (qhat y).left ≫ projMap d =
      ComplexProjectiveSpace.chartIntegralProjAt y.rep i hi := by
    calc (qhat y).left ≫ projMap d
        = ComplexProjectiveSpace.vectorToProjectiveSpace y.rep
            y.rep_ne_zero ≫ projMap d := by rw [hzleft]
      _ = ComplexProjectiveSpace.chartIntegralProj y.rep y.rep_ne_zero :=
          ComplexProjectiveSpace.vectorToProjectiveSpace_toProj _ _
      _ = ComplexProjectiveSpace.chartIntegralProjAt y.rep i hi :=
          ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt _ _ i hi
  have hund : (qhat y).underlying =
      (qhat y).left (IsLocalRing.closedPoint ℂ) :=
    AlgebraicGeometry.SpecToEquivOfLocalRing_apply_fst _ _ _
  have hzmemU : (qhat y).underlying ∈
      projMap d ⁻¹ᵁ Proj.basicOpen (A d) (MvPolynomial.X i) := by
    have hmem := ComplexProjectiveSpace.vectorToComplexPoint_mem_projectiveSpaceBasicOpen
      (n := d) y.rep y.rep_ne_zero (MvPolynomial.X i) one_pos (hXmem i)
      (by rw [ComplexProjectiveSpace.coordinateEvaluationHom_X]; exact hi)
    rw [hqvec y]
    exact hmem
  have hprojmem : projMap d (qhat y).underlying ∈
      Proj.basicOpen (A d) (MvPolynomial.X i) := hzmemU
  have hprojmem' : projMap d ((qhat y).left (IsLocalRing.closedPoint ℂ)) ∈
      Proj.basicOpen (A d) (MvPolynomial.X i) := hund ▸ hprojmem
  have hpt : projMap d (qhat y).underlying =
      ComplexProjectiveSpace.chartIntegralProjAt y.rep i hi
        (IsLocalRing.closedPoint ℂ) := by
    rw [← hcomp]
    show projMap d (qhat y).underlying =
      projMap d ((qhat y).left (IsLocalRing.closedPoint ℂ))
    rw [hund]
  have hmem' : ComplexProjectiveSpace.chartIntegralProjAt y.rep i hi
      (IsLocalRing.closedPoint ℂ) ∈
      Proj.basicOpen (A d) (MvPolynomial.X i) := hpt ▸ hprojmem
  have htop : (⊤ : (Spec ↧ℂ).Opens) ≤
      ComplexProjectiveSpace.chartIntegralProjAt y.rep i hi ⁻¹ᵁ
        Proj.basicOpen (A d) (MvPolynomial.X i) := by
    have hpre := ComplexProjectiveSpace.chartIntegralProjAt_preimage_basicOpen
      y.rep i hi (MvPolynomial.X i) one_pos (hXmem i)
    have hne : ComplexProjectiveSpace.coordinateEvaluationHom y.rep
        (MvPolynomial.X i) ≠ 0 := by
      rw [ComplexProjectiveSpace.coordinateEvaluationHom_X]
      exact hi
    rw [if_neg hne] at hpre
    exact le_of_eq hpre.symm
  calc Point.evaluate (projMap d ⁻¹ᵁ Proj.basicOpen (A d) (MvPolynomial.X i))
        ((projMap d).app (Proj.basicOpen (A d) (MvPolynomial.X i))
          (Proj.awayToSection (A d) (MvPolynomial.X i)
            (ComplexProjectiveSpace.chartCoordinate i k))) (qhat y)
      = (qhat y).stalkHom
          ((Y d).left.presheaf.germ (projMap d ⁻¹ᵁ Proj.basicOpen (A d)
              (MvPolynomial.X i)) (qhat y).underlying hzmemU
            ((projMap d).app (Proj.basicOpen (A d) (MvPolynomial.X i))
              (Proj.awayToSection (A d) (MvPolynomial.X i)
                (ComplexProjectiveSpace.chartCoordinate i k)))) := by
        unfold Point.evaluate
        rw [dif_pos hzmemU]
    _ = Scheme.stalkClosedPointTo (qhat y).left
          ((projMap d).stalkMap (qhat y).underlying
            ((Proj (A d)).presheaf.germ (Proj.basicOpen (A d) (MvPolynomial.X i))
              (projMap d (qhat y).underlying) hprojmem
              (Proj.awayToSection (A d) (MvPolynomial.X i)
                (ComplexProjectiveSpace.chartCoordinate i k)))) := by
        rw [show (qhat y).stalkHom =
          Scheme.stalkClosedPointTo (qhat y).left from
          AlgebraicGeometry.SpecToEquivOfLocalRing_apply_snd_coe _ _ _]
        congr 1
        exact ((projMap d).germ_stalkMap_apply _ _ hprojmem _).symm
    _ = Scheme.stalkClosedPointTo ((qhat y).left ≫ projMap d)
          ((Proj (A d)).presheaf.germ (Proj.basicOpen (A d) (MvPolynomial.X i))
            (projMap d ((qhat y).left (IsLocalRing.closedPoint ℂ))) hprojmem'
            (Proj.awayToSection (A d) (MvPolynomial.X i)
              (ComplexProjectiveSpace.chartCoordinate i k))) := by
        simp only [hund]
        rw [Scheme.stalkClosedPointTo_comp]
        rfl
    _ = (y.rep k / y.rep i : ℂ) :=
        c1EulerPullbackGermStep n qhat hqhat i k y hi hprojmem' hcomp htop

set_option backward.isDefEq.respectTransparency false in
/-- Fibrewise identification of the standard twist core with the analytic Serre twist
along the canonical map, continuous on total spaces. -/
theorem c1EulerPullbackFiberEquiv (n : ℕ)
    [SmoothOfRelativeDimension (n + 1)
      (Over.mk (ProjectiveSpace.toBase (Fin (n + 2)) (Spec ↧ℂ))).hom]
    (qhat : C^ω⟮𝓘(ℂ, Fin (n + 1) → ℂ), Projectivization ℂ (Fin (n + 2) → ℂ);
      𝓘(ℂ, Fin (n + 1) → ℂ),
        ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin (n + 2)) (Spec ↧ℂ)))⟯)
    (hqhat : ∀ x, qhat x =
      ComplexProjectiveSpace.projectivizationToComplexPoint x) :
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
    letI : ∀ x : P (n + 1), AddCommGroup ((L (n + 1)).Fiber x) :=
      fun x => VectorBundleCore.addCommGroupFiber (L (n + 1)) x
    ∃ φ : ∀ x : CP (n + 1), V.Fiber x ≃L[ℂ]
        ((qhat : CP (n + 1) → P (n + 1)) *ᵖ (L (n + 1)).Fiber) x,
      Continuous (fun v : Bundle.TotalSpace ℂ V.Fiber =>
        Bundle.TotalSpace.mk' ℂ v.proj (φ v.proj v.snd)) := by
  intro A Y P T projMap N L CP pToCP V
  let d : ℕ := n + 1
  haveI : SmoothOfRelativeDimension d (Y d).hom :=
    projective_space_smooth_relative_dimension d
  haveI : (L d).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic (Y d) (N d)).1 d
  haveI : SecondCountableTopology (P d) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) (P d)
  haveI : T2Space (P d) :=
    AlgebraicGeometry.ComplexProjectiveSpace.instT2SpaceProjectiveSpaceComplexPoint d
  obtain ⟨s, ratio, heval, htrans, -⟩ := coordinate_cover_frames d
  letI : ∀ x : CP d, TopologicalSpace (V.Fiber x) :=
    fun x => VectorBundleCore.topologicalSpaceFiber V x
  letI : ∀ x : CP d, Module ℂ (V.Fiber x) :=
    fun x => VectorBundleCore.moduleFiber V x
  letI : FiberBundle ℂ V.Fiber := VectorBundleCore.fiberBundle V
  letI : VectorBundle ℂ ℂ V.Fiber := VectorBundleCore.vectorBundle V
  letI : ∀ x : P d, AddCommGroup ((L d).Fiber x) :=
    fun x => VectorBundleCore.addCommGroupFiber (L d) x
  letI : ChartedSpace (Fin d → ℂ) (Projectivization ℂ (Fin (d + 1) → ℂ)) :=
    Projectivization.instChartedSpace
  let UC (i : Fin (d + 1)) : TopologicalSpace.Opens (CP d) :=
    ⟨(V.localTriv i).baseSet, (V.localTriv i).open_baseSet⟩
  let aCP : TopCat.of (P d) ⟶ (Y d).left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski (Y d)⟩
  let Uan (i : Fin (d + 1)) : TopologicalSpace.Opens (P d) :=
    (TopologicalSpace.Opens.map aCP).obj
      (projMap d ⁻¹ᵁ Proj.basicOpen (A d) (MvPolynomial.X i))
  have hUCmem : ∀ (i : Fin (d + 1)) (x : CP d), x ∈ UC i ↔ x.rep i ≠ 0 := by
    intro i x
    have h1 : x ∈ UC i ↔ x ∈ V.baseSet i := Iff.rfl
    rw [h1, Projectivization.twistCore_baseSet]
    exact Projectivization.mem_affineOpen_iff i x
  have hqeq : ∀ x : CP d, qhat x = pToCP d x :=
    fun x => (hqhat x).trans rfl
  have hXmem : ∀ i : Fin (d + 1), MvPolynomial.X i ∈ A d 1 :=
    fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
      (MvPolynomial.isHomogeneous_X (R := ULift ℤ) i)
  have hqvec : ∀ y : CP d, qhat y =
      ComplexProjectiveSpace.vectorToComplexPoint y.rep y.rep_ne_zero := by
    intro y
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) y.rep y.rep_ne_zero
    rw [hqhat y, ← Projectivization.mk_rep (K := ℂ) y,
      ComplexProjectiveSpace.projectivizationToComplexPoint_mk]
    simp only [← ha]
    exact (ComplexProjectiveSpace.vectorToComplexPoint_smul y.rep y.rep_ne_zero
      (a : ℂ) (Units.ne_zero a)).symm
  have hUV : ∀ (i : Fin (d + 1)) (x : UC i), qhat x.1 ∈ Uan i := by
    intro i x
    have hxrep : x.1.rep i ≠ 0 := (hUCmem i x.1).mp x.2
    have hmem := ComplexProjectiveSpace.vectorToComplexPoint_mem_projectiveSpaceBasicOpen
      (n := d) x.1.rep x.1.rep_ne_zero (MvPolynomial.X i) one_pos (hXmem i)
      (by rw [ComplexProjectiveSpace.coordinateEvaluationHom_X]; exact hxrep)
    rw [hqvec x.1]
    exact hmem
  have ht_exists : ∃ t : ∀ i : Fin (d + 1), LocalFrame d (CP d) V.Fiber (UC i),
      ∀ i (y : UC i), (t i).toSection y = (V.localTriv i).symmL ℂ y.1 1 := by
    refine ⟨fun i => ⟨fun x => (V.localTriv i).symmL ℂ x.1 1, ?_⟩, fun i y => rfl⟩
    refine LocalFrame.isLocalFrameOn_of_ne_zero_contMDiff
      (fun x : UC i => (V.localTriv i).symmL ℂ x.1 1) ?_ ?_
    · intro x hx0
      have hxmem : x.1 ∈ (V.localTriv i).baseSet := x.2
      have h1 : ((V.localTriv i) ⟨x.1, (V.localTriv i).symmL ℂ x.1 1⟩).2 = 1 := by
        have h1a : ((V.localTriv i).coordChangeL ℂ (V.localTriv i) x.1) (1 : ℂ) =
            ((V.localTriv i) ⟨x.1, (V.localTriv i).symmL ℂ x.1 1⟩).2 := by
          rw [Bundle.Trivialization.coordChangeL_apply _ _ ⟨hxmem, hxmem⟩,
            Bundle.Trivialization.symmL_apply _ hxmem]
        have h2 : ((V.localTriv i).coordChangeL ℂ (V.localTriv i) x.1) (1 : ℂ) =
            V.coordChange i i x.1 (1 : ℂ) :=
          DFunLike.congr_fun (VectorBundleCore.localTriv_coordChangeL V ⟨hxmem, hxmem⟩) 1
        rw [← h1a, h2]
        exact V.coordChange_self i x.1 hxmem 1
      rw [hx0] at h1
      simp at h1
    · have hEnd : ContMDiffOn 𝓘(ℂ, Fin d → ℂ)
          (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω
          (fun m => TotalSpace.mk' (ℂ →L[ℂ] ℂ) m ((V.localTriv i).symmL ℂ m))
          (V.localTriv i).baseSet :=
        (V.localTriv i).contMDiffOn_symmL
      have h1 := hEnd.comp_contMDiff contMDiff_subtypeVal
        (fun x => by
          rw [Projectivization.twistCore_localTriv_baseSet]
          exact (Projectivization.mem_affineOpen_iff i x.1).mpr ((hUCmem i x.1).mp x.2))
      have hv0 : ContMDiff 𝓘(ℂ, Fin d → ℂ)
          (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
          (fun x : CP d => TotalSpace.mk' ℂ x (1 : ℂ)) := by
        intro x0
        rw [contMDiffAt_section_iff]
        have hcoord : (fun x : CP d =>
            ((trivializationAt ℂ (fun _ : CP d => ℂ) x0)
              (TotalSpace.mk' ℂ x (1 : ℂ))).2) = fun _ => (1 : ℂ) := by
          funext x
          rfl
        rw [hcoord]
        exact contMDiffAt_const
      exact ContMDiff.clm_bundle_apply h1 (hv0.comp contMDiff_subtypeVal)
  obtain ⟨ht, ht_apply⟩ := ht_exists
  have httrans : ∀ i k (x : (UC i ⊓ UC k : TopologicalSpace.Opens (CP d))),
      (ht k).toSection ⟨x.1, x.2.2⟩ =
        (x.1.rep k / x.1.rep i) • (ht i).toSection ⟨x.1, x.2.1⟩ := by
    intro i k x
    have hxi : x.1 ∈ (V.localTriv i).baseSet := x.2.1
    have hxk : x.1 ∈ (V.localTriv k).baseSet := x.2.2
    have hi : x.1.rep i ≠ 0 := (hUCmem i x.1).mp x.2.1
    have hk : x.1.rep k ≠ 0 := (hUCmem k x.1).mp x.2.2
    have hcoord : ((V.localTriv k) ⟨x.1, (ht i).toSection ⟨x.1, x.2.1⟩⟩).2 =
        x.1.rep i / x.1.rep k := by
      have h1 : ((V.localTriv i).coordChangeL ℂ (V.localTriv k) x.1) (1 : ℂ) =
          ((V.localTriv k) ⟨x.1, (ht i).toSection ⟨x.1, x.2.1⟩⟩).2 := by
        rw [Bundle.Trivialization.coordChangeL_apply _ _ ⟨hxi, hxk⟩]
        have h2 : (ht i).toSection ⟨x.1, x.2.1⟩ =
            (V.localTriv i).symm x.1 (1 : ℂ) :=
          (ht_apply i ⟨x.1, x.2.1⟩).trans (Bundle.Trivialization.symmL_apply _ hxi 1)
        rw [h2]
      have h2 : ((V.localTriv i).coordChangeL ℂ (V.localTriv k) x.1) (1 : ℂ) =
          V.coordChange i k x.1 (1 : ℂ) :=
        DFunLike.congr_fun (VectorBundleCore.localTriv_coordChangeL V ⟨hxi, hxk⟩) 1
      rw [← h1, h2, Projectivization.twistCore_coordChange_apply,
        Projectivization.twistTransition_def]
      simp
    have hti : (ht i).toSection ⟨x.1, x.2.1⟩ =
        (x.1.rep i / x.1.rep k) • (ht k).toSection ⟨x.1, x.2.2⟩ := by
      have hkk : ((V.localTriv k) ⟨x.1, (ht k).toSection ⟨x.1, x.2.2⟩⟩).2 = 1 := by
        have h1 : ((V.localTriv k).coordChangeL ℂ (V.localTriv k) x.1) (1 : ℂ) =
            ((V.localTriv k) ⟨x.1, (ht k).toSection ⟨x.1, x.2.2⟩⟩).2 := by
          rw [Bundle.Trivialization.coordChangeL_apply _ _ ⟨hxk, hxk⟩]
          have h2 : (ht k).toSection ⟨x.1, x.2.2⟩ =
              (V.localTriv k).symm x.1 (1 : ℂ) :=
            (ht_apply k ⟨x.1, x.2.2⟩).trans (Bundle.Trivialization.symmL_apply _ hxk 1)
          rw [h2]
        have h2 : ((V.localTriv k).coordChangeL ℂ (V.localTriv k) x.1) (1 : ℂ) =
            V.coordChange k k x.1 (1 : ℂ) :=
          DFunLike.congr_fun (VectorBundleCore.localTriv_coordChangeL V ⟨hxk, hxk⟩) 1
        rw [← h1, h2]
        exact V.coordChange_self k x.1 hxk 1
      apply ((V.localTriv k).linearEquivAt ℂ x.1 hxk).injective
      rw [Bundle.Trivialization.linearEquivAt_apply, hcoord, map_smul,
        Bundle.Trivialization.linearEquivAt_apply, hkk, smul_eq_mul, mul_one]
    have hai : (x.1.rep i / x.1.rep k) ≠ 0 := div_ne_zero hi hk
    calc (ht k).toSection ⟨x.1, x.2.2⟩
        = ((x.1.rep i / x.1.rep k)⁻¹) •
            ((x.1.rep i / x.1.rep k) • (ht k).toSection ⟨x.1, x.2.2⟩) := by
          rw [smul_smul, inv_mul_cancel₀ hai, one_smul]
      _ = (x.1.rep k / x.1.rep i) • (ht i).toSection ⟨x.1, x.2.1⟩ := by
          rw [← hti, inv_div]
  have hval : ∀ i k (x : (UC i ⊓ UC k : TopologicalSpace.Opens (CP d))),
      Point.evaluate (projMap d ⁻¹ᵁ Proj.basicOpen (A d) (MvPolynomial.X i))
        ((projMap d).app (Proj.basicOpen (A d) (MvPolynomial.X i))
          (Proj.awayToSection (A d) (MvPolynomial.X i)
            (ComplexProjectiveSpace.chartCoordinate i k))) (qhat x.1) =
        x.1.rep k / x.1.rep i := by
    intro i k x
    exact c1EulerPullbackEval n qhat hqhat i k x.1 ((hUCmem i x.1).mp x.2.1)
  have hc : ∀ i k (x : (UC i ⊓ UC k : TopologicalSpace.Opens (CP d))),
      (s k).toSection ⟨qhat x.1, hUV k ⟨x.1, x.2.2⟩⟩ =
        (x.1.rep k / x.1.rep i) • (s i).toSection ⟨qhat x.1, hUV i ⟨x.1, x.2.1⟩⟩ ∧
      (ht k).toSection ⟨x.1, x.2.2⟩ =
        (x.1.rep k / x.1.rep i) • (ht i).toSection ⟨x.1, x.2.1⟩ := by
    intro i k x
    refine ⟨?_, httrans i k x⟩
    have h1 := htrans i k ⟨qhat x.1, hUV i ⟨x.1, x.2.1⟩, hUV k ⟨x.1, x.2.2⟩⟩
    have h2 := heval i k ⟨qhat x.1, hUV i ⟨x.1, x.2.1⟩, hUV k ⟨x.1, x.2.2⟩⟩
    exact h1.trans (congrArg
      (fun c : ℂ => c • (s i).toSection ⟨qhat x.1, hUV i ⟨x.1, x.2.1⟩⟩)
      (h2.trans (hval i k x)))
  have hcover : TopologicalSpace.IsOpenCover UC := by
    apply TopologicalSpace.IsOpenCover.mk
    apply SetLike.ext
    intro x
    obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen x
    exact ⟨fun _ => trivial, fun _ => TopologicalSpace.Opens.mem_iSup.mpr
      ⟨i, (hUCmem i x).mpr ((Projectivization.mem_affineOpen_iff i x).mp hi)⟩⟩
  obtain ⟨ψ, hψ⟩ := fiber_equivalences_from_compatible_frames qhat (L d).Fiber
    V.Fiber UC Uan hcover hUV s ht (fun i k x => x.1.rep k / x.1.rep i) hc
  have hcont := (holomorphicity_of_frame_preserving_equivalences qhat (L d).Fiber
    V.Fiber UC Uan hcover hUV s ht ψ hψ).2
  exact ⟨fun x => (ψ x).symm, hcont.continuous⟩

end HodgeAtoms
