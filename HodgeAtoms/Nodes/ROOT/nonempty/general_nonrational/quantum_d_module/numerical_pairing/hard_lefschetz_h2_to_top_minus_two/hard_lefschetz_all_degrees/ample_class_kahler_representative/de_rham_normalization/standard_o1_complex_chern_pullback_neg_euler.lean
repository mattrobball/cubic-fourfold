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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.complex_coefficient_image
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.c1_euler_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.ample_power_complex_chern_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison_inv_pullback_o1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import TauCeti.AlgebraicGeometry.LineBundle.Class
import TauCeti.AlgebraicGeometry.LineBundle.Pullback

public section

open AlgebraicGeometry AlgebraicTopology Bundle CategoryTheory MonoidalCategory TauCeti
open scoped ContDiff Manifold

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

set_option cleanup.letToHave false in
/-- Pulling the complex Chern image of the standard `O(1)` back along `q` followed by the
inverse standard comparison gives minus the rational-to-complex image of the Euler class. -/
@[blueprint "standard_o1_complex_chern_pullback_neg_euler"]
theorem standardO1ComplexChernPullbackNegEuler (n : ℕ)
    [SmoothOfRelativeDimension (n + 1) (standardProjectiveO1 (n + 1)).1.hom]
    [T2Space (ComplexPoint (standardProjectiveO1 (n + 1)).1)]
    [SecondCountableTopology (ComplexPoint (standardProjectiveO1 (n + 1)).1)] :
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
    let e := complexEulerClass ℂ V.Fiber (r := 0) (by simp)
    let EU (k : Type) [CommRing k] :=
      (HomologicalComplex.homologyFunctor _ _ 2).mapIso
        (singularCochainULiftIso k (TopCat.of (CP (n + 1)))).1
    let eRat := (EU ℚ).hom
      ((singularCoefficientChange (Int.castRingHom ℚ)
        (TopCat.of (CP (n + 1)))).1.2 2 e)
    let i (d : ℕ) : Y d ⟶ (standardProjectiveO1 d).1 :=
      Over.homMk (standardProjectiveComparison d).inv
        (standardProjectiveComparison_inv_toBase d)
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (pToCP (n + 1) ≫ TopCat.ofHom (Point.continuousMap (i (n + 1)))) 2).hom
        (complexCoefficientImage (standardProjectiveO1 (n + 1)).1 (n + 1)
          (standardProjectiveO1 (n + 1)).2) =
      -rationalToComplexCohomology (TopCat.of (CP (n + 1))) 2 eRat := by
  intro A Y P T projMap N L R _ h CP pToCP _ _ _ eRat i
  let d : ℕ := n + 1
  haveI : SmoothOfRelativeDimension d (Y d).hom :=
    projective_space_smooth_relative_dimension d
  haveI : SecondCountableTopology (P d) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) (P d)
  haveI : T2Space (P d) :=
    AlgebraicGeometry.ComplexProjectiveSpace.instT2SpaceProjectiveSpaceComplexPoint d
  haveI : (L d).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic (Y d) (N d)).1 d
  -- Picard hypothesis for the inverse comparison: O(1) pulls back to N.
  have hPower :
      TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (i d).left).obj
            (standardProjectiveO1 d).2) =
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk (N d)) ^ 1 := by
    rw [pow_one]
    refine (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff).mpr ?_
    refine (standardProjectiveComparison_inv_pullback_o1 d).elim fun φ => ⟨?_⟩
    refine
      (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj (i d).left
          (standardProjectiveO1 d).2)).trans
        (φ.trans (eqToIso ?_))
    · rfl
  -- Pullback of complex Chern image of O(1) along the inverse comparison is that of N.
  have hAmp :
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).map
          (Opposite.op (TopCat.ofHom (Point.continuousMap (i d))))).hom
        (complexCoefficientImage (standardProjectiveO1 d).1 d (standardProjectiveO1 d).2) =
        ((1 : ℤ) : ℂ) • complexCoefficientImage (Y d) d (N d) :=
    amplePowerComplexChernImage (Y d) d (N d) d 1 (i d) hPower
  have hAmp' :
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap (i d))) 2).hom
        (complexCoefficientImage (standardProjectiveO1 d).1 d (standardProjectiveO1 d).2) =
        complexCoefficientImage (Y d) d (N d) := by
    have h1 :
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap (i d))) 2).hom
          (complexCoefficientImage (standardProjectiveO1 d).1 d (standardProjectiveO1 d).2) =
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).map
            (Opposite.op (TopCat.ofHom (Point.continuousMap (i d))))).hom
          (complexCoefficientImage (standardProjectiveO1 d).1 d (standardProjectiveO1 d).2) := by
      rw [TauCeti.singularCohomologyFunctor_map]
      congr 1
    rw [h1, hAmp, Int.cast_one, one_smul]
  -- complexCoefficientImage of N equals rationalToComplex of h.
  have hChern :
      algebraicLineBundleFirstChernClass (Y d) d (N d) =
        (sheafSingularComparisonWithChernClass d (P d) (L d).Fiber).2 := by
    rw [algebraicLineBundleFirstChernClass_eq_integralFirstChernClass (Y d) d (N d),
      sheafSingularComparisonWithChernClass_snd]
  have hCCI :
      complexCoefficientImage (Y d) d (N d) =
        rationalToComplexCohomology (T d) 2 h := by
    dsimp only [h]
    rw [← hChern]
    rw [rationalToComplexCohomology_apply (T d) 2
      ((integralCoefficientMap (T d) 2).hom
        ((cochainModelComparison ℤ (T d) 2).hom
          (algebraicLineBundleFirstChernClass (Y d) d (N d))))]
    dsimp only [complexCoefficientImage]
    rw [(rationalToComplexBettiCoefficients (T d)).2.2.1 2]
    rfl
  -- Signed Euler pullback on the projectivization.
  have hEuler :
      (TopCat.singularCohomologyMap (R := R) (k := ℚ) (M := R) (pToCP d) 2).hom h = -eRat :=
    projectiveHyperplaneChernEulerPullback n
  -- Assemble: composite pullback of O(1) Chern image is -rationalToComplex eRat.
  calc
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (pToCP d ≫ TopCat.ofHom (Point.continuousMap (i d))) 2).hom
      (complexCoefficientImage (standardProjectiveO1 d).1 d (standardProjectiveO1 d).2)
        = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (pToCP d) 2).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom (Point.continuousMap (i d))) 2).hom
            (complexCoefficientImage (standardProjectiveO1 d).1 d (standardProjectiveO1 d).2)) := by
          rw [TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply]
    _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (pToCP d) 2).hom (complexCoefficientImage (Y d) d (N d)) := by
          rw [hAmp']
    _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (pToCP d) 2).hom (rationalToComplexCohomology (T d) 2 h) := by
          rw [hCCI]
    _ = rationalToComplexCohomology (TopCat.of (CP d)) 2
          ((TopCat.singularCohomologyMap (R := R) (k := ℚ) (M := R) (pToCP d) 2).hom h) :=
        rationalToComplexCohomology_naturality (pToCP d) 2 h
    _ = rationalToComplexCohomology (TopCat.of (CP d)) 2 (-eRat) := by
          rw [hEuler]
    _ = -rationalToComplexCohomology (TopCat.of (CP d)) 2 eRat := by
          simp only [map_neg]

end HodgeAtoms
