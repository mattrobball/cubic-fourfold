module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additiveChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.GCDMonoid.PUnit
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.Order.PUnit
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicTopology.ModelCategory.Opposite
import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.Comma.Final
import Mathlib.CategoryTheory.Enriched.Limits.HasConicalTerminal
import Mathlib.CategoryTheory.Enriched.Opposite
import Mathlib.CategoryTheory.Galois.FullSubcategory
import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.SmallComplete
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
import Mathlib.CategoryTheory.Preadditive.Comma
import Mathlib.CategoryTheory.Shift.CommShiftTwo
import Mathlib.CategoryTheory.Sites.CartesianClosed
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Computability.Primrec.Basic
import Mathlib.Condensed.Discrete.Characterization
import Mathlib.Data.FinEnum
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Rat.Denumerable
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.ModelTheory.Basic
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Topology.Algebra.Algebra.Rat
import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StarOrdered
import Mathlib.Topology.Convenient.Category
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Sites.Preadditive
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.integral_kronecker_rational_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.ulift_homology_coefficient_map_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

@[expose] public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory HodgeAtoms
open scoped TensorProduct

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

@[blueprint "degree_rational_curve_step_resolution_pairing"]
theorem degreeRationalCurveStepResolutionPairing
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [Smooth X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    (Y : Over (Spec (CommRingCat.of ℂ)))
    (hYInt : AlgebraicGeometry.IsIntegral Y.left)
    (hYSmooth : SmoothOfRelativeDimension 1 Y.hom)
    (hYProjective : IsProjective Y.hom)
    (hYConnected : ConnectedSpace Y.left)
    (hYT2 : T2Space (ComplexPoint Y))
    (hYSecondCountable : SecondCountableTopology (ComplexPoint Y))
    (f : Y ⟶ X)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left) :
    let T := TopCat.of (ComplexPoint X)
    let hXSeparated : Scheme.IsSeparated X.left := by
      rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from X.hom]
      infer_instance
    letI : Y.left.Over (Spec (CommRingCat.of ℂ)) := ⟨Y.hom⟩
    (mixedKroneckerPairing ℚ T 2
      (HodgeAtoms.rationalAlgebraicLineBundleFirstChernClass X hXSeparated L)
      (homologyMap ℚ 2 (TopCat.ofHom (Point.continuousMap f))
        (HodgeAtoms.rationalFundamentalClass 1 Y))) =
      (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).eulerDegree ℂ : ℚ) := by
  have hXSeparated : Scheme.IsSeparated X.left := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from X.hom]
    infer_instance
  letI : Y.left.Over (Spec (CommRingCat.of ℂ)) := ⟨Y.hom⟩
  letI : AlgebraicGeometry.IsIntegral Y.left := hYInt
  letI : SmoothOfRelativeDimension 1 Y.hom := hYSmooth
  letI : IsProjective Y.hom := hYProjective
  letI : ConnectedSpace Y.left := hYConnected
  letI : T2Space (ComplexPoint Y) := hYT2
  letI : SecondCountableTopology (ComplexPoint Y) := hYSecondCountable
  show mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint X)) 2
      (HodgeAtoms.rationalAlgebraicLineBundleFirstChernClass X hXSeparated L)
      (homologyMap ℚ 2 (TopCat.ofHom (Point.continuousMap f))
        (HodgeAtoms.rationalFundamentalClass 1 Y)) =
      (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).eulerDegree ℂ : ℚ)
  have hratX : rationalAlgebraicLineBundleFirstChernClass X hXSeparated L =
      (integralCoefficientMap (TopCat.of (ComplexPoint X)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint X)) 2).hom
          (algebraicLineBundleFirstChernClass X N L)) :=
    rationalFirstChern_eq_of_constantDimension X N hXSeparated L
  have hnat := integralCoefficientMap_cochainModelComparison_natural 2
    (TopCat.ofHom (Point.continuousMap f))
    (algebraicLineBundleFirstChernClass X N L)
  rw [algebraicLineBundleFirstChernClass_pullback Y X 1 N f L] at hnat
  have hpull : TopCat.singularCohomologyMap (C := ModuleCat ℚ)
        (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (X := TopCat.of (ComplexPoint Y)) (Y := TopCat.of (ComplexPoint X))
        (TopCat.ofHom (Point.continuousMap f)) 2
        (show (TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) 2 from
          (integralCoefficientMap (TopCat.of (ComplexPoint X)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint X)) 2).hom
              (algebraicLineBundleFirstChernClass X N L))) =
      (show (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) 2 from
        (integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
            (algebraicLineBundleFirstChernClass Y 1
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)))) := hnat.symm
  have hfinal :
      ((TopCat.of (ComplexPoint Y)).singularKronecker (R := ModuleCat.of ℚ ℚ)
          (M := ModuleCat.of ℚ ℚ) ℚ 2
        ((integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
            (algebraicLineBundleFirstChernClass Y 1
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L))))).hom
        (rationalFundamentalClass 1 Y) =
      ((((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).eulerDegree ℂ : ℤ) : ℚ) := by
    obtain ⟨z, hfund, hnorm⟩ : ∃ z : AlgebraicTopology.Singular.Homology ℤ
          (TopCat.of (ComplexPoint Y)) 2,
        rationalFundamentalClass 1 Y =
          (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
            (TopCat.of (ComplexPoint Y)) 2 z ∧
        ((TopCat.of (ComplexPoint Y)).singularKronecker ℤ 2
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
            (algebraicLineBundleFirstChernClass Y 1
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)))).hom z =
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L) :=
      ⟨_, rationalFundamentalClass_eq_analytic_orientation 1 Y, normalizedCurveDegree Y _⟩
    have hcancel : (TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) 2).hom
        ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) 2).inv z) = z :=
      CategoryTheory.Iso.inv_hom_id_apply _ _
    have hcoeff : (ModuleCat.ofHom
          ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp ULift.moduleEquiv.toLinearMap) :
          ModuleCat.of ℤ (ULift.{0} ℤ) ⟶
            (ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj (ModuleCat.of ℚ ℚ)) =
        ModuleCat.ofHom ULift.moduleEquiv.toLinearMap ≫
          (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).1 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact ((generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).1 x.down).symm
    have hik : (((TopCat.of (ComplexPoint Y)).singularKronecker ℤ 2
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
              (algebraicLineBundleFirstChernClass Y 1
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)))).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) 2).hom
              ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) 2).inv
                z)) : ℚ) =
        ((TopCat.of (ComplexPoint Y)).singularKronecker (R := ModuleCat.of ℚ ℚ)
            (M := ModuleCat.of ℚ ℚ) ℚ 2
          ((integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
              (algebraicLineBundleFirstChernClass Y 1
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L))))).hom
          ((((ModuleCat.restrictScalars (Int.castRingHom ℚ)).singularHomologyFunctorObjCompIso
                (ModuleCat.of ℚ ℚ) 2).inv.app (TopCat.of (ComplexPoint Y))).hom
            ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map
                (ModuleCat.ofHom
                  ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp ULift.moduleEquiv.toLinearMap))).app
                (TopCat.of (ComplexPoint Y))).hom
              ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) 2).inv
                z))) :=
      integralKronecker_rationalCoefficients (TopCat.of (ComplexPoint Y)) 2 _ _
    have hulift : ((((ModuleCat.restrictScalars (Int.castRingHom ℚ)).singularHomologyFunctorObjCompIso
              (ModuleCat.of ℚ ℚ) 2).inv.app (TopCat.of (ComplexPoint Y))).hom
          ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map
              (ModuleCat.ofHom ULift.moduleEquiv.toLinearMap ≫
                (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).1)).app
              (TopCat.of (ComplexPoint Y))).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) 2).inv
              z))) =
        (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
          (TopCat.of (ComplexPoint Y)) 2
          ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) 2).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) 2).inv
              z)) :=
      uliftHomologyCoefficientMapComparison (Int.castRingHom ℚ) (TopCat.of (ComplexPoint Y)) 2 _
    have hhom : ((((ModuleCat.restrictScalars (Int.castRingHom ℚ)).singularHomologyFunctorObjCompIso
              (ModuleCat.of ℚ ℚ) 2).inv.app (TopCat.of (ComplexPoint Y))).hom
          ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map
              (ModuleCat.ofHom
                ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp ULift.moduleEquiv.toLinearMap))).app
              (TopCat.of (ComplexPoint Y))).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) 2).inv
              z))) =
        rationalFundamentalClass 1 Y := by
      have step1 : ((((ModuleCat.restrictScalars (Int.castRingHom ℚ)).singularHomologyFunctorObjCompIso
                (ModuleCat.of ℚ ℚ) 2).inv.app (TopCat.of (ComplexPoint Y))).hom
            ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map
                (ModuleCat.ofHom
                  ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp ULift.moduleEquiv.toLinearMap))).app
                (TopCat.of (ComplexPoint Y))).hom
              ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) 2).inv
                z))) =
          (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
            (TopCat.of (ComplexPoint Y)) 2
            ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) 2).hom
              ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) 2).inv
                z)) := by
        rw [hcoeff]
        exact hulift
      rw [step1, hcancel]
      exact hfund.symm
    trans ((TopCat.of (ComplexPoint Y)).singularKronecker (R := ModuleCat.of ℚ ℚ)
          (M := ModuleCat.of ℚ ℚ) ℚ 2
        ((integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
            (algebraicLineBundleFirstChernClass Y 1
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L))))).hom
        ((((ModuleCat.restrictScalars (Int.castRingHom ℚ)).singularHomologyFunctorObjCompIso
              (ModuleCat.of ℚ ℚ) 2).inv.app (TopCat.of (ComplexPoint Y))).hom
          ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map
              (ModuleCat.ofHom
                ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp ULift.moduleEquiv.toLinearMap))).app
              (TopCat.of (ComplexPoint Y))).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) 2).inv
              z)))
    · rw [hhom]
    trans (((TopCat.of (ComplexPoint Y)).singularKronecker ℤ 2
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
            (algebraicLineBundleFirstChernClass Y 1
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)))).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) 2).hom
            ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) 2).inv
              z)) : ℚ)
    · exact hik.symm
    · rw [hcancel]
      exact congrArg (fun n : ℤ => (n : ℚ)) hnorm
  trans mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint X)) 2
      ((integralCoefficientMap (TopCat.of (ComplexPoint X)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint X)) 2).hom
          (algebraicLineBundleFirstChernClass X N L)))
      (homologyMap ℚ 2 (TopCat.ofHom (Point.continuousMap f))
        (rationalFundamentalClass 1 Y))
  · rw [hratX]
  trans mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint Y)) 2
      (TopCat.singularCohomologyMap (C := ModuleCat ℚ)
        (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (X := TopCat.of (ComplexPoint Y)) (Y := TopCat.of (ComplexPoint X))
        (TopCat.ofHom (Point.continuousMap f)) 2
        (show (TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) 2 from
          (integralCoefficientMap (TopCat.of (ComplexPoint X)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint X)) 2).hom
              (algebraicLineBundleFirstChernClass X N L))))
      (rationalFundamentalClass 1 Y)
  · exact (mixedKroneckerPairing_naturality ℚ (TopCat.ofHom (Point.continuousMap f)) 2 _ _).symm
  trans ((TopCat.of (ComplexPoint Y)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ 2
      (TopCat.singularCohomologyMap (C := ModuleCat ℚ)
        (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (X := TopCat.of (ComplexPoint Y)) (Y := TopCat.of (ComplexPoint X))
        (TopCat.ofHom (Point.continuousMap f)) 2
        (show (TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) 2 from
          (integralCoefficientMap (TopCat.of (ComplexPoint X)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint X)) 2).hom
              (algebraicLineBundleFirstChernClass X N L))))).hom
      (rationalFundamentalClass 1 Y)
  · exact mixedKroneckerPairing_rat_apply (TopCat.of (ComplexPoint Y)) 2 _ _
  trans ((TopCat.of (ComplexPoint Y)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ 2
      ((integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
          (algebraicLineBundleFirstChernClass Y 1
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L))))).hom
      (rationalFundamentalClass 1 Y)
  · rw [hpull]
  · exact hfinal

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
