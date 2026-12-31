module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
public import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.Topology.VectorBundle.EulerClass
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild3
import Mathlib.Topology.FiberBundle.Constructions
import TauCeti.Topology.FiberBundle.Pullback
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ReducedOfStalkUnit
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.holomorphy
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import TauCeti.Topology.VectorBundle.Section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.pullback_frame_coordinate_unit
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.normal_case
public import HodgeAtoms.Nodes.«def».«def».«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.smooth_section_identification.concept_underlying_real_smooth_vector_bundle
public import TauCeti.Topology.VectorBundle.Core.Basic
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_bundle_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import TauCeti.Geometry.Manifold.VectorBundle.CoordinateHom
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.line_first_chern_of_iso.api
import HodgeAtoms.Nodes.Concepts.line_euler_coeff_change
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The complex Euler class of the analytic pullback of the line bundle of `L` along `f` is the
complex first Chern class of any invertible sheaf isomorphic to `f^* L`. -/
theorem eulerClass_pullback_lineBundle_eq_algebraicFirstChern {Y W : Over S} (f : Y ⟶ W)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf W.left)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (he : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L ≅ M) :
    let core := topologicalLineBundleOnPoints W L.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)
    let P : ComplexPoint Y → Type := (⇑(Point.continuousMap f)) *ᵖ core.Fiber
    (Complex.finrank_real_complex ▸
      (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
        (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
          (TauCeti.pointIndexedCore ℂ ℂ P)).Fiber
        (Module.finrank ℝ ℂ)).hom
        (Classical.choose
          (complexCoeffOrientationThomClass_exists_unique
            (TauCeti.pointIndexedCore ℂ ℂ P)).exists) :
      (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) 2) =
    algebraicLineBundleComplexFirstChern Y M := by
  intro core P
  let coreL := topologicalLineBundleOnPoints W L.obj
    (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)
  let coreM := topologicalLineBundleOnPoints Y M.obj
    (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj)
  -- S2: isomorphic invertible sheaves have the same integral line first Chern class
  -- of their analytic bundles.
  have hS2 : TauCeti.lineFirstChernClass ℂ
        (generalAnalyticLineBundle Y
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber
        (Module.finrank_self ℂ) =
      TauCeti.lineFirstChernClass ℂ coreM.Fiber (Module.finrank_self ℂ) := by
    have h := generalAnalyticLineBundle_lineFirstChernClass_eq_of_iso Y he
    rwa [generalAnalyticLineBundle_eq Y M] at h
  -- S3: the complex Euler class of the point-indexed core of `P` is the coefficient
  -- change of the integral line first Chern class of `P`.
  have hS3 : (Complex.finrank_real_complex ▸
      (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
        (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
          (TauCeti.pointIndexedCore ℂ ℂ P)).Fiber
        (Module.finrank ℝ ℂ)).hom
        (Classical.choose
          (complexCoeffOrientationThomClass_exists_unique
            (TauCeti.pointIndexedCore ℂ ℂ P)).exists) :
      (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) 2) =
    singularCohomologyULiftEquiv ℂ (TopCat.of (ComplexPoint Y)) 2
      ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of (ComplexPoint Y))).1.2 2
        (TauCeti.lineFirstChernClass ℂ P (Module.finrank_self ℂ))) :=
    complexEulerClass_eq_singularCoefficientChange_lineFirstChernClass P
  have hPB : TauCeti.lineFirstChernClass ℂ P (Module.finrank_self ℂ) =
      TauCeti.lineFirstChernClass ℂ
        (generalAnalyticLineBundle Y
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber
        (Module.finrank_self ℂ) := by
    obtain ⟨e_fiber, Φ, hΦ, hΦsymm, -, -⟩ := analytic_pullback_bundle_iso Y W f L
    have hcont : Continuous (fun v : Bundle.TotalSpace ℂ P =>
        (⟨v.proj, (e_fiber v.proj).symm v.snd⟩ :
          Bundle.TotalSpace ℂ (generalAnalyticLineBundle Y
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber)) := by
      have hfun : (fun v : Bundle.TotalSpace ℂ P =>
          (⟨v.proj, (e_fiber v.proj).symm v.snd⟩ :
            Bundle.TotalSpace ℂ (generalAnalyticLineBundle Y
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber)) =
          Φ.symm :=
        funext fun q => (hΦsymm q).symm
      rw [hfun]
      have htop : (@Pullback.TotalSpace.topologicalSpace (Point ℂ W) ℂ coreL.Fiber
            (ComplexPoint Y) (⇑(Point.continuousMap f)) Point.analyticTopology
            coreL.toTopologicalSpace) =
          (@Pullback.TotalSpace.topologicalSpace (Point ℂ W) ℂ
            (generalAnalyticLineBundle W L).Fiber (ComplexPoint Y)
            (⇑(Point.continuousMap f)) Point.analyticTopology
            (generalAnalyticLineBundle W L).toTopologicalSpace) := by
        rw [generalAnalyticLineBundle_eq]
      rw [htop]
      exact Φ.symm.continuous
    have hfc : TauCeti.firstChernClass ℂ P =
        TauCeti.firstChernClass ℂ
          (generalAnalyticLineBundle Y
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber :=
      TauCeti.firstChernClass_eq_of_fiberwise (φ := fun x => (e_fiber x).symm) hcont
    rw [TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ),
      TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ)] at hfc
    exact hfc
  calc _ = singularCohomologyULiftEquiv ℂ (TopCat.of (ComplexPoint Y)) 2
          ((singularCoefficientChange (Int.castRingHom ℂ)
            (TopCat.of (ComplexPoint Y))).1.2 2
            (TauCeti.lineFirstChernClass ℂ P (Module.finrank_self ℂ))) := hS3
    _ = singularCohomologyULiftEquiv ℂ (TopCat.of (ComplexPoint Y)) 2
          ((singularCoefficientChange (Int.castRingHom ℂ)
            (TopCat.of (ComplexPoint Y))).1.2 2
            (TauCeti.lineFirstChernClass ℂ coreM.Fiber (Module.finrank_self ℂ))) := by
        rw [hPB, hS2]
    _ = algebraicLineBundleComplexFirstChern Y M := by
        rw [algebraicLineBundleComplexFirstChern_eq]

end HodgeAtoms
