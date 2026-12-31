module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.QuasiIso
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.AffineRelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.Topology.Sheaves.Functors
public import Hironaka.Algebra.Proj.BaseChange
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism_private.helpers_0
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.RingTheory.Ideal.AssociatedGraded

/-!
# The canonical ordered Čech analytification comparison

The source and target are the existing ordered Čech complexes of the algebraic
local-fraction twisting sheaf and its native analytic pullback. Homology is the native
homology of those same complexes. The geometric and comparison facts are proved separately.
-/

@[expose] public section

open TauCeti.CategoryTheory (strictMonoCechComplexFunctor)
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial RingHom
open TopologicalSpace Opposite
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace HodgeAtoms




/-- Native local-ring-hom-property transport supplies direct-Proj smoothness from the fixed map. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism.projective_space_direct_proj_smooth_transport"]
theorem projectiveSpaceDirectProjSmoothOfRelativeDimension :
    SmoothOfRelativeDimension 5
      (Proj.toSpecZero (fun n => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n) ≫
        Scheme.Spec.map (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toCommRingCatIso.hom.op) := by
  rw [HasRingHomProperty.eq_affineLocally (P := @SmoothOfRelativeDimension 5)]
  rw [← projectiveSpaceBaseChangeMap_over_base]
  let hloc : RingHom.RespectsIso (Locally (IsStandardSmoothOfRelativeDimension 5)) :=
    locally_respectsIso isStandardSmoothOfRelativeDimension_respectsIso
  let : (toMorphismProperty (Locally (IsStandardSmoothOfRelativeDimension 5))).RespectsIso :=
    toMorphismProperty_respectsIso_iff.mp hloc
  let : IsIso projectiveSpaceBaseChangeMap := projectiveSpaceBaseChangeMap_isIso
  let : (affineLocally (Locally (IsStandardSmoothOfRelativeDimension 5))).RespectsIso :=
    affineLocally_respectsIso _ hloc
  have hbase : affineLocally (Locally (IsStandardSmoothOfRelativeDimension 5))
      (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) := by
    rw [← HasRingHomProperty.eq_affineLocally (P := @SmoothOfRelativeDimension 5)]
    exact projective_space_smooth_relative_dimension 5
  exact (MorphismProperty.cancel_left_of_respectsIso
    (P := affineLocally (Locally (IsStandardSmoothOfRelativeDimension 5)))
    projectiveSpaceBaseChangeMap
    (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))).2
      hbase




















end HodgeAtoms
