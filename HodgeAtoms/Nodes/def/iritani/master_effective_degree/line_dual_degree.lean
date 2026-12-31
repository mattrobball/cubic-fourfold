module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import Mathlib.Analysis.Complex.Polynomial.Basic
import Hironaka.Scheme.IdealSheaf.Order.Constructible
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.RationalPoint.IdealSheaf
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (LineBundleClass)

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- On the projective line the dual of a line bundle of degree minus one has degree one. -/
theorem projectiveLine_eulerDegree_dual_of_eq_neg_one
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left) :
    letI : (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left.Over S :=
      ⟨(Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom⟩
    M.eulerDegree ℂ = -1 →
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual M).eulerDegree ℂ = 1 := by
  letI : (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left.Over S :=
    ⟨(Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom⟩
  intro h1
  haveI : (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left.IsCurveOver ℂ :=
    BlowupCoefficientRings.blowupStrictFiberProjectiveLineIsCurve (K := ℂ)
  haveI : IsNoetherian (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left :=
    Scheme.Hom.isNoetherian_of_field (ProjectiveSpace.toBase (Fin 2) S)
  haveI : SmoothOfRelativeDimension 1 (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom := by
    simpa using projective_space_smooth_relative_dimension 1
  haveI : SmoothOfRelativeDimension 1
      ((Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left ↘ S) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
  rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.inv_mk,
    LineBundleClass.eulerDegree_inv_of_isIntegral, LineBundleClass.eulerDegree_mk, h1, neg_neg]

end HodgeAtoms
