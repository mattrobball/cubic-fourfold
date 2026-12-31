module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.AnalyticSheaf
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Analytification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.relative_dimension_four.chart_dimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold

/-!
# The restricted Serre bundle `O_{P^5}(1)|_X` on a smooth cubic fourfold
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra






/-- A smooth cubic hypersurface in `P^5_C` is smooth of relative dimension `4` over `C`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.relative_dimension_four"]
theorem cubicHypersurface_smoothOfRelativeDimension_four
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    SmoothOfRelativeDimension 4 («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom := by
  have : Smooth («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom := hsmooth
  exact (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ 4).mpr
    ⟨inferInstance, cubicHypersurface_ringKrullDim_stalk_closedPoint F hF hhom⟩



end HodgeAtoms
