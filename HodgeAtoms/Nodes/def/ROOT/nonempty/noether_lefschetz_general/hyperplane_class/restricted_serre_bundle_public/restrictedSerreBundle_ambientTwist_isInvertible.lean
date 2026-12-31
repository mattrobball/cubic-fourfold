module

public meta import HodgeAtoms.Blueprint.Attr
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
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible

/-!
# The restricted Serre bundle `O_{P^5}(1)|_X` on a smooth cubic fourfold
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra




/-- The degree-one local-fraction sheaf on the projective space of cubic coordinates is
invertible. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.locally_free_rank_one.ambient_twist_invertible"]
theorem restrictedSerreBundle_ambientTwist_isInvertible :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) :=
  HodgeAtoms.projectiveSpaceTwistInvertible 1





end HodgeAtoms
