module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms



@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient"]
theorem cubicHypersurface_isProjective
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (_hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    IsProjective («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom := by
  obtain ⟨e, he⟩ := cubicAmbientProjectiveSpaceComparison
  have hstructure := cubicHypersurfaceStructureMapFactorization F hF hhom e he
  have hinclusion : IsClosedImmersion (cubicHypersurfaceInclusion F hF hhom) :=
    cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  have hclosed : IsClosedImmersion (cubicHypersurfaceInclusion F hF hhom ≫ e.hom) :=
    @IsClosedImmersion.comp _ _ _ _ _ hinclusion (by infer_instance)
  exact ⟨⟨{
    ambientDimension := 5
    immersion := cubicHypersurfaceInclusion F hF hhom ≫ e.hom
    isClosedImmersion := hclosed
    immersion_toBase := hstructure
  }⟩⟩

end HodgeAtoms
