module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import Oka.AlgebraicGeometry.ProjectiveSpace.Hyperplane
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.Sites.Adjunction
import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

@[expose] public section


open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BidegProj

open HodgeAtoms.LineIncidence

open Classical




abbrev P (k : ℕ) : Over (Spec (CommRingCat.of ℂ)) := (standardProjectiveO1 k).1



























end BidegProj
end
end HodgeAtoms
end
