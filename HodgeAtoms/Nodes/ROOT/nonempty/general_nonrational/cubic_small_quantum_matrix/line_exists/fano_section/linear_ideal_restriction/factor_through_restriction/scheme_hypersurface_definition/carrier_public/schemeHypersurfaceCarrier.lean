module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition.carrier

public section

open CategoryTheory AlgebraicGeometry

variable {A : Type*} [CommRing A] [Algebra ℂ A]
  (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜]
  (F : A) (d : ℕ) (hF : F ∈ 𝒜 d)


/-- The projective spectrum of the homogeneous quotient by the defining equation. -/
noncomputable abbrev schemeHypersurfaceCarrier : Scheme :=
  let I := schemeHypersurfaceIdeal 𝒜 F d hF
  letI : GradedRing I.quotientGrading :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.toIdeal I.isHomogeneous
  Proj I.quotientGrading


