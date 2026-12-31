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




/-- The quotient ring homomorphism, as a morphism of graded rings. -/
noncomputable abbrev SchemeHypersurfaceSubscheme.quotientMap :
    𝒜 →+*ᵍ (schemeHypersurfaceIdeal 𝒜 F d hF).quotientGrading where
  toRingHom := (Ideal.Quotient.mkₐ ℂ (Ideal.span {F})).toRingHom
  map_mem := fun {_ _} hx => TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hx
