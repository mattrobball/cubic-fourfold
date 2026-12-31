module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition.carrier_public.schemeHypersurfaceCarrier

public section

open CategoryTheory AlgebraicGeometry

variable {A : Type*} [CommRing A] [Algebra ℂ A]
  (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜]
  (F : A) (d : ℕ) (hF : F ∈ 𝒜 d)



/-- The closed immersion of the fixed quotient Proj into the ambient Proj. -/
structure SchemeHypersurfaceSubscheme where
  /-- The morphism from the hypersurface to the ambient projective spectrum. -/
  ι : schemeHypersurfaceCarrier 𝒜 F d hF ⟶ Proj 𝒜
  /-- The ambient morphism is a closed immersion. -/
  isClosedImmersion : IsClosedImmersion ι

