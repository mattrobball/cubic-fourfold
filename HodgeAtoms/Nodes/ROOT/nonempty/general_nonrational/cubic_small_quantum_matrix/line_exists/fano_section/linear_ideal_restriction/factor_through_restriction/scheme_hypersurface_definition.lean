module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
import HodgeAtoms.Nodes.change.schemeTheoreticProjectiveHypersurfaceGeneral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition.carrier_public.SchemeHypersurfaceSubscheme

public section

open AlgebraicGeometry

/-- For a graded commutative C-algebra A with grading 𝒜 and homogeneous F of degree d, the scheme-theoretic projective hypersurface V_+(F) is the closed subscheme Proj(A/(F)) of Proj(A) defined by the principal homogeneous ideal (F), realised as the Proj closed immersion from the graded quotient. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition"]
noncomputable def scheme_hypersurface_subscheme
    (A : Type*) [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜]
    (F : A) (d : ℕ) (hF : F ∈ 𝒜 d) :
    SchemeHypersurfaceSubscheme 𝒜 F d hF := by
  let h := HodgeAtoms.schemeTheoreticProjectiveHypersurfaceGeneral ℂ A 𝒜 F d hF
  exact ⟨h.1, h.2⟩
