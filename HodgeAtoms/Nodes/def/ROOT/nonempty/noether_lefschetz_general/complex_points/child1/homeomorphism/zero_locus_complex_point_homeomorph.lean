module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_bijection
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_continuity

@[expose] public section

open AlgebraicGeometry CategoryTheory

/-- For every nonzero homogeneous cubic over `ℂ`, the projective zero-locus subtype of its
polynomial, with the quotient-induced analytic topology, is homeomorphic to the analytic complex
points of the Proj of its graded quotient hypersurface. This is the projective-coordinate
comparison underlying the analytic projective presentation (cf. HodgeConjecture's
`ComplexPoint.Projective` and `ComplexPoint.ClosedImmersion`). -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph"]
lemma zeroLocusComplexPointHomeomorph
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    Nonempty (HodgeAtoms.cubicFourfoldComplexPoints F hF hhom ≃ₜ
      ComplexPoint ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)) := by
  obtain ⟨ψ, hψ⟩ := cubicCoordinateBijection F hF hhom
  obtain ⟨hcont, hinv⟩ := cubicCoordinateContinuity F hF hhom ψ hψ
  exact ⟨{ toEquiv := ψ, continuous_toFun := hcont, continuous_invFun := hinv }⟩
