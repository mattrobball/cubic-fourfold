module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective

@[expose] public section

noncomputable section

/-- The real and imaginary coordinates of the normalized Hermitian projector of a projective
complex point, indexed by two homogeneous coordinates and a real/imaginary flag. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.hermitian_projective_embedding"]
def hermitianProjectiveEmbedding (n : ℕ) :
    AlgebraicGeometry.ComplexPoint
      (CategoryTheory.Over.mk
        (ProjectiveSpace.toBase (Fin (n + 1)) (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))) →
      (Fin (n + 1) × Fin (n + 1) × Bool → ℝ) := by
  classical
  intro p
  let v : {v : AlgebraicGeometry.ComplexProjectiveSpace.CoordinateSpace n // v ≠ 0} :=
    Function.surjInv
      (AlgebraicGeometry.ComplexProjectiveSpace.surjective_vectorToComplexPoint (n := n)) p
  exact fun q =>
    if q.2.2 then
      (v.1 q.1 * star (v.1 q.2.1) /
        (((∑ k : Fin (n + 1), Complex.normSq (v.1 k) : ℝ) : ℂ))).im
    else
      (v.1 q.1 * star (v.1 q.2.1) /
        (((∑ k : Fin (n + 1), Complex.normSq (v.1 k) : ℝ) : ℂ))).re

end
