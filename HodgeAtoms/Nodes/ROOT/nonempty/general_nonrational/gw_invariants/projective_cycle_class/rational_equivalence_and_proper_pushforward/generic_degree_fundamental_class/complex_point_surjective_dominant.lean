module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Other.AlgebraicGeometry.ComplexPoint.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- A morphism over `ℂ` to a scheme locally of finite type over `ℂ` that is surjective on
complex points is dominant: the closed points of the target are complex points and are dense. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.complex_point_surjective_dominant"]
theorem complexPoint_surjective_isDominant
    {A B : Over (Spec (CommRingCat.of ℂ))}
    [LocallyOfFiniteType B.hom]
    (g : A ⟶ B)
    (hsurj : Function.Surjective (Point.continuousMap g)) :
    IsDominant g.left := by
  have : JacobsonSpace B.left := LocallyOfFiniteType.jacobsonSpace B.hom
  have hclosed : closedPoints B.left ⊆ Set.range g.left := by
    intro y hy
    have hy' : IsClosed {y} := mem_closedPoints_iff.mp hy
    let zB : Point ℂ B := ⟨pointOfClosedPoint B.hom y hy', 𝟙 _, by
      simp⟩
    obtain ⟨zA, hzA⟩ := hsurj zB
    have h2 : Point.map g zA = zB := hzA
    have h3 : zB.underlying = y := by
      have h := pointOfClosedPoint_apply B.hom y hy' (IsLocalRing.closedPoint ℂ)
      exact h
    refine ⟨zA.underlying, ?_⟩
    rw [← h3, ← h2, Point.underlying_map]
  rw [isDominant_iff, denseRange_iff_closure_range]
  exact Set.eq_univ_of_univ_subset (closure_closedPoints (X := B.left) ▸ closure_mono hclosed)

end HodgeAtoms
