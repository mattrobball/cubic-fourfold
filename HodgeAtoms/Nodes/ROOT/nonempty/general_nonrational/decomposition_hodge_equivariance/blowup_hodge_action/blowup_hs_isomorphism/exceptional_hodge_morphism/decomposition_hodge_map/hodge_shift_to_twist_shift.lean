module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct Manifold

namespace HodgeAtoms

/-- A rational map preserving Hodge pieces shifted by `(1, 1)` also preserves
the Tate-twist pieces: the `(a, b)` piece of the twist by `-1` is the
`(a - 1, b - 1)` piece before twisting. -/
@[blueprint "hodge_shift_to_twist_shift"]
theorem hodgeShift_to_twistShift
    (YD YY : Over (Spec (CommRingCat.of ℂ)))
    [Smooth YD.hom] [IsProjective YD.hom]
    [Smooth YY.hom] [IsProjective YY.hom]
    (s t : ℕ)
    (g : Cohomology ℚ (TopCat.of (ComplexPoint YD)) s →ₗ[ℚ]
         Cohomology ℚ (TopCat.of (ComplexPoint YY)) t) :
    let HtotD := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YD)) k : Type)
    let HtotY := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YY)) k : Type)
    letI : FiniteDimensional ℚ HtotD := (componentwiseBettiHodgeFacts YD).1
    letI : FiniteDimensional ℚ HtotY := (componentwiseBettiHodgeFacts YY).1
    let HD : RationalHodgeStructure HtotD := smoothProjectiveBettiHodgeStructure YD
    let HY : RationalHodgeStructure HtotY := smoothProjectiveBettiHodgeStructure YY
    (∀ (a b : ℤ) (ξ : ℂ ⊗[ℚ] (Cohomology ℚ (TopCat.of (ComplexPoint YD)) s)),
      (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint YD)) k : Type)) s).baseChange ℂ ξ ∈
          HD.piece (a, b) →
        (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint YY)) k : Type)) t).baseChange ℂ
            (g.baseChange ℂ ξ) ∈
          HY.piece (a + 1, b + 1)) →
    (∀ (a b : ℤ) (ξ : ℂ ⊗[ℚ] (Cohomology ℚ (TopCat.of (ComplexPoint YD)) s)),
      (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint YD)) k : Type)) s).baseChange ℂ ξ ∈
          (tateTwist HD (-1)).piece (a, b) →
        (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint YY)) k : Type)) t).baseChange ℂ
            (g.baseChange ℂ ξ) ∈
          HY.piece (a, b)) := by
  dsimp only
  intro hShift a b ξ h
  haveI : FiniteDimensional ℚ
      (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YD)) k : Type)) :=
    (componentwiseBettiHodgeFacts YD).1
  have htwist : (tateTwist (smoothProjectiveBettiHodgeStructure YD) (-1)).piece (a, b) =
      (smoothProjectiveBettiHodgeStructure YD).piece (a - 1, b - 1) := by
    dsimp only [tateTwist]
    congr 1
  have h1 : (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint YD)) k : Type)) s).baseChange ℂ ξ ∈
      (smoothProjectiveBettiHodgeStructure YD).piece (a - 1, b - 1) := by
    rwa [← htwist]
  have h2 := hShift (a - 1) (b - 1) ξ h1
  simpa using h2

end HodgeAtoms
