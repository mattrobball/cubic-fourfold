module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_integral

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- A degreewise rational map carrying smooth Betti Hodge pieces shifted by `(1, 1)`
also carries canonical Betti Hodge pieces shifted by `(1, 1)`, for integral smooth
projective source and target. -/
@[blueprint "gysin_mem_canonical"]
theorem gysinMemCanonical
    {YD YB : Over (Spec (CommRingCat.of ℂ))}
    [AlgebraicGeometry.IsIntegral YD.left] [Smooth YD.hom] [IsProjective YD.hom]
    [AlgebraicGeometry.IsIntegral YB.left] [Smooth YB.hom] [IsProjective YB.hom]
    {m n : ℕ}
    (g : Cohomology ℚ (TopCat.of (ComplexPoint YD)) m →ₗ[ℚ]
      Cohomology ℚ (TopCat.of (ComplexPoint YB)) n)
    (hg : ∀ (a b : ℤ) (ξ : ℂ ⊗[ℚ] (Cohomology ℚ (TopCat.of (ComplexPoint YD)) m : Type)),
      (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint YD)) i : Type)) m).baseChange ℂ ξ ∈
          (smoothProjectiveBettiHodgeStructure YD).piece (a, b) →
        (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint YB)) i : Type)) n).baseChange ℂ
            (g.baseChange ℂ ξ) ∈
          (smoothProjectiveBettiHodgeStructure YB).piece (a + 1, b + 1))
    (a b : ℤ) (ξ : ℂ ⊗[ℚ] (Cohomology ℚ (TopCat.of (ComplexPoint YD)) m : Type))
    (hξ : (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint YD)) i : Type)) m).baseChange ℂ ξ ∈
        (canonicalRationalHodgeStructure YD).piece (a, b)) :
    (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint YB)) i : Type)) n).baseChange ℂ
        (g.baseChange ℂ ξ) ∈
      (canonicalRationalHodgeStructure YB).piece (a + 1, b + 1) := by
  have hbridgeD : (smoothProjectiveBettiHodgeStructure YD).piece (a, b)
      = (canonicalRationalHodgeStructure YD).piece (a, b) :=
    (smoothProjectiveBettiHodgeStructure_piece YD _).trans (componentwiseBettiIntegral YD _)
  have hbridgeB : (smoothProjectiveBettiHodgeStructure YB).piece (a + 1, b + 1)
      = (canonicalRationalHodgeStructure YB).piece (a + 1, b + 1) :=
    (smoothProjectiveBettiHodgeStructure_piece YB _).trans (componentwiseBettiIntegral YB _)
  have hξ' : (DirectSum.lof ℚ ℕ (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint YD)) i : Type)) m).baseChange ℂ ξ ∈
      (smoothProjectiveBettiHodgeStructure YD).piece (a, b) := by
    rwa [hbridgeD]
  have h := hg a b ξ hξ'
  rwa [hbridgeB] at h

end HodgeAtoms
