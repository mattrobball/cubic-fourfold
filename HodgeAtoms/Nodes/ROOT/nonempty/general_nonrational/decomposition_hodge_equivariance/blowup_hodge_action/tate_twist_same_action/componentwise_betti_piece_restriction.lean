module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_piece
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

/-- A componentwise piece restricts into the canonical piece on every integral clopen subscheme. -/
@[blueprint "componentwise_betti_piece_restriction"]
theorem componentwiseBettiPiece_le_restriction
    (X : Over (Spec (CommRingCat.of ℂ)))
    (pq : ℤ × ℤ) (Y : Over (Spec (CommRingCat.of ℂ))) (i : Y ⟶ X)
    (hO : IsOpenImmersion i.left) (hC : IsClosedImmersion i.left)
    (hI : AlgebraicGeometry.IsIntegral Y.left) (hS : Smooth Y.hom) (hP : IsProjective Y.hom) :
    letI := hI
    letI := hS
    letI := hP
    componentwiseBettiHodgePiece X pq ≤
      ((canonicalRationalHodgeStructure Y).piece pq).comap
        ((DirectSum.lmap (fun k : ℕ =>
          cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))).baseChange ℂ) := by
  letI := hI
  letI := hS
  letI := hP
  intro x hx
  unfold componentwiseBettiHodgePiece at hx
  simp only [Submodule.mem_iInf] at hx
  exact hx Y i hO hC hI hS hP

end HodgeAtoms.TwistInvariance
