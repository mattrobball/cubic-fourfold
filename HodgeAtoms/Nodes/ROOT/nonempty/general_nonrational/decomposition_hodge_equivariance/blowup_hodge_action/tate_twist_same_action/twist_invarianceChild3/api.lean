module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ComplexPoint
open TauCeti TauCeti.Hodge HodgeAtoms.CircleAction HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

/-- The canonical rational Hodge structure piece at a nonnegative bidegree `(p, q)` is the
preimage along `totalBettiToDeRham` of the image of `hodgePiece X p q (p + q)` in degree
`p + q`. -/
theorem canonicalRationalHodgeStructure_piece_nat
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p q : ℕ) :
    (canonicalRationalHodgeStructure X).piece ((p : ℤ), (q : ℤ)) =
      ((hodgePiece X (p : ℤ) (q : ℤ) (((p + q : ℕ)) : ℤ)).map
        (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) (p + q))).comap
        (totalBettiToDeRham X) := by
  have htoNat : ((p : ℤ) + (q : ℤ)).toNat = p + q := by omega
  simp only [canonicalRationalHodgeStructure]
  rw [if_pos ⟨Int.natCast_nonneg p, Int.natCast_nonneg q⟩, htoNat]
