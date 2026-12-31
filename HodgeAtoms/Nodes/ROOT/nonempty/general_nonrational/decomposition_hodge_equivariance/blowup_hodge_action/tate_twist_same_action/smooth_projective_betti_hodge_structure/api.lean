module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.TwistInvariance

/-- The Hodge pieces of smooth projective Betti cohomology are its componentwise pieces. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.smooth_projective_piece"]
theorem smoothProjectiveBettiHodgeStructure_piece
    (X : Over (Spec (CommRingCat.of ℂ))) [Smooth X.hom]
    [IsProjective X.hom]
    (pq : ℤ × ℤ) :
    (smoothProjectiveBettiHodgeStructure X).piece pq = componentwiseBettiHodgePiece X pq := by
  rfl

end HodgeAtoms.TwistInvariance
