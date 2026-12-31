module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_pieces_independent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_pieces_span

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicTopology.Singular
open TauCeti TauCeti.Hodge
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

/-- For a smooth projective scheme `X` over `Spec ℂ`, the componentwise Hodge pieces form an
internal direct sum decomposition of the complexification of the total rational Betti cohomology. -/
@[blueprint "componentwise_betti_internal"]
theorem componentwiseBettiInternal (X : Over (Spec (CommRingCat.of ℂ)))
    [Smooth X.hom] [IsProjective X.hom] :
    DirectSum.IsInternal (componentwiseBettiHodgePiece X) := by
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨componentwiseBettiPiecesIndependent X, componentwiseBettiPiecesSpan X⟩

end HodgeAtoms.TwistInvariance
