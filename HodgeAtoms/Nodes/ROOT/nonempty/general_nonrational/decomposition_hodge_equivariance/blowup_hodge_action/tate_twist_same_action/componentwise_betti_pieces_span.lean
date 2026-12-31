module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_pieces_span_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_pieces_span_clopen_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_pieces_span_pi_diagonal

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms.TwistInvariance

/-- The componentwise Hodge pieces span total Betti cohomology on a smooth projective complex
scheme. -/
@[blueprint "componentwise_betti_pieces_span"]
theorem componentwiseBettiPiecesSpan (X : Over (Spec (CommRingCat.of ℂ)))
    [Smooth X.hom] [IsProjective X.hom] :
    iSup (componentwiseBettiHodgePiece X) = ⊤ := by
  obtain ⟨n, Y, _j, e, hY, _hrestriction, hpieces⟩ :=
    componentwiseBettiPiecesSpanClopenComponents X
  have hspan : ∀ i : Fin n, iSup (componentwiseBettiHodgePiece (Y i)) = ⊤ := by
    intro i
    letI : AlgebraicGeometry.IsIntegral (Y i).left := (hY i).2.2.1
    letI : Smooth (Y i).hom := (hY i).2.2.2.1
    letI : IsProjective (Y i).hom := (hY i).2.2.2.2
    exact componentwiseBettiPiecesSpanIntegral (Y i)
  exact componentwiseBettiPiecesSpanPiDiagonal e (componentwiseBettiHodgePiece X)
    (fun i => componentwiseBettiHodgePiece (Y i)) hpieces hspan

end HodgeAtoms.TwistInvariance
