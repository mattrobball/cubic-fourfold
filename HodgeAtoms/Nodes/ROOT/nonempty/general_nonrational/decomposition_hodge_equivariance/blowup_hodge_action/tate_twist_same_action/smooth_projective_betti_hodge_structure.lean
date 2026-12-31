module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_facts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicTopology.Singular
open scoped DirectSum

namespace HodgeAtoms.TwistInvariance

/-- The canonical rational Hodge structure on total Betti cohomology of a smooth projective
complex scheme, with each Hodge piece determined by restriction to its connected components. -/
@[blueprint "smooth_projective_betti_hodge_structure"]
def smoothProjectiveBettiHodgeStructure (X : Over (Spec (CommRingCat.of ℂ)))
    [Smooth X.hom] [IsProjective X.hom] :
    let H := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)
    letI : FiniteDimensional ℚ H := (componentwiseBettiHodgeFacts X).1
    RationalHodgeStructure H where
  piece := componentwiseBettiHodgePiece X
  isInternal := (componentwiseBettiHodgeFacts X).2.1
  finite_support := (componentwiseBettiHodgeFacts X).2.2.1
  conj_piece := (componentwiseBettiHodgeFacts X).2.2.2.1

end HodgeAtoms.TwistInvariance
