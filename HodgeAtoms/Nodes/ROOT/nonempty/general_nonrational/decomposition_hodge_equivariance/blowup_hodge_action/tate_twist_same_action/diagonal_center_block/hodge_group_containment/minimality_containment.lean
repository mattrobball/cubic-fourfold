module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group

@[expose] public section

noncomputable section

universe u

namespace HodgeAtoms.Offline

/-- The native Hodge group is contained in every rational closed subgroup of the
rational general linear group whose real points contain the actual Hodge-circle
image. The finite basis is the canonical one used to realize `GL(H)` as
`GL(finrank ℚ H)`, and `circleImageContained` records factorization of each
real scheme point through the subgroup inclusion. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.diagonal_center_block.hodge_group_containment.minimality_containment"]
theorem minimality_containment
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H)
    (P : TauCeti.ClosedSubgroupScheme
      (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H)))
    (hP : circleImageContained H (Module.finrank ℚ H)
      (Module.finBasis ℚ H) D P) :
    (hodgeGroup H D).1 ≤ P.1 := by
  exact
    (Classical.choose_spec
      (HodgeAtoms.exists_unique_smallest_rational_subgroup H D)).1.2 P hP

end HodgeAtoms.Offline

end
