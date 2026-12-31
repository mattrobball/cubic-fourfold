module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.dt_open
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.dt_open

public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- The semilinear restriction of sections is the restriction map of the sheaf. -/
@[blueprint "HodgeAtoms.restrictSectionsSemilinear_apply"]
theorem restrictSectionsSemilinear_apply {X : Scheme} (E : X.Modules) {T' T : X.affineOpens}
    (h : (T' : X.Opens) ≤ (T : X.Opens)) (x : Γ(E, T)) :
    restrictSectionsSemilinear E h x = E.presheaf.map (homOfLE h).op x := by
  unfold restrictSectionsSemilinear
  exact rfl

end HodgeAtoms
