module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_isomorphic_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_isomorphic_point

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The finite field-fibre degree depends only on the isomorphism classes of the map and point. -/
@[blueprint "stack_finite_fiber_degree_isomorphic_maps_points"]
theorem finitePointFiberDegree_isomorphic_maps_points {F : Type u} [Field F]
    {S X : StackInGroupoids.{u}}
    {p p' : StackInGroupoids.Hom S X}
    {r r' : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X}
    (hp : Nonempty
      ((show S.toSchPseudofunctor ⟶ X.toSchPseudofunctor from p) ≅
        (show S.toSchPseudofunctor ⟶ X.toSchPseudofunctor from p')))
    (hr : Nonempty
      ((show (schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor ⟶
        X.toSchPseudofunctor from r) ≅
        (show (schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor ⟶
        X.toSchPseudofunctor from r'))) :
    finitePointFiberDegree p r = finitePointFiberDegree p' r' := by
  exact (finitePointFiberDegree_isomorphic_map hp).trans
    (finitePointFiberDegree_isomorphic_point (p := p') hr)

end HodgeAtoms.Stack
