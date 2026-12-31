module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- On a Cartesian square of closed immersions the comparison of the conormal sheaves is the conormal
map of the underlying commutative square. -/
theorem conormalCartesianMap_eq_conormalSquareMap {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : IsPullback i' g r i) :
    conormalCartesianMap sq = conormalSquareMap sq.w := by
  obtain ⟨Φ, hΦ, hdef⟩ := conormalSquareMap_spec sq.w
  have hk := Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq
  have transport : ∀ (A B : P'.IdealSheafData) (e : A = B),
      eqToHom (congrArg Scheme.IdealSheafData.sheaf e) ≫ B.sheafι = A.sheafι := by
    intro A B e
    subst B
    rw [eqToHom_refl]
    exact Category.id_comp _
  have hι := transport _ _ hk.symm
  have hΦeq : Φ = i.ker.pullbackSheafHom r ≫
      eqToHom (congrArg Scheme.IdealSheafData.sheaf hk.symm) := by
    apply (cancel_mono i'.ker.sheafι).mp
    refine hΦ.trans ((Scheme.IdealSheafData.pullbackSheafHom_sheafι _ _).symm.trans ?_)
    exact ((Category.assoc (i.ker.pullbackSheafHom r) _ _).trans
      (congrArg (fun k => i.ker.pullbackSheafHom r ≫ k) hι)).symm
  rw [conormalCartesianMap_eq, hdef, hΦeq]

end HodgeAtoms.Stack
