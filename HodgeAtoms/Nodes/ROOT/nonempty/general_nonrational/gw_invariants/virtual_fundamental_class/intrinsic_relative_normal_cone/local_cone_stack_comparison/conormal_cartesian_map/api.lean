module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules

namespace HodgeAtoms.Stack

universe u

/-- Unfolding equation for `conormalCartesianMap`: the conormal comparison of a cartesian
square of closed immersions is the pullback of `i.conormal ≅ i^* I`, the comparison
`g^* i^* I ≅ i'^* r^* I` along the square, and the pullback along `i'` of the canonical map
`r^* I ⟶ I'`, followed by `i'^* I' ≅ i'.conormal`. -/
theorem conormalCartesianMap_eq {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : IsPullback i' g r i) :
    conormalCartesianMap sq =
      (Scheme.Modules.pullback g).map i.conormalObjIsoPullbackKer.hom ≫
      (pullbackComp g i).hom.app i.ker.sheaf ≫
      (pullbackCongr sq.w.symm).hom.app i.ker.sheaf ≫
      (pullbackComp i' r).inv.app i.ker.sheaf ≫
      (Scheme.Modules.pullback i').map (i.ker.pullbackSheafHom r ≫
        eqToHom (congrArg Scheme.IdealSheafData.sheaf
          (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq).symm)) ≫
      i'.conormalObjIsoPullbackKer.inv := by
  rfl

end HodgeAtoms.Stack
