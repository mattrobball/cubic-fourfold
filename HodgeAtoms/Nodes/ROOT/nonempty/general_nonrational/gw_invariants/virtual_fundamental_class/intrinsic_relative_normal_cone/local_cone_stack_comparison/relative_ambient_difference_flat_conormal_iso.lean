module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The conormal comparison is an isomorphism under flat base change. -/
@[blueprint "relative_ambient_difference_flat_conormal_iso"]
theorem relativeAmbientDifferenceFlatConormalIso
    {U U' P P' : Scheme.{u}} {i : U ⟶ P} {i' : U' ⟶ P'}
    {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Flat r]
    (sq : IsPullback i' g r i) : IsIso (conormalCartesianMap sq) := by
  have h1 : IsIso ((Scheme.Modules.pullback g).map i.conormalObjIsoPullbackKer.hom) :=
    (((Scheme.Modules.pullback g).mapIso i.conormalObjIsoPullbackKer).isIso_hom)
  have h2 : IsIso ((AlgebraicGeometry.Scheme.Modules.pullbackComp g i).hom.app i.ker.sheaf) := inferInstance
  have h3 : IsIso ((AlgebraicGeometry.Scheme.Modules.pullbackCongr sq.w.symm).hom.app i.ker.sheaf) := inferInstance
  have h4 : IsIso ((AlgebraicGeometry.Scheme.Modules.pullbackComp i' r).inv.app i.ker.sheaf) := inferInstance
  have h5 : IsIso ((Scheme.Modules.pullback i').map (i.ker.pullbackSheafHom r ≫
    eqToHom (congrArg Scheme.IdealSheafData.sheaf
      (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq).symm))) := inferInstance
  have h6 : IsIso i'.conormalObjIsoPullbackKer.inv := i'.conormalObjIsoPullbackKer.isIso_inv
  unfold conormalCartesianMap
  exact IsIso.comp_isIso' h1
    (IsIso.comp_isIso' h2
      (IsIso.comp_isIso' h3
        (IsIso.comp_isIso' h4
          (IsIso.comp_isIso' h5 h6))))

end HodgeAtoms.Stack
