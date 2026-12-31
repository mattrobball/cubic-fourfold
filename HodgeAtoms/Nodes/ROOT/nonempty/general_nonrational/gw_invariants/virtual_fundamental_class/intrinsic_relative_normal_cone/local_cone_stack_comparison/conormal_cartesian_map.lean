module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Scheme.Modules in
/-- Comparison of conormal modules on a Cartesian square of closed immersions. -/
@[blueprint "conormal_cartesian_map"]
def conormalCartesianMap {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : IsPullback i' g r i) :
    (Scheme.Modules.pullback g).obj i.conormal.obj ⟶ i'.conormal.obj :=
  (Scheme.Modules.pullback g).map i.conormalObjIsoPullbackKer.hom ≫
  (pullbackComp g i).hom.app i.ker.sheaf ≫
  (pullbackCongr sq.w.symm).hom.app i.ker.sheaf ≫
  (pullbackComp i' r).inv.app i.ker.sheaf ≫
  (Scheme.Modules.pullback i').map (i.ker.pullbackSheafHom r ≫
    eqToHom (congrArg Scheme.IdealSheafData.sheaf
      (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq).symm)) ≫
  i'.conormalObjIsoPullbackKer.inv

end HodgeAtoms.Stack
