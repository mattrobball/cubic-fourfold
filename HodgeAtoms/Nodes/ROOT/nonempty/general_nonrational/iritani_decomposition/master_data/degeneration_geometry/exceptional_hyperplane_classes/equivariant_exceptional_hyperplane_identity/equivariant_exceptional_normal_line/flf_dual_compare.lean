module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)

namespace HodgeAtoms

local notation "pback" => Scheme.Modules.pullback

/-- The pullback of the dual of a finite locally free sheaf is canonically
isomorphic to the dual of its pullback, via the finite locally free
pullback-dual comparison between the two pullback-object identifications. -/
@[blueprint "flf_dual_compare"]
noncomputable abbrev flfDualCompare {U V : Scheme} (f : U ⟶ V)
    (F : FiniteLocallyFreeSheaf V) :
    (pback f).obj F.dual.obj ≅ SheafOfModules.dual ((pback f).obj F.obj) :=
  eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f F.dual).symm ≪≫
    (Scheme.Modules.isFiniteLocallyFree U).ι.mapIso
      (FiniteLocallyFreeSheaf.pullbackDualIso f F) ≪≫
    eqToIso (congrArg SheafOfModules.dual (FiniteLocallyFreeSheaf.pullback_obj_obj f F))

end HodgeAtoms
