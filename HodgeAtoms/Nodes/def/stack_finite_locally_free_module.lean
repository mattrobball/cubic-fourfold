module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_sheaf
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms

universe u

/-- A finite locally free module on a stack in its Cartesian presentation on the big fppf
site. On every scheme slice the entire presheaf of modules is the presheaf of sections of
the ordinary pullbacks of a finite locally free module on the slice's base scheme. -/
@[blueprint "stack_finite_locally_free_module"]
structure StackFiniteLocallyFreeModule (X : StackInGroupoids.{u}) where
  carrier : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
    (Stack.StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid))
  pullback (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    FiniteLocallyFreeSheaf x.base
  pullbackIso (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    (PresheafOfModules.pushforward₀ (Over.forget x) _).obj carrier.val ≅
      (PresheafOfModules.pushforward₀ (Over.post (forget X.toSchPseudofunctor) (X := x)) _).obj
        (pullback x).obj.bigPresheaf

end HodgeAtoms
