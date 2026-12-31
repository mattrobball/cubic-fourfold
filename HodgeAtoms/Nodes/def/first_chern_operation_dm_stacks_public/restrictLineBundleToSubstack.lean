module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.is_normal_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u




/-- Pull back a module sheaf `L` on the structure sheaf of `Y` along a morphism `φ : X ⟶ Y` of
Deligne–Mumford stacks to a module sheaf over the underlying ring sheaf of the commutative
structure sheaf of `X`, by transporting `L` along the structure-sheaf comparison isomorphism on `Y`
and applying `HodgeAtoms.dmModulePullback`. -/
def restrictLineBundleToSubstack {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)) :
    SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)) :=
  (HodgeAtoms.dmModulePullback φ hY hX).obj
    ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj L)





end HodgeAtoms.Stack
