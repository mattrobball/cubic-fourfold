module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_module_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.restrictLineBundleToSubstack
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.restrictLineBundleToSubstack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u





/-- Restriction of an invertible module sheaf on `Y` along the closed immersion `i_W : W ⟶ Y` is
invertible. -/
theorem isInvertible_restrictLineBundleToSubstack {B : Scheme.{u}} (Y : StackOver B)
    (hYDM : IsDeligneMumford Y.X)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (W : IntegralClosedSubstack Y) :
    TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing W.W.toStack.toSchPseudofunctor))
      (restrictLineBundleToSubstack (ClosedSubstack.inclusionOver Y W.W).left hYDM
        (wholeIntegralClosedSubstack Y W).isDeligneMumford L) := by
  have hLY := isInvertible_restrictScalars_of_isIso
    (structureSheafComparison Y.X).hom L (hM := hL)
  unfold restrictLineBundleToSubstack HodgeAtoms.dmModulePullback
  exact isInvertible_modulePullback
    (structureSheafCommRing Y.X.toSchPseudofunctor)
    (structureSheafCommRing W.W.toStack.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism (ClosedSubstack.inclusionOver Y W.W).left hYDM
      (wholeIntegralClosedSubstack Y W).isDeligneMumford) _ (hM := hLY)




end HodgeAtoms.Stack
