module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_module_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.is_normal_dm_stack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u


/-- The module pullback `rationalSectionPullbackTarget` along a morphism of Deligne–Mumford stacks
preserves invertibility of a sheaf of modules on the structure sheaf. -/
theorem isInvertible_rationalSectionPullbackTarget
    {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.toSchPseudofunctor) F) :
    TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.toSchPseudofunctor)
      (rationalSectionPullbackTarget φ hX hY F) := by
  have hF' := isInvertible_restrictScalars_of_isIso
    (structureSheafComparison Y).hom F (hM := hF)
  have hPull := isInvertible_modulePullback
    (structureSheafCommRing Y.toSchPseudofunctor)
    (structureSheafCommRing X.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism φ hY hX)
    ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj F)
    (hM := hF')
  exact isInvertible_restrictScalars_of_isIso
    (structureSheafComparison X).inv _ (hM := hPull)







end HodgeAtoms.Stack
