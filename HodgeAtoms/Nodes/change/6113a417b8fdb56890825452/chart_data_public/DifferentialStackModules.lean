module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import Mathlib.Algebra.Category.ModuleCat.Presheaf.OfCommRing
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.CategoryTheory.Sites.CommRingCat

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open PresheafOfModulesOfCommRing

universe u

namespace HodgeAtoms.Stack


variable {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
  {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}





/-- Sheaves of modules with values in universe `u + 1` on the small étale site of `X`,
over the underlying ring sheaf of its commutative-ring structure sheaf. -/
abbrev DifferentialStackModules (X : StackInGroupoids.{u}) :=
  SheafOfModules.{u + 1}
    (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))






end HodgeAtoms.Stack
