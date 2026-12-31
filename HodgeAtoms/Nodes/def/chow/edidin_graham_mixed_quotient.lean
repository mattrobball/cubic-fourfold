module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite
open scoped MonObj

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

variable {S : Scheme.{u}}

/-- The terminal object of schemes over `S`, equipped with the trivial action. -/
instance (priority := 100) instModObjOverSchemeSpecOfMkId_hodgeAtoms
    {S : Scheme.{u}} (G : Over S) [GrpObj G] : ModObj G (Over.mk (𝟙 S)) :=
  ModObj.trivialAction G (Over.mk (𝟙 S))




end HodgeAtoms.Stack
