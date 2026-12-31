module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs


@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S}



/-- `G` as a stack over `S`, via `schemeStackMap` of its structure morphism. -/
abbrev groupToBase : StackInGroupoids.Hom (schemeStack G.left) (schemeStack S) :=
  schemeStackMap G.hom






























end HodgeAtoms
