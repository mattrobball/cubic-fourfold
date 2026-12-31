module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Topology.Algebra.UniformMulAction
public import Mathlib.Topology.Instances.Nat
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack





universe u

/-- A generic package over a stack X, with a comparison from the ambient
Grothendieck construction and a closed substack mapped to X. It records no intrinsic
normal-cone structure or local chart characterization. -/
@[blueprint "HodgeAtoms.Stack.RelativeIntrinsicConeModel"]
structure RelativeClosedImmersionPackage (X : StackInGroupoids.{u}) (B : Type*) [Category B] where
  ambient : StackInGroupoids.{u}
  ambientProjection : StackInGroupoids.Hom ambient X
  ambientComparison : ambient.toSchPseudofunctor.CoGrothendieck ⥤ B
  cone : StackInGroupoids.{u}
  coneProjection : StackInGroupoids.Hom cone X
  inclusion : StackInGroupoids.Hom cone ambient
  isClosedImmersion : IsClosedImmersion inclusion





end HodgeAtoms.Stack
